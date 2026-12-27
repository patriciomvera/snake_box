import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s22834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084252369413516525592) (lf 57349) (lf 57349)) (node (lf 160535408967717) (lf 16845488142) (lf 160535408967717) (lf 160535408967717)) (node (lf 128107132035271) (lf 114359276273686) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696983726)) (node (node (lf 9731907719) (lf 9371765730346996776988) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 16846258284) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 127557308317776) (lf 16309199059) (lf 16309199059)) (lf 2056427)) (node (node (lf 44533509398543) (lf 116560447045686) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651826838) (lf 140750642962500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1153052359779008582) (lf 1728667) (lf 1728667)) (lf 3260711)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341879) (lf 1153029265873731592) (lf 8523341879) (lf 8523341879)) (lf 15906709733) (lf 3187075))) (node (node (node (lf 1409392645) (lf 123155503644696) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1130493676355878932) (lf 15503581351) (lf 15503581351)) (node (lf 15772262603) (lf 8707745990788493377558) (lf 15772262603) (lf 15772262603)) (lf 16577880243)) (node (node (lf 11476787339) (lf 112160789856286) (lf 11476787339) (lf 11476787339)) (node (lf 12953460881) (lf 140748495478820) (lf 12953460881) (lf 12953460881)) (node (lf 14295802005) (lf 17181884534) (lf 14295802005) (lf 14295802005)) (lf 141304358772929)) (node (node (lf 114910844559501) (lf 1753174) (lf 114910844559501) (lf 114910844559501)) (node (lf 1515703) (lf 1098992668690514000) (lf 1515703) (lf 1515703)) (lf 15101304989) (lf 3522881)) (node (node (lf 100615985488007) (lf 9371900862525073948744) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702576) (lf 114358605185036) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927719) (lf 6641512492847125954576))) (node (node (node (lf 1105927) (lf 8264961083723387158552) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 10403102742) (lf 11879620745) (lf 11879620745)) (node (lf 130306155323533) (lf 107763280150566) (lf 130306155323533) (lf 130306155323533)) (lf 69826975260759)) (node (node (lf 112710479126669) (lf 7527091324072197799966) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 1130504673351368752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255893) (lf 8781713125362212110384) (lf 15101255893) (lf 15101255893)) (lf 3211529)) (node (node (lf 15944596496403) (lf 9371765740242601426990) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548467) (lf 7305577260705321746440) (lf 1548467) (lf 1548467)) (lf 14967038111) (lf 3359063)) (node (node (lf 101715094462613) (lf 1130494775062216712) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289221) (lf 8707908115977032499214) (lf 117111747289221) (lf 117111747289221)) (lf 1908967) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 11007123492) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 130854232637496) (lf 6510223433) (lf 6510223433)) (lf 2105591)) (node (node (lf 96216999387271) (lf 109962840309806) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 1098979474550980664) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008923978503880856) (lf 8560226106682844512324) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3490077)) (node (node (lf 86321931657349) (lf 7822284277342989189172) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575925) (lf 127552476479496) (lf 4362575925) (lf 4362575925)) (lf 1925349) (lf 3211625)) (node (node (lf 10478164998020038606860) (lf 698139315498287116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120453701) (lf 1153022669609173012) (lf 44535120453701) (lf 44535120453701)) (lf 7315693645) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 6420178589958019465240) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 882790748645785614) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147913) (lf 135249997512726) (lf 128106595147913) (lf 128106595147913)) (lf 7449944145)) (node (node (lf 9731907717) (lf 9371810766343270563868) (lf 9731907717) (lf 9731907717)) (node (lf 8781442908838841073806) (lf 16509747227) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309182611) (lf 17181573200) (lf 16309182611) (lf 16309182611)) (lf 1720444884563640414)) (node (node (lf 44533509398537) (lf 112163071557696) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 1130531063107223622) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 9076843033735778336848) (lf 1810525) (lf 1810525)) (lf 3359023)) (node (node (lf 47832447049751) (lf 7527172407557188288576) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 9076689871766028861448) (lf 12953575607) (lf 12953575607)) (lf 15906676933) (lf 3416479))) (node (node (node (lf 4630683653) (lf 7084333434206809341976) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1130511268542185492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 8781541974282720559126) (lf 59928820162629) (lf 59928820162629)) (lf 7852679221)) (node (node (lf 1155085) (lf 123155906297886) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1130511269750145062) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 8707800042780114944038) (lf 65426781003799) (lf 65426781003799)) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416622745) (lf 1130537662458789992) (lf 12416622745) (lf 12416622745)) (lf 1008927826794610844) (lf 3293509)) (node (node (lf 7895918115861830975622) (lf 117661971955796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 869299194305118384) (lf 7674584201973245181964) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040927463) (lf 9371630615761105649680))) (node (node (node (lf 4764803079) (lf 112160387203096) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 1130500273559961622) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898132676) (lf 135251071254566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880279)) (node (node (lf 918820095555379338) (lf 109961766567966) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101716973625493) (lf 1130531061630828592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843415) (lf 7674728341350577111096) (lf 1843415) (lf 1843415)) (lf 3195149)) (node (node (lf 29139004497941) (lf 109962840309806) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 82472499068936) (lf 1564851) (lf 1564851)) (lf 193520556818524) (lf 3318163)) (node (node (lf 12416393365) (lf 891797947497889800) (lf 12416393365) (lf 12416393365)) (node (lf 1026937276696404100) (lf 91269397528596) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7315742763) (lf 1179664))) (node (node (node (lf 13356032135) (lf 1277980) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 16845766704) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556937) (lf 114362363281476) (lf 123709085556937) (lf 123709085556937)) (lf 17248985321)) (node (node (lf 6420178585566483398790) (lf 117659421818926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 891820488761327684) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955020955674) (lf 8707908145663846449220) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3440927)) (node (node (lf 117110136316053) (lf 7896125296833490157620) (lf 117110136316053) (lf 117110136316053)) (node (lf 499765) (lf 17180983304) (lf 499765) (lf 499765)) (lf 1990891) (lf 3506539)) (node (node (lf 990895282651873420) (lf 1130494775330652172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453641) (lf 1153029266679037972) (lf 44535120453641) (lf 44535120453641)) (lf 15906717900) (lf 9371810759746200797200)))) (node (node (node (node (lf 1204359) (lf 95667712540696) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 1130517865209397262) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012101) (lf 6789194535126662774806) (lf 15638012101) (lf 15638012101)) (lf 7315726385)) (node (node (lf 110511187435657) (lf 7896125283639350624284) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 2097403) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 17181769832) (lf 64327672045637) (lf 64327672045637)) (lf 141304358953199)) (node (node (lf 79724190736521) (lf 112163608428616) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719541) (lf 1130537660177088582) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 1153052360450097232) (lf 6510321693) (lf 6510321693)) (lf 3178809)) (node (node (lf 87421443301511) (lf 7896125303430559924288) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292335) (lf 9076734907762302648328) (lf 12819292335) (lf 12819292335)) (lf 15369543845) (lf 3359103))) (node (node (node (lf 11074084997) (lf 7895990173451506008088) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 1044920335634071572) (lf 15637733541) (lf 15637733541)) (node (lf 100344827939109294114947084) (lf 8707908120375079010326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662549)) (node (node (lf 42333143965709) (lf 7084333437505344225310) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 1044926383417786406) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 1153029268558086192) (lf 16577650899) (lf 16577650899)) (lf 3318163)) (node (node (lf 1204243) (lf 7084360467899201519662) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 1130537662727225452) (lf 1581241) (lf 1581241)) (lf 6510338079) (lf 3293511)) (node (node (lf 1253401) (lf 9371909876321398472788) (lf 1253401) (lf 1253401)) (node (lf 1153027620231119024) (lf 82472901722126) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040911047) (lf 7822122127965194256400))) (node (node (node (lf 2617434119) (lf 139648178307096) (lf 2617434119) (lf 2617434119)) (node (lf 828759099600830600) (lf 1130512368188047382) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854107422429315212) (lf 127555160834096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114783927)) (node (node (lf 17043571204107) (lf 9371864810638310735902) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936804533563976614036) (lf 1130538758212337712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843413) (lf 8560181064089500958776) (lf 1843413) (lf 1843413)) (lf 3522833)) (node (node (lf 46731190509573) (lf 117659421818926) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466539) (lf 7674521149379438624776) (lf 1466539) (lf 1466539)) (lf 15101321425) (lf 3473761)) (node (node (lf 253979) (lf 1130531058946473992) (lf 253979) (lf 253979)) (node (lf 12027736550504451858438) (lf 114359142055956) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943787) (lf 7379481334988652527632))) (node (node (node (lf 40133852274697) (lf 6715398554930970476572) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060943) (lf 16845930564) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329734856) (lf 135253084520516) (lf 123159329734856) (lf 123159329734856)) (lf 2007225)) (node (node (lf 783713206245908614) (lf 109963242962996) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 100617327796375) (lf 1044942876092203076) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1153056757691367492) (lf 2056413) (lf 2056413)) (lf 3195173)) (node (node (lf 117110136283269) (lf 7527136373262611120182) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 7674674271766769500168) (lf 12685058205) (lf 12685058205)) (lf 7852597349) (lf 3309941)) (node (node (lf 10551960982613777399830) (lf 936833944040112140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 8707800032884510294036) (lf 57729259970569) (lf 57729259970569)) (lf 8523735087) (lf 117657408552976)))) (node (node (node (node (lf 872488965) (lf 112160387203096) (lf 872488965) (lf 872488965)) (node (lf 1324114368627269638) (lf 1130485979774369812) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107132035209) (lf 1153022669743390742) (lf 128107132035209) (lf 128107132035209)) (lf 7986913395)) (node (node (lf 1006739467) (lf 95668115193886) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 882795697320525860) (lf 4362477585) (lf 4362477585)) (node (lf 14295916741) (lf 135255903092846) (lf 14295916741) (lf 14295916741)) (lf 9445881521099197104318)) (node (node (lf 114908697059465) (lf 117661435084876) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526455) (lf 140754334302278) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1153052362329145452) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 118209782161559) (lf 9371909865326282195008) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325167) (lf 1153049057083326472) (lf 17114325167) (lf 17114325167)) (lf 7047274567) (lf 3506559))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 1098963531162615828) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 101166076067876) (lf 112713566560397) (lf 112713566560397)) (lf 16443416757)) (node (node (lf 112709673787531) (lf 9371729702649489375262) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 1130534359494672422) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 8781587024572645507120) (lf 14430036119) (lf 14430036119)) (lf 3449251)) (node (node (lf 12013723795) (lf 7527091332868290822190) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 140754334695542) (lf 499755) (lf 499755)) (lf 15101321431) (lf 3342667)) (node (node (lf 31337759285257) (lf 1130485978969063432) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940561512800755716) (lf 130851414065166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15503777959) (lf 86871082516496))) (node (node (node (lf 10134560903) (lf 6715326497336932417564) (lf 10134560903) (lf 10134560903)) (node (lf 1044936280432230536) (lf 1130534358420930582) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436448841) (lf 108863999754296) (lf 5436448841) (lf 5436448841)) (lf 140204310192311)) (node (node (lf 9961448974183116652550) (lf 9371900839435329765406) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 1130517868027969592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843401) (lf 7674737355146901635140) (lf 1843401) (lf 1843401)) (lf 3424537)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056363) (lf 101164197019656) (lf 2056363) (lf 2056363)) (lf 1153045214564942032) (lf 3195235)) (node (node (lf 1269899) (lf 1130537656016338952) (lf 1269899) (lf 1269899)) (node (lf 126457260597382) (lf 135249863294996) (lf 126457260597382) (lf 126457260597382)) (lf 893035) (lf 7084360451406527102992))) (node (node (node (lf 9740205143286557491204) (lf 98966515908636) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221931) (lf 16846028880) (lf 131403519221931) (lf 131403519221931)) (node (lf 1008921229187940496) (lf 129755660517446) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1908921)) (node (node (lf 26939175854093) (lf 139650057355316) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010591510958326464662) (lf 1130534361507938372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 1153035867104346182) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 7822230220957885309060) (lf 112162400469046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592287) (lf 7674728314962298044424) (lf 4362592287) (lf 4362592287)) (lf 7315693605) (lf 3252619)) (node (node (lf 999903581552459926) (lf 1130537656284774412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512069) (lf 91269531746326) (lf 13490512069) (lf 13490512069)) (lf 1144045712696983726) (lf 85772107743256))))) (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (node (lf 160535408844804) (lf 738675560569667598) (lf 160535408844804) (lf 160535408844804)) (node (lf 114912455614601) (lf 127553416003606) (lf 114912455614601) (lf 114912455614601)) (lf 7449976937)) (node (node (lf 10268778631) (lf 7527136358968959959068) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 15973179502) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 129756331606096) (lf 14295916691) (lf 14295916691)) (lf 208914994659388)) (node (node (lf 26939175837705) (lf 117659958689846) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 140754334285892) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1153056757825585222) (lf 2056395) (lf 2056395)) (lf 3309863)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 7674737322161552801800) (lf 4228243487) (lf 4228243487)) (lf 15638241477) (lf 3219847))) (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 1130494775867523092) (lf 15503646887) (lf 15503646887)) (node (lf 13758980235) (lf 7674737329858134196246) (lf 13758980235) (lf 13758980235)) (lf 9224480056519836713138)) (node (node (lf 13624270987) (lf 1294366) (lf 13624270987) (lf 13624270987)) (node (lf 105564995960976) (lf 1130500274633703462) (lf 105564995960976) (lf 105564995960976)) (node (lf 134704470204565) (lf 8707908128071660404772) (lf 134704470204565) (lf 134704470204565)) (lf 17248821441)) (node (node (lf 114910844559497) (lf 1835104) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953526453) (lf 1130537660848177232) (lf 12953526453) (lf 12953526453)) (lf 14832804045) (lf 3547567)) (node (node (lf 118208171532423) (lf 116561923440716) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047669808) (lf 129751768203276) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7986798663) (lf 6715299469142098378768))) (node (node (node (lf 1006706695) (lf 105563317338136) (lf 1006706695) (lf 1006706695)) (node (lf 15637815461) (lf 16845553686) (lf 15637815461) (lf 15637815461)) (node (lf 130306960629957) (lf 108862791794726) (lf 130306960629957) (lf 130306960629957)) (lf 69826975031351)) (node (node (lf 112710479093893) (lf 100066161770526) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 1130511270421233712) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150857) (lf 1153051258790969392) (lf 14430150857) (lf 14430150857)) (lf 3293449)) (node (node (lf 29139004465171) (lf 7527136368864564609070) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 7674512142180183867400) (lf 1548459) (lf 1548459)) (lf 17114587295) (lf 3424599)) (node (node (lf 10268893333) (lf 1130504670667014152) (lf 10268893333) (lf 10268893333)) (node (lf 1026937276964864197) (lf 82473304375316) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1908965) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 16845668388) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 135252279214136) (lf 53331750363153) (lf 53331750363153)) (lf 17249001657)) (node (node (lf 96217938927759) (lf 112161863598126) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508519) (lf 1130537659237564472) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 8707800059272789360708) (lf 778333) (lf 778333)) (lf 3522845)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 129751499767816) (lf 4362575901) (lf 4362575901)) (lf 1990885) (lf 3260777)) (node (node (lf 846763051944411276) (lf 10403020812) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 7305793440084505690132) (lf 57729259987013) (lf 57729259987013)) (lf 130307833233612) (lf 7822239221555506102288)))) (node (node (node (node (lf 1138821) (lf 6641539518842936737816) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 1130511268139532302) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 17181098006) (lf 14027399365) (lf 14027399365)) (lf 7449944113)) (node (node (lf 10268778629) (lf 9371846795140289593372) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715651726) (lf 16510050422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1089988771796639890) (lf 129757942218856) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1720444884563509310)) (node (node (lf 10035244958226898321416) (lf 1572928) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737953542169) (lf 1130533262130511942) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 1153049061915164752) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 84023517546404981246148614) (lf 109964048269376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953575599) (lf 1153030365385375752) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 3441021))) (node (node (node (lf 4630814725) (lf 7527055291976643887128) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 891797948303196180) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 8560226081394077073430) (lf 44535388872717) (lf 44535388872717)) (lf 7852564565)) (node (node (lf 15944059559947) (lf 139648580960286) (lf 15944059559947) (lf 15944059559947)) (node (lf 12148170899) (lf 891803996086911014) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1153035864956862502) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 936845489248256140) (lf 123159664394326) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1515701) (lf 1130538761970434152) (lf 1515701) (lf 1515701)) (lf 1826911) (lf 3342661)) (node (node (lf 7896026205551489900690) (lf 139652204838996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9445602264933595545776) (lf 8707908114877520871436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15638257863) (lf 85771570872336))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (node (lf 12416589961) (lf 1130504671606538262) (lf 12416589961) (lf 12416589961)) (node (lf 8117504253868195217548) (lf 17181229094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880247)) (node (node (lf 918820095354028164) (lf 9371846796239801221150) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 1130533260654116912) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255833) (lf 8560172056890246201400) (lf 15101255833) (lf 15101255833)) (lf 3244301)) (node (node (lf 46731190542357) (lf 112161863598126) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564843) (lf 6124994647185017716744) (lf 1564843) (lf 1564843)) (lf 1585320401457348688) (lf 3375457)) (node (node (lf 12416393353) (lf 1130512367248523272) (lf 12416393353) (lf 12416393353)) (node (lf 1026937276964839556) (lf 101165002326036) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13355938164705535279146) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 34637904994343) (lf 12349300792) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724066449) (lf 127556503011396) (lf 114912724066449) (lf 114912724066449)) (lf 2105589)) (node (node (lf 711647915559436422) (lf 139649654702126) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 1130512371275055172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 9076843027138708570180) (lf 1827037) (lf 1827037)) (lf 3473695)) (node (node (lf 99516339626117) (lf 116560312827956) (lf 99516339626117) (lf 99516339626117)) (node (lf 499741) (lf 7305658325498614562824) (lf 499741) (lf 499741)) (lf 133056612319460) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 882790748511567884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 7674737328758622568468) (lf 57729259986953) (lf 57729259986953)) (lf 130307833233612) (lf 109960827043856)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1044920335231418382) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 9076590800270807924758) (lf 13490495625) (lf 13490495625)) (lf 7315529777)) (node (node (lf 13490069641) (lf 116558702215196) (lf 13490069641) (lf 13490069641)) (node (lf 35737416622097) (lf 747687708499165220) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 130857722298476) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334)) (node (node (lf 97316511015053) (lf 1638472) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 1107994370387132486) (lf 12416639157) (lf 12416639157)) (node (lf 761941) (lf 8781713156148537688168) (lf 761941) (lf 761941)) (lf 3277113)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 1153035862943596552) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3383707))) (node (node (node (lf 13221568645) (lf 9371729699350954491928) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 1130531059751780372) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082885) (lf 8781695096670051434518) (lf 114912724082885) (lf 114912724082885)) (lf 16443662517)) (node (node (lf 9887797105876965343236) (lf 95668115193886) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308920467) (lf 1130531060959739942) (lf 16308920467) (lf 16308920467)) (node (lf 14430134423) (lf 1153030368069730352) (lf 14430134423) (lf 14430134423)) (lf 3326211)) (node (node (lf 1543675923) (lf 7527082325669036064814) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 1130537662861443182) (lf 12953526425) (lf 12953526425)) (lf 8523604055) (lf 3342663)) (node (node (lf 13745439023113) (lf 698134917183275016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620096901296) (lf 91268994875406) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16040911015) (lf 9371648630159615164432))) (node (node (node (lf 4764917767) (lf 8265105198911463276568) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432230564) (lf 936833944711200790) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8707854109071898083468) (lf 135251742343216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577781943)) (node (node (lf 17043571204103) (lf 116558836432926) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857885867424759972) (lf 1130511270958104632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 8560226100085774745656) (lf 15101239449) (lf 15101239449)) (lf 3277077)) (node (node (lf 46732801187861) (lf 123156980039726) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466523) (lf 8559964864919107715080) (lf 1466523) (lf 1466523)) (lf 17248821471) (lf 3490145)) (node (node (lf 1286299) (lf 1130533257969762312) (lf 1286299) (lf 1286299)) (node (lf 127008023060679) (lf 127553281785876) (lf 127008023060679) (lf 127008023060679)) (lf 15772246187) (lf 7527055287578597376016))) (node (node (node (lf 9739988966106397196292) (lf 95667980976156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049777679) (lf 13288824902) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912656949392) (lf 17181474884) (lf 114912656949392) (lf 114912656949392)) (lf 2105577)) (node (node (lf 783713206178758790) (lf 112162266251316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 1130531062973005892) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 8560226107782356140102) (lf 1810587) (lf 1810587)) (lf 3227941)) (node (node (lf 7822122132367603810436) (lf 105565330604086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 8560117987306438590472) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3342709)) (node (node (lf 10551960982613777399822) (lf 1044920335097200652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 8707908119275567382548) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485231) (lf 123154966773776)))) (node (node (node (node (lf 1409359877) (lf 1245208) (lf 1409359877) (lf 1409359877)) (node (lf 1324114369164140550) (lf 10403086356) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8560226109437932765320) (lf 7305793441184017317910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662547)) (node (node (lf 5033287691) (lf 98966650126366) (lf 5033287691) (lf 5033287691)) (node (lf 12953460911) (lf 891802896575283236) (lf 12953460911) (lf 12953460911)) (node (lf 14295916693) (lf 17181818990) (lf 14295916693) (lf 14295916693)) (lf 9408965512754617893054)) (node (node (lf 114910844559503) (lf 123158993305676) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115288719513) (lf 1130531063778312272) (lf 106115288719513) (lf 106115288719513)) (lf 761885) (lf 3375425)) (node (node (lf 100615985488019) (lf 112163608428616) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 1153051256106614792) (lf 17114325151) (lf 17114325151)) (lf 7047274535) (lf 3539327))) (node (node (node (lf 11074183301) (lf 7896017195049270280216) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 1130537656821645332) (lf 15637880999) (lf 15637880999)) (node (lf 121510062301381) (lf 108862657576996) (lf 121510062301381) (lf 121510062301381)) (lf 134705544077493)) (node (node (lf 112710479093899) (lf 7527082316872943042590) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 1130537658029604902) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 8707908134668730171440) (lf 135804116164759) (lf 135804116164759)) (lf 3514795)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 76974940848136) (lf 516147) (lf 516147)) (lf 17114603743) (lf 3490125)) (node (node (lf 1261038683667218452) (lf 10402988040) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11953940565910847266820) (lf 135249460641806) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9076870068535266164902) (lf 9371657637358869921808))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (node (lf 1044936280432214152) (lf 1130537656955863062) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6510223437) (lf 114361557975096) (lf 6510223437) (lf 6510223437)) (lf 9372058511608756486326)) (node (node (lf 87420906365067) (lf 9371909846634584522782) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 1130531062167699512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101141145) (lf 8560181070686570725444) (lf 15101141145) (lf 15101141145)) (lf 3375389)) (node (node (lf 99516339626131) (lf 7896026217641687826484) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 107761266884616) (lf 2056347) (lf 2056347)) (lf 942183) (lf 3228003)) (node (node (lf 33537050976269) (lf 1130538755527983112) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575462789254) (lf 17181081620) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315742797) (lf 98965710602256))) (node (node (node (lf 9740205143287027277830) (lf 9371756723147742019612) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318524477583) (lf 15570526312) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 130855172161606) (lf 1728595) (lf 1728595)) (lf 1153056760913526968)) (node (node (lf 44531361898509) (lf 105565330604086) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 1098986071620747332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 8707908146763358076998) (lf 1826971) (lf 1826971)) (lf 3162407)) (node (node (lf 1237015) (lf 7896125297933001785398) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 8560172030501967134728) (lf 8523358271) (lf 8523358271)) (lf 7852564549) (lf 3277175)) (node (node (lf 999903581552459918) (lf 140747891376140) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147973) (lf 96767089967126) (lf 128106595147973) (lf 128106595147973)) (lf 131407344877742) (lf 6420169582758764707864))))) (node (node (node (node (node (lf 90119) (lf 9371648634557661675544) (lf 90119) (lf 90119)) (node (lf 1315106070263537668) (lf 747682759824424974) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 15638012103) (lf 129752439291926) (lf 15638012103) (lf 15638012103)) (lf 7449976913)) (node (node (lf 13490004103) (lf 105563585773596) (lf 13490004103) (lf 13490004103)) (node (lf 7010555477762724118670) (lf 16846274670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 130855843250256) (lf 16309215443) (lf 16309215443)) (lf 208914457788476)) (node (node (lf 44531361882121) (lf 123157516910646) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 936857584546742342) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 8707908152260916215888) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 30238650327059) (lf 7896161326730020814902) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341871) (lf 8560181037701221892104) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3375485))) (node (node (node (lf 4630618117) (lf 6641611576436974796824) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 1130504671472320532) (lf 100617059360903) (lf 100617059360903)) (node (lf 128656552321162) (lf 8560181045397803286550) (lf 128656552321162) (lf 128656552321162)) (lf 2007157)) (node (node (lf 13624500363) (lf 116558836432926) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1130504672680280102) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 6789194543922755797030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304291655872)) (node (node (lf 792713258540826760) (lf 2080894) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106115288703129) (lf 1130533264412213352) (lf 106115288703129) (lf 106115288703129)) (lf 14832803997) (lf 3178821)) (node (node (lf 118209782210711) (lf 117661435084876) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187618913452080) (lf 135249326424076) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7986798631) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 7822284261949826400280) (lf 1543577607) (lf 1543577607)) (node (lf 12416491657) (lf 738675561106538518) (lf 12416491657) (lf 12416491657)) (node (lf 121509793800333) (lf 114360350015526) (lf 121509793800333) (lf 121509793800333)) (lf 13798700558169410289718)) (node (node (lf 702640716170477700) (lf 7527136360068471586846) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573477) (lf 1130512369932877872) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761493) (lf 1153052358302613552) (lf 1761493) (lf 1761493)) (lf 3326217)) (node (node (lf 46731190509587) (lf 105564793733166) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548443) (lf 8559955857719852957704) (lf 1548443) (lf 1548443)) (lf 1843297) (lf 3490135)) (node (node (lf 10268893321) (lf 882790748243132424) (lf 10268893321) (lf 10268893321)) (node (lf 954875284611965060) (lf 7674521155976508391444) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908937) (lf 109960827043856))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (node (lf 128654538793098) (lf 16845684774) (lf 128654538793098) (lf 128654538793098)) (node (lf 5436416017) (lf 17181376568) (lf 5436416017) (lf 5436416017)) (lf 2023657)) (node (node (lf 96217938911371) (lf 1425454) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 1130538758749208632) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 9076734940747651481668) (lf 761939) (lf 761939)) (lf 3359007)) (node (node (lf 117108525703317) (lf 9371846808334429126708) (lf 117108525703317) (lf 117108525703317)) (node (lf 532541) (lf 130851011411976) (lf 532541) (lf 532541)) (lf 1925351) (lf 3309929)) (node (node (lf 990878240020267148) (lf 738675560435449868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 7674728321559367811092) (lf 40136939708425) (lf 40136939708425)) (lf 15906717924) (lf 7527136352371890192400)))) (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (node (lf 125356406513796) (lf 891797947900542990) (lf 125356406513796) (lf 125356406513796)) (node (lf 128107132035269) (lf 6494001593950499291158) (lf 128107132035269) (lf 128107132035269)) (lf 7449747505)) (node (node (lf 13490004101) (lf 112160655638556) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715618958) (lf 16846340214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 130857453863016) (lf 1744981) (lf 1744981)) (lf 1720444884026638398)) (node (node (lf 10035389090457605750796) (lf 117660629778496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1405154423445291032) (lf 1071965573368102982) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321741) (lf 8781713142954398154832) (lf 6510321741) (lf 6510321741)) (lf 3359031)) (node (node (lf 87421443301523) (lf 112163071557696) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953575583) (lf 8560226073697495678984) (lf 12953575583) (lf 12953575583)) (lf 16443547845) (lf 3506557))) (node (node (node (lf 9463472261) (lf 95667712540696) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 1130512368053829652) (lf 12416508069) (lf 12416508069)) (node (lf 59928820162573) (lf 8707800033984021921814) (lf 59928820162573) (lf 59928820162573)) (lf 7852433461)) (node (node (lf 42333143932939) (lf 6641611579735509680158) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 1130512369261789222) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 8707908129171172032550) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3285391)) (node (node (lf 936845489248256136) (lf 139652339056726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416622745) (lf 140754334580840) (lf 12416622745) (lf 12416622745)) (lf 6510338135) (lf 3162439)) (node (node (lf 7896026202252887867526) (lf 123159664394326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231151800) (lf 81373390077966) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638257831) (lf 6641530507245635469328))) (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (node (lf 15637815433) (lf 1130511268676403222) (lf 15637815433) (lf 15637815433)) (node (lf 8707800064226900869260) (lf 108863462883376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783975)) (node (node (lf 918820095555379332) (lf 112160789856286) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915996881045) (lf 1130534360165761072) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761481) (lf 1153029269094957112) (lf 1761481) (lf 1761481)) (lf 3244303)) (node (node (lf 46732801155093) (lf 7822338317239982850094) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564827) (lf 7231799291609604079624) (lf 1564827) (lf 1564827)) (lf 193520556818512) (lf 3408225)) (node (node (lf 828746454143238280) (lf 936833943771676680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 107762072190996) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 139647641436176))) (node (node (node (lf 13745036271623) (lf 117658213859356) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189316623) (lf 16845832248) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 129755526299716) (lf 123709085556881) (lf 123709085556881)) (lf 17248985273)) (node (node (lf 783705509597364358) (lf 100067638165556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 936856485035114564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 1153049061109858372) (lf 1810643) (lf 1810643)) (lf 3490079)) (node (node (lf 117108525670533) (lf 117659824472116) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559221) (lf 7231952413996934955016) (lf 12953559221) (lf 12953559221)) (lf 1876069) (lf 3408241)) (node (node (lf 1302559) (lf 1130511268005314572) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 8560181044298291658772) (lf 57729796874309) (lf 57729796874309)) (lf 15906668748) (lf 112159850332176)))) (node (node (node (node (lf 80273610948740) (lf 100065759117336) (lf 80273610948740) (lf 80273610948740)) (node (lf 1324087980348203014) (lf 1071941932995690510) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 128106595131529) (lf 7305739397988488773654) (lf 128106595131529) (lf 128106595131529)) (lf 7047094321)) (node (node (lf 13490135177) (lf 117658213859356) (lf 13490135177) (lf 13490135177)) (node (lf 4362477615) (lf 828752501791981604) (lf 4362477615) (lf 4362477615)) (node (lf 12544200348022960848916) (lf 135255768875116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9445881521099734106302)) (node (node (lf 114908697059469) (lf 1671244) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107974297) (lf 1130538759688732742) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 1153051262549065832) (lf 6241820701) (lf 6241820701)) (lf 3359035)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325175) (lf 8707908112678497615880) (lf 17114325175) (lf 17114325175)) (lf 7449944167) (lf 3408255))) (node (node (node (lf 10000375941) (lf 6715425574329711493144) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1130533258775068692) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323595) (lf 1153049058022850582) (lf 130306155323595) (lf 130306155323595)) (lf 16443547861)) (node (node (lf 9887797112474236461060) (lf 7822203200455068467230) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1089971177462849682) (lf 1130533259983028262) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14967038151) (lf 8560226095687728234544) (lf 14967038151) (lf 14967038151)) (lf 3350935)) (node (node (lf 10134659219) (lf 7084369475098456277038) (lf 10134659219) (lf 10134659219)) (node (lf 1515673) (lf 1130538762373087342) (lf 1515673) (lf 1515673)) (lf 6376054815) (lf 3457353)) (node (node (lf 31337759301653) (lf 698136016694919176) (lf 31337759301653) (lf 31337759301653)) (node (lf 1613893) (lf 108861181181966) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 86871082516496))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881714614408) (lf 1130531059885998102) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712209) (lf 17181311024) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 1130512370469748792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745097) (lf 1153035866164822072) (lf 1745097) (lf 1745097)) (lf 3162391)) (node (node (lf 83418980840614172431630340) (lf 139649654702126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056371) (lf 8707538817509052563464) (lf 2056371) (lf 2056371)) (lf 15101305041) (lf 3514795)) (node (node (lf 1302683) (lf 1071941932593037320) (lf 1302683) (lf 1302683)) (node (lf 126458200129735) (lf 129752305074196) (lf 126458200129735) (lf 126458200129735)) (lf 9224444023324234301610) (lf 95667175669776))) (node (node (node (lf 79791760533807327459983364) (lf 6715425576528734748700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169870) (lf 16845946950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159329734800) (lf 114362497499206) (lf 123159329734800) (lf 123159329734800)) (lf 17248886969)) (node (node (lf 1187857) (lf 1474612) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1130533261996294212) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 8707800060372300988486) (lf 1827027) (lf 1827027)) (lf 3260709)) (node (node (lf 7822230220957885309074) (lf 109963377180726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592311) (lf 1153022668803866632) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3162487)) (node (node (lf 855771350710796430) (lf 1071941932861472780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12101532530700077006856) (lf 1153049057888632852) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 140203773452463) (lf 139647641436176)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 16845537300) (lf 12282355879) (lf 12282355879)) (node (lf 7181279307) (lf 7674728322658879438870) (lf 7181279307) (lf 7181279307)) (lf 16443662515)) (node (node (lf 9597722763) (lf 100066161770526) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 1130512369127571492) (lf 11879702673) (lf 11879702673)) (node (lf 14832803989) (lf 135256305746036) (lf 14832803989) (lf 14832803989)) (lf 17249067233)) (node (node (lf 97316510998665) (lf 139651667968076) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953526455) (lf 1130533262801600592) (lf 12953526455) (lf 12953526455)) (lf 15101305045) (lf 3408193)) (node (node (lf 118208171532435) (lf 117661166649416) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581121) (lf 1153056753664835592) (lf 1581121) (lf 1581121)) (lf 7986864231) (lf 5756068777307456864272))) (node (node (node (lf 13221666949) (lf 7084369463003828371480) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 1130538756333289492) (lf 15637733513) (lf 15637733513)) (node (lf 130306155323589) (lf 114360215797796) (lf 130306155323589) (lf 130306155323589)) (lf 1103514964915290292)) (node (node (lf 86321394720901) (lf 98966650126366) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864341) (lf 1130538757541249062) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 8781695110963702595632) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 7822239238048180518958) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455200006170) (lf 78074452492296) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15101321375) (lf 3424597)) (node (node (lf 1261038683667218440) (lf 16845438984) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 117111747322053) (lf 17181032462) (lf 117111747322053) (lf 117111747322053)) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 13355786375) (lf 9371657643955939688476) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1130538756467507222) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 127555697705016) (lf 53331750395921) (lf 53331750395921)) (lf 17249001717)) (node (node (lf 96216999387275) (lf 98967723868206) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 1130533261190987832) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 8707755023276515573828) (lf 1843353) (lf 1843353)) (lf 3391773)) (node (node (lf 117108525670547) (lf 7527136372163099492404) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150015983770) (lf 108860778528776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1594336947366314084) (lf 3309923)) (node (node (lf 51129237020685) (lf 140754333794312) (lf 51129237020685) (lf 51129237020685)) (node (lf 126458200121478) (lf 1153012774004375572) (lf 126458200121478) (lf 126458200121478)) (lf 893029) (lf 7822230214356251344912))) (node (node (node (lf 9740205143287027277828) (lf 7527091322972686172188) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 131403519221927) (lf 16846225512) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 135253218738246) (lf 5839167571) (lf 5839167571)) (lf 2089211)) (node (node (lf 26939175854089) (lf 112162400469046) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 1130537660042870852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 9076843028238220197958) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 17044108140563) (lf 116560447045686) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228309039) (lf 8707745983091911983112) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 3342711)) (node (node (lf 8191210140077751713934) (lf 1130485979371716622) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 101165136543766) (lf 110514274869385) (lf 110514274869385)) (lf 139654017663150) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 1161938600137375748) (lf 86871619387416) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12148056197) (lf 1130494775464869902) (lf 12148056197) (lf 12148056197)) (node (lf 13490512009) (lf 130851950936086) (lf 13490512009) (lf 13490512009)) (lf 7449976881)) (node (node (lf 84122371432581) (lf 7822284264148849655836) (lf 84122371432581) (lf 84122371432581)) (node (lf 8781505959783715651750) (lf 16846323828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 135253889826896) (lf 14430134419) (lf 14430134419)) (lf 2089087)) (node (node (lf 44533509398541) (lf 139650191573046) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772813337) (lf 1130517868967493702) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 8781695128555888640080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309867)) (node (node (lf 30238650327047) (lf 9371900852629469298742) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 8707754990291166740488) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3391869))) (node (node (node (lf 2483200005) (lf 6715398552731947221016) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 882790749048438804) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 8707754997987748134934) (lf 1679437) (lf 1679437)) (lf 7852679253)) (node (node (lf 7453250302387237781643) (lf 117658348077086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 882796796832153638) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9076590809066900946982) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 936828446616682632) (lf 117661971955796) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 1130534363923857512) (lf 12953526453) (lf 12953526453)) (lf 14832738461) (lf 3195205)) (node (node (lf 118209782145159) (lf 139651667968076) (lf 118209782145159) (lf 118209782145159)) (node (lf 141300197695665) (lf 17181016076) (lf 141300197695665) (lf 141300197695665)) (lf 6912794663) (lf 7822104113566684741648))) (node (node (node (lf 2617319431) (lf 9371810764144247308312) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 1130494776001740822) (lf 15637880997) (lf 15637880997)) (node (lf 130305886822541) (lf 130853024677926) (lf 130305886822541) (lf 130305886822541)) (lf 17114783987)) (node (node (lf 918813498284261508) (lf 105563719991326) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447573) (lf 1130517867491098672) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 7305793459875714990136) (lf 14430150809) (lf 14430150809)) (lf 3178765)) (node (node (lf 15944596496389) (lf 9371810776238875213870) (lf 15944596496389) (lf 15944596496389)) (node (lf 2056381) (lf 1153002877594271752) (lf 2056381) (lf 2056381)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 10268876937) (lf 1130511267736879112) (lf 10268876937) (lf 10268876937)) (node (lf 1026932878649892996) (lf 1153003977911222292) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449976939) (lf 112159850332176))) (node (node (node (lf 13355901063) (lf 112160655638556) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 11812429872) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 108864805060676) (lf 6510223377) (lf 6510223377)) (lf 2023609)) (node (node (lf 96217938911367) (lf 116559910174766) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 140749837656120) (lf 65424633258007) (lf 65424633258007)) (node (lf 778323) (lf 1153035866970128452) (lf 778323) (lf 778323)) (lf 3408159)) (node (node (lf 99516071190661) (lf 112162266251316) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074909) (lf 135249057988616) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3342697)) (node (node (lf 990895282651873428) (lf 747682759690207244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874311) (lf 8560172037099036901396) (lf 57729796874311) (lf 57729796874311)) (lf 130307833233612) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 9371657641756916432920) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 936833944174329870) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 7305658333195195957270) (lf 114912455598217) (lf 114912455598217)) (lf 7315726417)) (node (node (lf 10268844169) (lf 7822338307344378200092) (lf 10268844169) (lf 10268844169)) (node (lf 8781505959233624260750) (lf 2097307) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 135255500439656) (lf 64327135158293) (lf 64327135158293)) (lf 14093884494345342271550)) (node (node (lf 10035389090457605750792) (lf 139650862661696) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1405158271937331224) (lf 1130534361642156102) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794717) (lf 1153051260938453072) (lf 794717) (lf 794717)) (lf 3424567)) (node (node (lf 100615582834835) (lf 7822338327135587500096) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114341567) (lf 8707800026287440527368) (lf 17114341567) (lf 17114341567)) (lf 16443547813) (lf 3539325))) (node (node (node (lf 10000343173) (lf 7822203197156533583896) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 936833944576983060) (lf 11208532105) (lf 11208532105)) (node (lf 59928551661581) (lf 8781587010278994346006) (lf 59928551661581) (lf 59928551661581)) (lf 13724904574675183108148)) (node (node (lf 15944059559941) (lf 6715398556030482104350) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282388627) (lf 1130517866820010022) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 9076626843361478115376) (lf 14430134471) (lf 14430134471)) (lf 3293443)) (node (node (lf 936845489248239752) (lf 6715425586424339398702) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953526425) (lf 1130534364192292972) (lf 12953526425) (lf 12953526425)) (lf 8523620447) (lf 3211591)) (node (node (lf 7896026205551489900678) (lf 139652339056726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1153027620231151792) (lf 1153002877996924942) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577847527) (lf 85771570872336))) (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (node (lf 15637880969) (lf 891797948437413910) (lf 15637880969) (lf 15637880969)) (node (lf 8707854109071898132620) (lf 114361021104176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783959)) (node (node (lf 1171471) (lf 7896125284738862252062) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 1130537658700693552) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761433) (lf 7674737348549831868472) (lf 1761433) (lf 1761433)) (lf 3457297)) (node (node (lf 29139004465157) (lf 116559910174766) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056383) (lf 7305586267904576503816) (lf 2056383) (lf 2056383)) (lf 193520556802128) (lf 3440993)) (node (node (lf 237595) (lf 1130517864806744072) (lf 237595) (lf 237595)) (node (lf 1468229558448218118) (lf 108861583835156) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040943819) (lf 6715398548333900709904))) (node (node (node (lf 40133315338247) (lf 139648446742556) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026184060967) (lf 13154607172) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085524113) (lf 130855037943876) (lf 123709085524113) (lf 123709085524113)) (lf 2007273)) (node (node (lf 783713206245908618) (lf 105565196386356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669463) (lf 1130517868833275972) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1153052359644790852) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559197) (lf 7305739390291907379208) (lf 12953559197) (lf 12953559197)) (lf 7315726437) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 891797947766325260) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 8560226080294565445652) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 1324114369164197927) (lf 1130534357884059662) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14027399305) (lf 7674674279463350894614) (lf 14027399305) (lf 14027399305)) (lf 1657385143260282928)) (node (node (lf 7379382255801213173892) (lf 139648446742556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719377) (lf 1130504672546062372) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262509879316) (lf 17181802604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445881521099733975230)) (node (node (lf 97316511015049) (lf 116561923440716) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639157) (lf 140750777180230) (lf 12416639157) (lf 12416639157)) (node (lf 761933) (lf 1153052362060709992) (lf 761933) (lf 761933)) (lf 3522875)) (node (node (lf 100615582834823) (lf 139650862661696) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819226783) (lf 9076842994153359736840) (lf 12819226783) (lf 12819226783)) (lf 7986815079) (lf 3441023))) (node (node (node (lf 11074117765) (lf 7084360455804573614104) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 1130534358286712852) (lf 15637815463) (lf 15637815463)) (node (lf 114912724082829) (lf 1153052356557783062) (lf 114912724082829) (lf 114912724082829)) (lf 16443547829)) (node (node (lf 86321394720907) (lf 7895990176750040891422) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 1071947981182058534) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 8707800048277673082928) (lf 16577650887) (lf 16577650887)) (lf 3416479)) (node (node (lf 14161191059) (lf 7379517380278345973806) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 1130538762775740532) (lf 516157) (lf 516157)) (lf 8523603999) (lf 3244363)) (node (node (lf 31337759301641) (lf 1130484879457419272) (lf 31337759301641) (lf 31337759301641)) (node (lf 46734412161093) (lf 114358739402766) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 6715326490739862650896))) (node (node (node (lf 9597689991) (lf 6641539521041959993372) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279761125512) (lf 1130533258909286422) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 53331750395977) (lf 107764488110136) (lf 53331750395977) (lf 53331750395977)) (lf 140204310421687)) (node (node (lf 25840603750411) (lf 139648580960286) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 936849887965347896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1745049) (lf 1153049060304551992) (lf 1745049) (lf 1745049)) (lf 3277079)) (node (node (lf 86321931657363) (lf 7527091336166825705524) (lf 86321931657363) (lf 86321931657363)) (node (lf 1400987) (lf 1153003977105915912) (lf 1400987) (lf 1400987)) (lf 17248821457) (lf 3539297)) (node (node (lf 1269907) (lf 1130534357481406472) (lf 1269907) (lf 1269907)) (node (lf 117661167575174) (lf 130851816718356) (lf 117661167575174) (lf 117661167575174)) (lf 1941613) (lf 7822203192758487072784))) (node (node (node (lf 9740205138888510980100) (lf 7084360458003596869660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318524510375) (lf 13959913552) (lf 97318524510375) (lf 97318524510375)) (node (lf 123159329702032) (lf 127556637229126) (lf 123159329702032) (lf 123159329702032)) (lf 2105529)) (node (node (lf 9346855575561) (lf 116560312827956) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 1071964473856475204) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 9076734941847163109446) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 7822230218758660702340) (lf 9371846809433940754486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592303) (lf 7305793433487435923464) (lf 4362592303) (lf 4362592303)) (lf 7852630117) (lf 3211639)) (node (node (lf 999886538786652302) (lf 1098963530625744908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912455614661) (lf 1153056754470141972) (lf 114912455614661) (lf 114912455614661)) (lf 139654017663206) (lf 9371900831738748370960)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 738675560972320788) (lf 11745419399) (lf 11745419399)) (node (lf 1486246156249423882) (lf 8560172038198548529174) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 16577880275)) (node (node (lf 13624254603) (lf 105563719991326) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783057) (lf 1130537657895387172) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 17181868148) (lf 16443416773) (lf 16443416773)) (lf 17249067201)) (node (node (lf 114908697043081) (lf 1736788) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 1130534362313244752) (lf 12416639129) (lf 12416639129)) (lf 15101305037) (lf 3506497)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 78074720927756) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 83572547584016))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 140747891441684) (lf 12416589989) (lf 12416589989)) (node (lf 114912724033677) (lf 135250937036836) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 112709673787525) (lf 9371756724247253647390) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 140754334040102) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1153049059767681072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 1220629) (lf 7896026214343152943150) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 81372987424776) (lf 1564861) (lf 1564861)) (lf 17114587351) (lf 3539285)) (node (node (lf 84122774184073) (lf 738675560167014408) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377247941) (lf 1153022669206519822) (lf 125908377247941) (lf 125908377247941)) (lf 1621353597059760200) (lf 98965710602256))) (node (node (node (lf 10134610055) (lf 95667980976156) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966160039946) (lf 140754333909014) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5436448785) (lf 129754720993336) (lf 5436448785) (lf 5436448785)) (lf 2023669)) (node (node (lf 87420906365063) (lf 100067235512366) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796967) (lf 1130534360702631992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1646745) (lf 1153030369411907652) (lf 1646745) (lf 1646745)) (lf 3440925)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 114358336749576) (lf 1548349) (lf 1548349)) (lf 1892581) (lf 3178857)) (node (node (lf 10478164998020038606868) (lf 698136016963354636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1646665) (lf 7674674278363839266836) (lf 1646665) (lf 1646665)) (lf 893005) (lf 7527091316375616405520))) (node (node (node (lf 84122371432583) (lf 100066027552796) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403519221903) (lf 15838961772) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 17181491270) (lf 14430150867) (lf 14430150867)) (lf 2056435)) (node (node (lf 44531361898505) (lf 1490998) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 1130538759554515012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1153049061244076102) (lf 2056403) (lf 2056403)) (lf 3227943)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 9076680864566774104072) (lf 4228309023) (lf 4228309023)) (lf 6778560549) (lf 3449251)) (node (node (lf 1351717) (lf 10403037198) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 108861718052886) (lf 14027399367) (lf 14027399367)) (lf 139654017630382) (lf 6715317487938654404632))))))
set_option maxRecDepth 524288 in
private def p22834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dd22f3c04700fb16946df407b8b9a179a000c07b000201f270bc01f0775361e2e685fa838307046c34e158b5217ea709c6dd0dcd36b6131835c8e4f36b43934e118b4a0ba410d4411807a1042707c5a70435104620883c89c1b09b410c4e0b8e62380c10c4e098736150c0fc4e078eca16fa6f3c2e1057a1c446f34e05894205ca701c7490e05380627b84489bff111c06347338ade16fa362c6c50e321ccc1e74dfd8b5e196c2b486009bf736743af4df984de08626cfc3fd1b3d37de0348d749beb163424f8da0800701140c5800300f137ce1748de69753007400c8ba88b47168c25583d09be33764024876500f21b0e3a486c29bdf16d4180c05d07b50bfe17f834906011b363bc86cc9bdb12e41ed4deb801206a26f4c2191b6201e26f3c59b00a2086a6f2c133036a0b8410d818b0e021b5e3b586d69bc7018c1ec4de18c9e19440d542db840e05c416bc2db06820b5a6efc4b707a906be1b288ee835706bc00881aa8d2b194434a4ddd86f214c45fd45ed802602ec69c45e98bda15842f44ddb83ca04d469c4dd98b3216fa6ebc591041907ee1a2833f0a7a07ea6eac393072e08a26e9c39105f1374609a81a89b9f19f42fe4dcd8b7e372e3af87810e5a0f3a6e4c0230405371e09a8176997302740764cb7813a031a65accb71972180c65a4d4583aa35142834dc582ba37123bfc5b704511c5e19e87230e2d1c3e17587970efe1c3a6e2c525074907a60e981e89b8712043114dc18d2217da6d4c0491b5136fe171821a9b7b099c2fd4dbb8b4e0f3a6dcc05507a136de154835c9b6b00f40b94db38b6615aa6d8c5ff0d7d12ce09d84b3091536be03b86f18de236b63c186c09b5717fc3af4da9879e01dc6d3c72d0f021afa6d2c3f307ce272a6d1cae3057228ea39ec77f0e7936862098d9f80660f223c3c56b0cfe187c28346b78f0e1adc3a685489b3b1e043964d9b80b2025a6cac67f1b2936662b983ed0771365e36586f29b2b186c2834d93857215d401382048e230c3437d87810e21363609a81729b1307e41cd83970bf903362a1839b0d310326064800b019934d61c98d3497f72fec2a44c4d83a20dfc0bf81f0988f0e3c33e86470d3e1a5a622c3771b19310e1b2850f0a5a30ee2a58bfb87422ee63a987550e3d07e60ea81f88dd314ec37446178a2e177c30b46e98cfa1a841d9c38f0d3105e625686b90dd105d60ba800d02f10ec61d9833f07612ed601e83c49767173c212406f80ce01ba3b1c67d0c8e1a5c27a86228db3152c356c68d0b5b1e443a540f18efe1b62037c4bd0b6a0f72036c5830785010602280470092010c07a806f00da040c2d680f1176a2ffc6268c4304f601042c986ac8e2715d410146ad846e31dc115823318761c4c62c4041808208dc63b82330452316411582f7187631f42ba85970d5903c608180f5008a011c02180410ec629045d88bf917f609ec2dc80f107ba35b42a0839303f11d8e081810501ea011c02180410ec636246278bb7188a2ecc2dc8d931ad92ece5dc8bb304fe311a5dcc27d04f62ee23b1c5ad02060414036806f01ea011c02180411b12313c5db8c4504f608dc6b68c8105da08ac2ca8c5b187a1c4e2ba86ad8b7e1d8c3568713061e0e741514d9381e206941ee4695872a1a526c8c2a905f5363e01e81769b1b0d941d04d8b8f021d7a6c3c13503591a6e33e869a8df31dac38945ad82060114023804300820b742d68d8717622fe45fd827b1ad916b616e810300de011c0248043008200045da8c4d188609ec11485930b5a08ac63b8c3b0aea1be26c4c0411af5361e6c38047008204146bd8c449b0f0b740818105008601046b68d87189e09ec5db4d878b7201041ff83d89b0b00fc00a4d83887a179a221c58908860f0a3b8cd830b7d1ac63588770942b285c50a85069b0735f43b04d818b2200fc1e34d7f8e921ca26bec7830de135ee25c83ff07ad35ce20087678b560f6237cc5bf0ece080c35ac6b50df1029e0ec80a68c3b0b142c7861d0c791b966b986e49af317bc1454d778cfa08a42d985b70d3535d62dc83d89ae71e4c3a54d7182da057400a41e78a4a079a6b7c7450a9535960e98d649adb16e411446cb8ef21b2a6b1c1d31ac51b4e3b586d29ad7147c2254d698f061c9a3a0c7930e81359e36e874c8e8b34b43a647438eaa1d1235cc6b90e8535962938d6386de07a234ac67d0d29358639387830ec1357e0ea81d901d535766aa8d5b8b9a17926a8c29b1aa11c2e385877f0f1535662d785f69aaf159c2b485f69aab157c2b085f68d771aec3c64d538f221e126a8c32f0751353e1928d1e9a9b030c0f44d4b9a7a0e7a6a4c71d0dbb1e2436e4d4781ce07ea6a2c13b03f1350e23e84ac9a83073c28d81de9a7f04fc0dd4d3d9a5a1c7269dc37102c60e9269cc1e903ca0dc40bb4d378a361a0a69ac1d5032607e2699c58d07911c8637785ff8f021bea2fec5fd0aca17fa077c0ef001e03c235ec6bd0e411c263c987089a6304d400a4d2f83aa07ea3b6c20704ad185e30b86850eda34b63c487869a571c6c694c7930dc9349e3cc86ed8eaa1bb23c8c7930f2134961d48d2386820bea690c3231a3f0db41d44d1d87421b863c887930e351aee35d86e083cf074c0b281e6874b074c0f343a3874a0cdc1d14d1b839e14441b181de8a9f0744298837903e115362a784e30a99) (q (ReplayFast.packedGroup 6 0x5ec31f82fc9e1308741424f078a42358a607c52103d12dae03383d68dd71b3c3754b4b981e2dac02a805316952dae6078b6b00a22d3a607c045008e01246074f058afe3722781c1bf1ba139d62048e749e03010c07e80729a63017c6984eff8b4e08626d7cdc9020636ba77ec0611d653bee00e86c11df335f43894ef7803a040c6d78ede808301e402080009deb14ec34b4ef380c637ba2bdc4930af53bc600f876a9ddf16442058e6c9ddb1d94775c59b0b7d3ba625383d49c5f159c7174ed38b223b4a229c57f08a53b9e2a08d2e9dcb00e41e246a987f21aa2771c0fd1b513b8600d81b90ed53b7e2ba8dc89dbb164401f83ca84cb17441324edb803e01e276cc507026e122a76bc3eb1bb1391600c80431c893b5625c83f90ef53b4e01f83c89da335841dc4ecf896a12bc28346d38da60812703c6c31c0d3b360d980789d9712845da4ec98afe0ee42138cb69d8f160c2068e6c9cf300f473c4e6d807239b26fcc57d1b9116862d08df89d870aec7614ec58afe0ee2200c5ab08013b0e2be82048bab10842ea4ec185520bf2369c6d302a936fe03b8db1043110062008de29b4f046c0764075808636fc6d380748d8f1a9c36380b29b3707146cd4ebf80ae044404e8e1c9c3f014470f4ebd897239da6e6c0550b3615cc1f18dcc8e5700ac1f1872b04091bd637a87609d770aa41c882fc8e5735f43b08dd88d6b1cac35a820482fb05f43534eb99b2615d43b846f59afa0812369c6d30de939961708e649d6f058c75ac3710a4e0e92396c27f01d9114e01583bb040a1234396444d889a13bc2294df18b4e01541378df09c3b169c02a85ff1c3a0862759c2830b6608a2758c1351cce374224ec5991b95126e24e849a86370c6c1d444e98a9213a43a64eaf826a363a756c2a905a13aae131856a8947128c1e545e38aca178a6ccc4291b313aa61ca835c9d4f355c32d4ea58dba346a751c34303d1392e0288e4a9d431d7c74fcd9d1b753a761cd8e9b8a8634ba74cc5730b7d3a5e16e8e629d2b1d7c6ec4e9382be04f2748c5710b7d382e0128e0a8af715ec1dd4e8f83060f42354c4a10791036635480d89d1b00cc2c183c69d1713dc2ac4e8986de0e92701c2e11c053a1e155813c9d0b25440c4893a9d070abc09e46cd8a4e0792354c6cd0d513a0627e844a9cff15cc3ad4e7d8a7a07da73dc5711cc539e62518d329cef01741eb4e7580ba1de272ac54303f9391e21180a6953b2a6c54e85069c8301347204e2d8b36086270dc5b107b5380e6dd8e031c1d382e2158d988f03013c3c04df19c1636ea6f4c589078d376e2e186650cde188c2b54d4d816e00526a3c3931a7314f469747938d460ec23c4c52106e207a23c1c52103c91e066dd85a704da382a003c6d3000d1dee2dc83da8ef316ac1ed47738a2215223b7c0471bd11dae1f58df08ed3074c6ed475d83a634e23adc59b1ca9167e2cf8e468e23011c3884759808639023aac2e30eb11d4e02387728e93011c706474780aa386a0efc0551c59073e0e781de83e707440f9473b8a4e35320f0c1cf03c107c60e881f083df07440f74723872e351a371c7230dc51b4639186d08e731d543a947198eaa1cea359c7190d651abe3a486ae8e631d2439847358ede1cd2367c76f0d9d13a63c484e88e1b1e4c38647378ed61dea355c7790d551b263c186c88d4f1e0435345cb8ed2172a2aec75d0ab91c1e3ad855c89d31d1c274441f8e72107a355c737083d097e383825e800f1aac00346a98d52001a353c6a7000d1abe35780068d671acc0034e738ad21792712c1d31c4939c62d883d49b7f013c6df4e0f80aa383a6e1c67f1b8539be2bc8dc89b7701546dd43b38cfa0eca6bdc0671af504f60eb813c8c4719fc31146938cfa1a4a34bc67d0d2d1a6633e869883c7074c0f141e583a607920f5c1d303d5175634085d483ef07540fb41fd83aa07f20fac1d503e934de1b58d369c7716d471d40cd8cfa03326b6c0691ad939b621f83c69cd70d441a582fa9cd3063400a4e6781b60052732c5731cc7166c6d5821a9cc30ff41ec4e5f894e0f5a72ec0130189396e02e8def8b620f626c5c407096e37ba37dc5990df6362c6ec4e198b123862396c2b702ed1bee37d872d04360f4416e84a703593966211844e9caf16bc2e6856a8db314bc36c4e5580fa36ae6d585be9ca7002c0764e518ae616646e645ed8a4e17b26efc5b51bbd393e6ca85071c9b04ec2454e4b8b36387a724c599079d391e6df82731c15391607b80769c87019417b877e9c83166c7064e3f820601da71ec5711bb137062e68dc0880b019c202449b8936141a71dc067097a0f6a6f2c0511bc938e62d58e3780ba0f623acc0470b4a1d6271ac59d0b8e38ce32287290eed1dce0dc82bd0e2118be2bd84930c5d1c46171871100f910462c184108e0b1c1431787190ee51c5629d855888231284208433d8f261c5419e4e318b0201ea717c5690bf538b61708e0e9c57071c01780969c5316ac20483d88eb301f430c86450eb21c12713c65505fd389629281e49c4715842fd4e2186860a1236ac7810da9387e170821a9c3300e470c4ded8266062a202c5ab080a37b270ec26701d9386e17485a31c1e380e70187309c33111c1e34445888a10e42834dbf8b3e0f3a3bec6470ad51d6638c877c8e531e0c3ac855c8d631ac439447758f02) (ReplayFast.packedGroup 6 0x299c4f289d58c1627524f2c1d903ae361453383f10c162bda3acca671376293c4f289eb0032040c3ac8a0d147e27ba506c7591376293c1ab834d03b207541ff8a3107b216e414380f3024927be3058b0c8eb3293c0ec81d713ca36144f789f51376299c4f5810300320014515842d148a164c2d98aab008e3e6c03b8a0d0d7e17fc3ac4a458ae617342fd8dc11626165c70380191c8a01dc506804705062aaa515c42d162d27d62168ae893df26ec5338a4f13ca27ac081801903b2075c6c2804900ee1b0c3b289ef1bb215c457d866b160127be4dd8a67149e27944f5810300323e424f5c1d903ae361453389eb145627bc4fa4a2b8c16299a4f7c01f13dd27965278a671376182c52289e513ea00744f7c42d13de28ac51f4a838b122852522ca670c16293c4dd8a83148a012477b8a60950710b454142559aea095254ac40b087a127c1e14a2b81ea357c5154a4f94ce185453b4a458b7a141427d84f30a022a7477b860b008e010c0228b0d155628345278eb305da096a51fc5991b5128e6084810313e128c66af83ff14ce1f14515c0fd0206277a50ac43d00f527ee2e68db293ef162435349f383ae075425c81a893c3165c2df49118b12102c353c43d078d02b60568e6e800b0014533442f820e10ac3e34005800a29fa216c3ff1bdd01ce02281b300e508ee04c80f9016500167c98a15000a26ec11d803314de13cc282803308a200bc018842f085a1a9c517810714891a9e21784f30a0a11441a28353082e37bc4888a2b07c628c433782d9152910b633a84171bde24442168a7307c629ea33ac0890f8e041c53b442d806600c4017866f03a6219c1a284f306a6140416c84a511e6054c48b423b936600cc018802f0c2227cc11d866913f508ee4f089e513d60d1427983530a0227dc16c84a5153500164f180050475101621783f1077108ee3088a7a815b1bdc3618040800b040c50a8f93002e0d1428281d309e60d4c11d81ff0af2372437786f70d8619bc202844f000a01246d7807307ca0fa45768b21007a0b6451782bf10c223cc05681410d4d001628284f3089e15e46e486f70d861bcc36586ef020601ac00b8a3907be0014039842d02523bcc54c442d802e074c3e387ab085a3e5c056803d0d4e05045174005800a010c059842d0ce928e62bc8dc90dee1b0c37986cb020636bc7228005016610b47cb8a0f160a0fec7794405847615e46e486f70d8628547c9801703b207546b98a391b5e39140248047141a10145554a398cde15e46e486f70d86040c00b8a9900920f940398a3f15f600f451c867903722b8251fc67909e60d140ff850506a60b4c55081b90576177c4798451007a19cc51f4aa18ce62b9a54cc673162d19d65078ef3160908ee7c981d703b208ec33a8d850076081c3378a9589e6141422881d30a0212942ef88f310ce245c3168153147119d603582510cea2a82206c3b90e4e01da11dca15046208ec0ec81d5080b0a0c079423b8476040c0358f93002e280c6f68099080a1b0436480b3085e2a642068a94880b010c00b8077080a3c0254ac06b084e0494239423b846208ec54a4ded8a0a13cc2278129187a10b43e34a9b89260afc47b4a4581121f1a50fc5311ef110160dc81b7143e291401e840515320f9454d4ab7808e1682553c045036637b250ac60715052816502827104da2ada502c50509f613cc2808a0504de2852504caa704da28227cdc1d903aa03cc6af826701ea36fa7ccc379073d3e5e7cb842d085227aa7cbc9f1085e2bb27cac1191abd3e4e0eb81d900293e4602485990ae6381c03b4f8f8d02173c2834f8d8a221c2a0d1c19d034600527c5c2cf1ee53e261c98541034a07e24ccc52d0a5e26627c3c393032607d27c2c541032a07da7c1c541032a07e27c0c393034207d27bfcd670a913df66b3854a821b153408686d18da21d5a7bdc0c303d53de60f98cf38dca1522670c47708992e366708b8d07ca33ca7bbc29d02593dd625885069e570d0c19f821f1e553dce2c7820c8a7f0e64146c64f0a7e1a5a144c28d06960a220b2c1651c493d661b88f589ee3087417f4f5f8cb23d7a7b7c21d1edb39ac1434f6b8b0a083234cc53b0d3a0e6434c4f698a4234ea370c6e10d153d9e06081e49aa30e2c6a84f4d86663d327b2c29b07510ebe1c583ae9ec70db419283ac9ec338ec3bd82fa9e8f3d1c3c54f5f83320bf27aec3870a6e1a327adc38b053e0ea27acc16303c53ca609f8f289e930e2c7a44f578a2e1a127aac1371ea7187c24547158d421c526bcc0cf1af13d4619383ac9e9f0cc47894f4d86de0eb27a5c0c11ac90ebe14d83ae9e930a7c6a74f478e7a125a7a2c2251ba51576357855c9e870dec345431b87120c6a7a0c3690c5a1a0a79fc74309593cf62f8868c9e770aa416a4f3989ee113a79bc423089e112c79ac58907913cce31f817b05fd3cc669e868485830da416086829e5f14841d24f2d890604f2795c0e105091cfe371873e9e53189416a416982d20b52793c33307613c9639c85469d4f16bc7534f2387120c741d44f2187120c741d64f15872e3c5278fc5b507a91c2e0a481ce85831c2c1604f1d82de0e9278dc29f07160a2a78cc5211d113c5e321868a9e2b038c69c432f865e3c4e15083b09e23038c14547438e861e62787c4250a0d347e1c483111a3d3c3618e83b09e17))) (q (ReplayFast.packedGroup 6 0x121432486330559349e1c385371a4e3d725c1c3e317053ede15482f89f6b07e402f8d2e9f671e143c88a9a997332e40fa4fb1805a025a074c00b01d13ebe24585069f5b14d41c38a9b0312349a161c2c306b93eae232810e9f530aa432882fa9f233e447d3c05903593e961c783ac9f4700bc16b4fa18ca228fa7cfc53317513e7632a8f9b834a0bf27cbc53718993e561ba8309073d35de2a1839b1aed3e46155813505a13e2e15582d29ef70d943414f5f8c6e082416b45f5840e0b5a2dbc3990bea0a1c2db8dd69b8337043cd4f578d16349e69381f09e171a2c78581f09e831c741d04f2b86f63caa6bccf5d1af2112a79cc4eb1e713cf62848d3a9e571e143c78f29945e3702734c1911cd13c766a48d409d67039c7594f1782d63dea6dec0d5070636f2784cd2f013a3812781c5431a693bfe0ad816b002935266a483a09dab34ac0f94e9b884638126bbcd7700c23a6a711c55f1c453b1610f808504ad3ace07280149d1b056400a4e8583f235140d64e578552395a156c2ad0c4518be31780289caf087417d4763855a18cc3b14e558cc2375a728c2ab002938e610f80e705112bc6293837115e21cec1d287230bda38b60ad80149c3707a41d28035196d38566a483a29c1b041c6264e0583f234bc02f80ec9bff004c0d64ded88ea32226f3c5df192d375e2a1839b0d35374e2fa856a9b930a4c62247598a4a1d626e0c6bd073d36f629a81f29b2f0dc45784d85831214d40f84d7f8bbe3d5a394c20904b5089e2b5864b044e0bea329c6270e51192e32586530ad535d61b883a48d4f011c35340ad804602b2395c57f0e55357e1f18e508bdb002c2f6416f8c7205ba5d4c3851e79280e2968d4293c315c44f0457d8afa280a590c3951ebd01ce00d80728e170d9c385404180320102396c11b0e592c5e01c8dfe962701347064b0d836a379a345c5370d152a6e1c08a9a94730dac51c4b0580563b12580c0551dfd27ce03389f295f70a74795457b8a263d02014c0290af52bde02c8f0295e3149478e46a9807a1aa2576c0671da9168e02985a295d30e3469c473b83a61cea391c1d50e45289e2c58a26894716342514ae7882a3a323bdc0690ef52b8601f8dd687670e3c1d98e570d2d2b5e1c68f829563143422d854a8eb30e940f4809d1ae105be154816f0eb11a2e1c3868a95570dac28d86dd1a5a073c7948d369543144c0a5836b039d2a7610e8dd2953714cc78b4a998a760e5434b4a2f8a6e34a43c881f105ca1a2a28cc519145d2a56297854882cb03040b24a9382fe153a541c3930552064c18a8a778ca20bf2533c52d0ee505e60bc81f0800f0264010800694a714d40c081f0949f15242d6868a948b0e447844a3f8a860e6c34b4a398a3607823bfc0610efd28c629381e8945f02c40f0477d8c9a1df2515c39b1ca9289e01b820c8ed700742ba876a9427011c71644539ad235f422944a3807a128a507c4151c71283602c8135037e06b2504c5cd140b16c42fb4a03857e08124ffc589152927de11f82d493eb0b8473146b58afe00ac35a41cb812e072c129459f80aa167a35ac57b057e1ad24f8c5a700aa17fc6de82188f4300ac2bf82028f3b1e743d0814b0f591e760a9814d0f3927be33c82508dab1bbc36a818a93d7002406549e781fa01da4f2c57307711d262d3874893c70fdc4fb49c987ee27224eac5cd0b6217ea4e6cd6f0d09272621e8d808d630c5c19681aa804b00f4012462f8d6218ba4e2c5b304fa361a4dfc2731d0a22ca378c5af0bf51b4e2be82bf0da51a9e13681b705c23c046d882148ceb1bc46c9450584fe03ba279c04700ed136e26d84cb07a9112e29b81f282fb002407941558a360dac34241079a560e7a046c14b129d00960eb81d31c09001e0038154800b05f4002808d1f2500160be81d703b226fc002817d020e10bc5378a6702fa041c22589e3084e00945308f050de61b2c11d8f9513fd112e0be8f93020e0224239442f8b1200cc20786a6820f05f44e289c9020e27c428284f30896299c0eb81d9047208bc00a8c3d15ae0d140e98353005e022451782d10cea0ae443080b10f7d041e28284f302fa27144e4844b14ce075c1a281d306a607644f18107047a08e41178015005e0224046808b05a21f1421783ed144e1eac3cf81490f7d10be2178af0938b27146af817d01123e4a4e2c357138a29dc0be8a67000a0d3414289d5139a28144ef89e513ce3b7c37b8d7f1392382c50449e7942609b455849e5952609b450149df8b9a38524e6ca7714ce2754083834d06ae0a144e6817c93ab0d341ab828514ee05f453389e713be040413689cd83ae07643ea8089002927260eb81d9006600524e2c1d903ae05f44dfc031002926d62c08d5a82fb05f453d8673151d26ce3de82950f8502ce6cb80b28eb30c5c16a425580763e2a0bec0050eb209540be8a8307be37bc4d983f107d627d24d9c9c907c627120bec00504aa17343ac83df14ce075c0ec89d50b1236140be89b3137e27340118edf07ce1bcc4e486cb1de626d411d84270bd505f60ec81d70eb227546c2825507be299c0ea83f307d628e44f88ba9187a2c1476f8ef31c361bbc37b8129141e12e436187b50132010c529817d1e0127564ea83f107e62bb24eac9cd07da271212ac75907be299c4f289d507d627bc2de825493ab275453349e58eb2) (q (ReplayFast.packedGroup 6 0x1a0433f85910ad6164c3088e91082637d41e38b31087a185459150818c2a2c7a76ecb0915e60f944e847a18ae615c457e44699da611a476e47218b4e2c4c39087a0a0ff366c0188252809f013c724507d88b6177c4e6507b8ae60f8c6ec4e8186de078a317c2bd0c5d370e2918e8109491b7e1a88dc28673052c36f8fbe84eb0ddc14a83a1067209d283cc5f10db141d623380d520e941de1bc8531187541d6298850f202541ce29889cca0e31ce43b9506f82961214836cd6714cd3fce1c78ff2a0d714f41c681f88dff2c4c11d86cb0dfd41a6060844ca0cf015c04b5065823611da71fc0191c7d418e00e80769b73169c6dc5061857e2f7a82fcd2d02a935266a48d1a8dc30dec29986e1042541767928f42a0b714c42a585ad0d153f960088fe4a07f0db481f83aca0b305fc1bf8cf28e8b146c2a387451a6d384e2428e1303e11c3e153870ea0af16ac1ea4f478af618b47a34fa986ce073a3bbc7770c893e3635e83a29a4b0c6469245ed862e3ea22aec1d30bd90abe18f82ae86530ca42ae416f86e205ba2bec0270af912261b38f8c85670acc2445055803a30f2362c0550d891bee02a86fa9d9300ac7644eb180be3ac26edc5c11bb5273628789cc9ec3019c7b046ad8a5e1ab42a443db89720f6a4a0c37b06ee0dd44a05053867e0bf2828cc45117127ae00789eaa09f14bc298852d11b5413624f82d49f4b03547d2504b86f2294a824c0651ba10f6e03383da818b003c00480c48dcb1b942a550478b7215aa822c5310db61b74694874d03e604042a550438a5e30ea820c55f07b53c96792879885270a4c475503f86920cfc169503d8a9a2ee41d1503b826e05ca81cc37b0db13a4e2418e92837b01c40de5037815240d61b181e0a0671434285898e84270d9410950318092357a817c037196d40b66c083c3176a163416b5029a0520f12815c5830791223e288850d0a16223a527c52f149d40a61b8816b0072078a813c3711ca23bfc16a44498a4e1122812c3651f31408e0bd8cf2a0430e0c679501f8162215205fc0bf00293a4e1558e92a03b0de41d04e8d8c760b4a5d0c09302592e7e01a8e8c967b16241e14657872a195c1584b3b967a2cec5cf8ba0976f06246794b9f81ee2d7a59dc0fb01fe2cea372c6e503e12cf65db8b9f020a2cf2679c53119e607c2754c67d05523aa280dc05113e940662b3848a9f6f017c0308fb6a02f0dc40e98e5106b9405602e812c9a7b0d9469e8f7a9463030451850138a961b940f94fbb820e07ca7d2c383143d3de6276813c9eef14c41bc8f789bff003c6ff4f5f811e3dda735cba91aa635fa310cd530d090c8e1b78fa481d3015c074809685e70c8410e8e6b14890bbe1958f5e856b0bcc15a428186de3eec1918a3f06de3eec1cd854303f20bbc74e80cd03a619f415a828084cb002c13240eb8016002407542b58272188415a50119fee3c9a807c52702c2403a157c18f055d05a631c81688d1f0e043474d79872235e2807c0c303c940361b286848f0f16d43c34e9b89ee3a6a805c32115393fa6005801302ed3d5e2fe85ba88f3133423c4e15872208741c38537153a3d5c17d45f99ab617342fc491b8bbe246a6a0c30b1c2a1c2a61ccc391fd23502804c4210de1401e009801101d91a6e328869aa00b108428342eb860e0baa801c69f1e413706291850708721292158c2b105f5188e1bd8dc08913122431150018cc219ac3114fff8c223242160c62d0a2605341604ffd8bde1a22347c5330d1d3fee1b48d7e8d773f9c35d857a8bf3157c2fc470f83061c3a7fcc32105f53fde066827f1d390eae1c4831907553f3e2d5856a9f8b0e4c7e24f6d8b8a0962376c391043a0a6c18c8fcf0dda1e643458f5d0c7e17bc7b64fcf86320a6c1c38537089607c4067817b1f9e29127fac3950ca23fce34f86969f9f0d4454e46df9f9e1b7a7f5c36b1fd50abe1578a9c9fe309fc151428186ba028614080a09a4b087414d838d1a491c3e1c086430e1e2a6a7f7c29b0761370e17882848c6318c46e1427784ee39aa6bccd290f223c2c1a88d789fdb18143424feb8dba34b46a082bd1a6d18d631a86310be53fa615f8d369fcf0d9c28a8153039d374e1ba839e9af30e1c6bc4d8586fe36124fbc6dd039d0b664fb82d88be717cc6e94fe5801205ca7f1c2d500760b4a063c00f0012031a7f0c537070e07c2517c387145d112e1c3844a9fbf148c22884fd09493d961b6838b1ec93f7613080bb1c8d3d160d08f449fb7161c2f24fd982d6082e10582d69b8337043464fd78b161792347c6430d1d3f5615486370c66089a6d6c6811b593f4e2b285e49fa306840cd801485cf0e0429b868b05ce07c201bc035006e0b5a132c00901d9028605082649e2f149c1b88f169f9f03c40dd4e2d9b2e0dc40e985271d6e1cec2f68e2d1ae93e761c98f9c9e1714dc1c38d290f223c2a38cc2d10b1e0b52375c067035917d6129825b00b608a2085c6eb021510c638c84308abb059c2fa421386f60e82108c213042215727e6c69f1f413f2e1c7869f1ec534f669e83a09f931a9462a4f9b85523e6a7e3c38d1a5d3f162a081a503f93f0e107825082f311f429a81789f7f14547df4fc18a2a0d8c7dfc14b039d3ef602b805b05093eee1c683ac9f7316cc2fc4f578c7e05ec7ab451986d61462324c0ef176112161b58d40855b) (ReplayFast.packedGroup 6 0xd541a782f90b2e0c3c00b8ab5148e2ae42b785e50b7e1d7c6ce85a3093917961f5849d893a2ab200bc30f0b2e011c03e85ff0ebe005c52c8a570e660fac24e8a50861f1a047eb4017808e01f438186c3036e1c4415b830f0eb601e42b68016861f06dc38882b7008e01f438186c3042a0f7c1f5830f093a2be476989fd093e28dc5868b32893b1a0433e8a04861f18fc27c84ff097e2bac769848d0942127c3144095848600c44e889c11372166c04a821713ae16c44e5874709560c3a10bc6810c063f5c4e9409580621a0433f867d0ad6162c4e986030bee275a001c73704860d541a782f9006219fc33e8003012a01044ed40958cfe19f404a8abd008316d40204095808e02542c985b51656297472581b70e0617fc361875f042a2bfc24e83df1da6128424f8644842b0fc476d4095808e1a0433f867d211615ac2b68095042a01044fa8a5c842b19fc33e8214812b19fc33e8095042b010459540958cfe19f41f88aff008312dc32d40038e6e090c1aa834f05f200c433f867d0082422c0018215012a3b7432d9085094e085c1f583f115d5085e018830f1395000e5a585e5000627444e08e65138d000e2f28003042d179633f867d14aa29745288a4d210a196c25383d103bf37ec83d400385c206dc00181df1c962c22001c67f0cfa1c0438186d70d86000c03c84a7003e196c57f42179566291c5568aa9036e15cc778404180622d2c39b82430b26085c55989c1148e2ab455e83eb0b5e2ae402086c30eca3a4432f8aba808306dc1f5804100f227a400f8aa90c123bbc55742178b2600c45a587370486085c2d78b2b13b6297458a83eb1c9606dc38185ff0d861d7c24ec0791d22006c59b82551479085e2c9803116961cdc1218355069e0be42dd821705c226e452a8a5107d612743ba430f87be00c44e889b907c637944e389b7061b128476942178b26086c2ff875f0e021be42af824300621a0410b8775061e099c2f2830d12b627444eb860313a50c362c98031061a274439989d2861b157c2c981b70ede24dc186430f8b26086c2ff875f0e061b0c38086f90dae090c1488031061e1dd24adc031036e0fac1868edd056e2b8249bc2b7002f005c1064775937229541f58e9114be197452d430f861e0f7c701430f8cfa24dc3ba89d7164e06dc1f58003061e1b844bb47758cfa17c43ba8976926f24dc3bac661165a0fac4ee4737806209642e0803104b216162c282458d0219fc2b5421593b62c541f28afe812b270455683e5155100c610a809507be09141208347069e19f43ba8031079e1cdc58c87cf8aae0ea4352473787c629c2322ca3d161a2cda314d0850c52291c5568a2315760b9425582bd12b518a6171862914b628645288571057a18643828e0e8c53392c38087370c5212ac5888b0d145918a61718de512b619143148a3a8eeb085412087750f9d27f62c886a88f9f29e430a8a688eeb017410a8241085a29a43058a8480633b4c2508030879f0f3c1f383ed15d50f3e58383e315dd00c6018834706aa16446fa82d50419085e3308b18842b092453e40958492025410b82151611085e04a8249211e17fc1178ab304822b246ce867d00aa2c047078db90b42099c16e8aa3094e37f45934215849208bc1208245012a2b2484785ff15b62acc10a8ebd14a90856340867d00a2387c17085a10b2608548438b26812b423c6ce85ff048a0904117834f06aa292404a82f9079e39042cd8775149627f43e78a5d05c6383c10b8a5104de101c7798a588f9f19f46c58a5100aa2c046dc85a104ce129c6fe8a588eeb166c340867d00a2387c6f982190b422b7c572826721190f3e1178a64812b08bc1208245211e292484187611ad202542c9859b0eea421204ac22f048209148478a490bfe19fc33e8095079e086c16e8aa30f9e2b062da84bd0cb51f3e6ce85ff0b42086c16e821904ce19fc33e87cf0cb616bc6dd8b0e8f9f1a0433e84a707a21f3a551c24514da423c2ff807d15190f3e04a822f211e367475e83cf1559285e25c8b6a8eeb0d541a7822f048a362c17d86810cfe422c2b58aa90b1e2aec0148a230972283204ac09500de1dd23e7d08d161d1dd61178774812b08bc04a877594ea01545324095845e091404a8a6514da0b8c546409586aa0d3c117824505f609048478a490bfe1a041ac867d012a0a143ba87cf1c8209bc1e98a168f9f1a0433e8a0704e20f4c55c4775842e24dc503840301262abc08087ce812b08bc84785ff012a085c5324095845e0904122908f14921a0433e8267012a2af41378b3507a716c43004095845e29941178241048a423c524826f04ce0d541a782fb00b21dd4551809501261a0433f867d01da37fc25383d30c8a15ac30086190b1e2cca551c22f048a0d541a782fb12e929262ff8aa31582392c524909115a20b8c7078ac51d7b101c75e50919b3a362c6dd8ac4a11f090411782490ebe423c5648aa30b363a4456785bf0ae637d4561508f849208bc3af908314f942362d78600a1171a0433f85910ad5421e1338600a10700c4340867f2106421c2c8856b0b6218443058615165e278c58f50878d0219fc843856b0b2616c474c90898c162be2843c58b0b1e421c2cd86111569421e3088e911661420e84190851d22421c588866b1631421e748907b15fa19ac58150858b32166c55650838062)))) (q (q (ReplayFast.packedGroup 6 0x1a0433e806f0c22182c2fb8b2e805300a453a4095803e3662018c6810cfe411a014c031137a00a4037c001046229f2014c00104561a0433f859907d600a42c88db300de1a043998095041a182c58f8d83165d08363408acb1b062b1a04ac6150c122b32037c3eb0b3201246e540298092357c0148afd0b1e00041158ac30cfe184457a860b13f62be2014c3eb0b3201241e8400194ca000401889bc800300a4000820d0dfa35a410b80950052085c3d08029041a17fc3af8ed700dd085e014806f07d608342ff875f000208fc33882171c7a2b3a10bc029041a1c0c36185ff0ebe01bc1f580471c7e184401480011bb215c41218ae0812b19fc165858f0c7a12343368b030ae60fc470b406f800201bc1958ae080df000410687030d861bf46b48029047e01bc04a83f307e22bba04ac095158618545774095808e19f400f89e500ee117c5638b070c16184458f8a09163901be0008671041a17fc3af86fd1ad200a42cd823f0d0201bc1ef83ff158a2bac308801f13ca2c2c213858b0bd501be3d0809515862bac0379088841b011c0148001047e08341ef83f107d60cac10b8ae11585085e2d08ae115d601bc57c420d8052000410682470cda2c0c00f8216848f00a41068247061e0b64543430f808e000411f8029041a29a43b286c31c7e1d7c6ce85a11c82166c10d82dd1426099c57c8a0b13da02741878df3149a017c1ad8aeb1b72387425380f5038201dc00d8a2886b71a0433e83d2861f2be4340867d211a2bfa16cc029041a091c3b08d690f42166c70b8653000208fc014820d14d2091c3b286c3003e13cc08487611ad2011c3d08e170922279471f8a1304d216842ed841d0862172a123c7a11dd5085e2b9867f0596163c31e848d07763584775420d800208fc53480470052168410682172101090e2c8868105962cc44fc84470bd5085e0148a1304ce373a106c0470b42422c01f80290002091c308820d0b5e2444597420d8c22011c2d0908b042e16c41064217a11616ec4e48b2e841b422c50982670cfa3d5a037c68106b20d3c33e85b11de60a1430040298002091c53e40018052000453e40298b821612001c6810cfe3f3a000c0030062083400089c1138e37344e584b900ce00c412183dc8003083400080491abe29c2000c20d14da000c0008aa915d6011c01485e70bfe1d7c03783f31af62bba037c59b0e660c3c57a402995d619fc33e8aff042e12f42da8e3b0ada196c1ef8e96800329b4001857307e2000420280291ad21d842df8eeb210a01bc55e4029800629b4000840507e215cc70b848d00521b0c3b285bf1dd6156c55d835b0c5e288a014c00314da000420283f1093a0b642b78abb0052288a2b7c3f10ae619fc33e80471cc6085416e81b9158228b224ec57307e2385c246800314da0004202813506b6011c731821505ba06c453a84b90dd50d6e09a803b0d02140c1ad84f909e22ab455e8e3b0f0e137c1048176880b0fc42b9834f06aa18fc2cb82fb0b7e1d843af8d690bfe179c5568abb00ce00a451184b9002f04d40e181ac80030fc42b9801f0d0219fc2c784050b2e16fc3b0875f0eca35a42ff86c31c2e0ee42f3848d084e18f410382cf0bd6288c55a81b9002e01e400089e9008603d465b8a06880b163c1f885730d02140c33f835b09f213c4202856b0f0e164c2df87610eca35a43618e1705b21234167863c880b197c58a42d9957a28f402381b90429085e340850306b613e42788aff0f0e2baa106c20d042e0fac02482d9080a2aec3358abe880b422c2c983d19b963a4216cc217041a422c01885bd04b2000c1e885af0cbe0d1c1aa840505b22b82202c3eb2116164c09a81c309423b4c2058405163e2c8c2cf85711422017c37d440587d63a7c3af8e910c122cca1e8c20d042e0fac845859314da0f442028b371d423a42202c66b16710f461f580490eb615bc2b8830f16622b8412a82b7146a06e43884217841a00c453689c1042e19ac4ee421780aa422c01889d90ae20f44769848d094226dc15e821713b601f430c870487a301541ef840b0eb6273c4ed86090b5e275a10bc5af042d08368458031041a272c121c5b1042f085c4eb420d94da422c187820d155a2c2c023856f0c062c3c2d78b150eb60f7c76984a1093e28b43a98b10841b422c2c886810a060d6c27c84f10f0e16c41068b350c063252106d08b0b6208345978ab90ade011c3ad83df1da627f424f8a370ea62cca106c3b50c06182424e8b1d07ee3b4c4fe849f146a1d4c59840418032041403b4003806219fc1a7867d06aa0be439b82430006270c5528adb1496166c1068ae5080a168c5698e9907a2010456a43d18b36011c3af87650bfe36743618e0f07a2060c10a45a3a11616bc56f803f04862b6c3048ad90c06244456e440587e20fac5698ad50b6a422a106c0310006270c552804714961cdc1218adb068e0d546f987030bfe1b0c3af820d07be0fc41f58ad315aa27f4570904d1da508364f08ae304aa289400d8ecc812b0fc42df4017803215bc20240038e6e090c0188003012a005c5598a55008e16942f381b70e061b0c2d18af3003e01e41ef8edd0e220adc2f28f73041a2ca42af8ee90ea91796004803b1466397c6f245a384862acc0db8ae1056e1c4200bc0170c060c3c540449d955e2aa455689c91569005e0018737012a) (q (ReplayFast.packedGroup 6 0x43e08786d10a95041e08381f0944b0aa418a82d4943b14f41a74a01872e34e2231c4630a99279e1cb80e303e918be2a1862e938314ec4e0480b86de1484607880b074927766978fb50eb1275e29683ce937b0cc44ee49a18026004481349638a222a5241dcfa7001a366a405d06b0eb62ba23e7c3651e620e823b5c52f0d6f142c350c6b70af51a5e29d86a1071e1a5a28ac37b149d125e28a8153092d165e29d85fc85c30b941708ca685c7304c1718c0c85730ae4405406180c2165a206c01f07de011c206475b813a00d4698472b9a5e1bd619f81e88dd70db47ad42278aca0c5c15485670abe089a33fc651153116f602189e68a07018c1eb44f99c8236c478044f1990e2eec07f8b66879f142c2a44007890a001c51c43558cfa0e6c6a2434f8a3e11b42ac43478b36011c2ba801d068e086c1a78079060e1bd4775434f8aea381a1a3c59b0aea36aa16ccefb14b10afe02e8e6084a703fc6d441c3826a070c25c86eb00ce37441c98aed041a085618b8d90841b12840e18eae80fb12846c7406f80fa0854529883b00de16f4548800104a608342ab9064841b29943358a6d150e083453c806307e626f408b8ebd1c56290c5868a1c80fb294c41d806f152219ac1e780010cc229945318a6d14022a3415f804d00fa1bf46be8200842b01bc41d8a53152208540008a6514c629b45008575009a1d6c16c421594a620ec03785bd0002085412b42d98cc22a3215ec50f0a5e275a10aca53107601bc2de800104a6015c52981171c560af2037c215107616f40378a5714d101be03782d8842b294c1a78215057b2a44335800106aa0d1c16882bd12c50d3e5488a5300020d1c1aa8235069e19ac169434f9522294c41d806f069e19ac6fb800114ea298c53882bf0e550d3e6fb834f06aa00f425083c90abe13c46c78011026a08a433082fc89e300040d88a7514c61dac4de4215907637dc2788235042913c6548883b1bee13c42ab820c89e30d1c529834f0752296a16cc6810cfa3ee2106ca7507ce29e2037c06f046a13e40378a91107637dc13d834f0cfa08744d08557099234bc10682d886b3144c7a3406f9522294c41d821f044228941ac834f05161f3c2de800104b60d541a3866b05a613c41d4806f038e38ac08881e902ea134452d406f869e294c1a383a90cfe1a042b5800106aa2a4433582d3107637dc28184f1057a296c26e84d100de1624019809714aa0f12037c5bd00dd296e548867d0d491f3e1a3834f0cfa1f3a512c67f0d0208842b5867d1aa9288601983c493430a6c3524453826a06fc017845292cb1af4182c3051ba50afe15f8a6c9117177c479483b94fa19cc54842bf85762a1a15ec001057e2a5c54f82bd14410afe6d182bb057e289241ac88b12ca1aec4d0480b836a20d44058189107501be037896294b3011c83141eb812e00bc0f543cf800215d42b88a9e80df0f3c0374a57950a182c53e4a558222113a529c677152125264d785f112a1085e10b894894a3047c7d84a4d86f20d8c28881e10dba41147a04977861625da525c29908ce30ea05fc0b9017d292605e8d4c948f2ff45ac81b3179528f60068dea87a311841e84a3b862a3aea51bc0e31f0d28d62338a33853240f2516c63f140524de287837b0a5e24da20ec511152a2ee420e4a2988ce1532511cea50e9928661b0830b073d28461cb8f10941719544ba4a0986ca3772503cf771bba09c43564a058a82156a349c53b0d2510761b1841c93fb2d7c62d81b917a127861c489e093f30c446c849f58a5e2ea24f6c38520f127a66248c9904e62eea2d2c52f0b4927861888ec093bb0a6c4db49db864e3d924ecc38714a50c6e1b7831a93af1adc34249d387ce0fcc5bb49d189a205da4e7c51308fa05347a349cb81c63f124e4c52f0d11271e1c086d89387179c244455b81c6156a310c6211eb9270634e855893730e1c35649b786de0ea24cec0e31d39266e1b28d7e92ef412c6958f9892eb0c847b8495b8a1e24de1b28bfa9193143c82c47a18a220d8c83b47878a1e0d9483b432386621a7c1914179831205e23bac3650eab14b483e4737871e1cda197c69f065d1d4e72a80cc8e8f0fac5bc473f8ce6199451f47378d3e3d32399c18119e51c9e5dc839e8e23359c7df47058a46129224bcfe70e7e125a314c36d0c511bee1cd8f828df3149c7b346e585520e5453b466d87ca2d82322c21d1ee2199412b462f87363812314c2a906220b52300c3651f2917b6154831107120be22f5c38d1ea1179e6b3854c83df033c0f745e5870a1ab22e5c74d0b6b34b42bd45af872a17b22d2c45d0a95168e2978f428b3f0e347734597850603b22c7c65d0199162e1cb8f828b0b13ac1d2456f8a620dfc372455b872e34ba25ec3f1170512761c1907489230a54622443186da0aa41888aaa883b0dec1cf43b987e615cc00f83b90e4e101602180ff07e601da1e9c5ff1b3a3a3c10d43d188b6266a1ddc57904050d6e1b58d4b02a90c3e1fe8e7685b326744cf89751f5a2322137c26f14250b2e08180471b7d091e16e84a71419090e024801b037201e210bc5f1133d085653a83eb137908366d289cf07d62c1a037cb0915e60f8458d402980d210b2000c001005100c602281b70429000600080310b1616e4115823100de2b2456586810cfa180c2fb8acc80df0004018858b0b72) (ReplayFast.packedGroup 6 0x8400d8ba516ce08bc6248e410e061cc407e8c7d009e321c2078e6c80eb01d45b3822f00ea2d9c2c88101191e312472086fd0e061b2439880fd18fa013c643840f1b0239b4213823b174903f60808c8f057e16c406340758b2200fc0808c8f17b22a2c54680fd00ea06e40d98c63181208b46248e410e061b0c20284f3190e0f7c1f58aad18fa12d45b54075821201d40ee8c7c80eb04241ef8f010d7e367407e85910c2201d40278c951932285464341099e021afc6ce84f9189236046fb8c7d0c22013c64a843d190d04161f48252820319cc650405f809a314c02f8ba5013a044c58b80b58c1e325202fc05f16ce0fcc08282d880bf01346298057022e104c019804d18a6092c6318df51b3638ac64e8c09161a2f62026c05f18fa02d45b3804d18e2283c64781db016a2d9c02f8c7d009a31c4507810082072a54063404d809a040c643404d809a2eec05a8b6700be31f43068c991de6102420a4103809a2eec05a8b6700be31f42008101952a323c063c60b1931013602f8c7d016a2d9c02e804d0202321c54a8c991ae6182c647404d816a2d9c015805f18fa01740268c870c2a38a4647404d816a2d9c0638ba5009a09b4067805f18fa0174148820f08062a54528811f19320a242d087d10dfa35f41dd8c9508821f4c1db87d7098e39da063c04d0afe02d45b3805f18fa3c1407c80990dde02cc2ff842b0b42321c54a8c98816b017c63e80c718e2040c647810907de321c20080b5177504260818c8f018e31c42bf805f18fa02d45dd8401190e042455d840d1932109c2148e311929040e02f8c7d0c22040c3058c9504ce275464c40c7808e017c63e8111191e031c2d08e4119322eec77981dd87ee076e30a8c868223017c63e83fb0b0616ac0238111177610047798c87193204242d087030d520f6c3618bd900e63022088c05f18fa0fec2d5801d07b63024353867918c502d61368103016a323a081ca13018f17fc10140b580d60a440ff820f13dd017e0ff80c700be19e41488fc280bf017c1ef80c70b4e015405a8c7100560f8464386ff049e318c08186fd1afa3b0c229410384322c4c70f82671776302402b8e531b3502d606385a700aa2a245738427020603d437f8c871bea104464e8bd9004e15f437786f30bfe1b2c10c8b13043609ac1348bbb02222e9405a81db03ba093c63182df0e2e1e3c30986848207031c2c1805f07be00cc1e4848d1b36093c6fa84111812318c64e8bd9004e04cc0da86d280bf031c2d3805500be2d9c1008c870dfe10640818c71085e3b1c64a8ba51cde1f1437785ff052e0862081c0c700be2d9c1e6872f1579017e06385a700aa00743348c8700be2e945408103059615e455b8267192a277c64c4669803a031c2d380551be2042464c8a590b521b0435f8d7d0bfe0eec10c8c9504ce361a02fc01d018e3b1c638805f0dde1c941dd8b050397325421385e880bf169c02a85ff0b4208645898c9904ce2eec2fe8115013a03bc70e805f1c11031e02a8c8f0aea072c0638b670c2a2a043348c86818f323c0e58201190e031c76f8e9f0ddd072e64785a7052207fc10783df07d60f9c1f18b67190e31c437f80c70066072c76f80570dde2eec2ff8b12818f323c14881ff041e2e9433483df07d60f8c5b38c710dfe00b421f80c7039519a65d285a700aa19a45b3801d040617fc3a48a131776099c08a809d01da017c60483d30d8a01e2101c01d0aea1bbc10146698aea3a542ff8ebf1c822eea100c201082b185464742018f022eec3348ba5005a3afc08886ef0e4a3b2463884151c32325412785790776318c013820117b20aec73c8c9c8cd337c464c8615191e16a43098c951942173433489f1193a1bbc6fc46ff8b4e047c08c8ba51776008c58986ff0e421bf42138c711afa2b9c3898c8e8e5f091c5ec86b508a719bc64e42478b4e015422986fd0e5e086c1238db8957b31f41278c091c06318a55dc109156f29646d88ab695732f642298760956b1d6c5ec4ab380120f5a557c09f086e2eca37ac1f703ea13ac37a4aad878e0f2421d84330932141a554c5071d9e15442704aa5801a00240d64aa3a0da122254fc36317f52a661b286e71a5234b438d874b201a0e84309854a950b0c5c54243558a860d524dec38b137925de1b089768bd70db42f544bd87da12f236fc3490dbd2a5e0238e3e8e1f0c1c38749a1801a26824fcc38913f11b9618b86e4809f0f9c027467f8d3a19fa54ac4031cb52a467da8e84950f3adc5784a8587223f52540c0231b5d29f66cb902882d30cb40b4428d871e1a7c14642ed85da0a3a393c7270a9109c622582711eb91e86297907c8167008c059820281f70d8c1bc85310f420e8407d8ed494f30d8c6a44a7786f6410a53ac48b1e1d29c624c84b294db119c83c4a698626395a52ec53d03f10cee36e84888583297419d82c0854f0a9c1604a658a62313251fc50f1ef51a36297868c85c7199c51f42e194ca0b841718c1085c30ba41708ca494cb32bc1708c1294c717bc4e34a5f89b211ca2e4c6dd1a5a3fac61c425f8b92097a52ec57b0f1e1af450c40f781ee2da217cc33f05f10bae15382ea94b73acc74e4a5788c21faa3e3c5df0f8d295623387a494a7116c4244a438a6241f24fdc9fb16a2305c0dc8bc493f727ec5a181b717bd27ee0da81b316e11b4614589fb0509))) (q (ReplayFast.packedGroup 6 0x378c2dc8c49008e01dc07a8472815b0074638802b16ce04048188c8e80d710145dd8ef3020901a600e8c710202323c2b98dd90b7e31f402fc101191e166c0634053808e042201fc101022a323a015c101191e00fc63e85990056312400e8c71045e08e461f8c6300a641ec75c8ab880a73024029804d8202323c00e8d5f18e100fe063802b805630fc00e8c710202323c1208c53007e2eec2b98e410bfe1d7c775403f805630fc1208c53007e321c08c84770aae328201fc101082900ae0808c8f00561d8401f402b8202323c00e8c7100563be201fc01d18e215cc7754029803a31c40808c8f0ae61cc47764027803a31c40808c8f03be040464780551c91008e0e2883a803b008c5b3801d191e009c11e8c48804f0074647802316ce09341248c53009a30fa00ec01d0046104c5b34023804e008c2088c8e8047017c643803f1892008c014405f8816007201fc01d081600fc013805f187e0b24570405f990e02b403486bf0bfe284c133803f00d6013402f8c530c1e328464a83a7088e049c15140ad80d21b0c3b2801d07be009c2518c9d0ae23baa034c01d07be01ac0348c3f14b2102c643805f09e101a601f801d07be08fc6298a97174a009c01f82c9144e325411f861118a500fe2cd801d07be009c6318347187e095464e8e910ebe36741ef8dbb07f231f2011c01d007e32642058023190d00fe00e840b0c12321a014c61518a5008e4e280b4803b009c01e8e79193a15c401f8023015a2d9c0598c3f003a3b0c6be876101da3cd464a8603193200a46ec8c7d00d237ba014c3eb07e631f40148c8681db128401340b3861a009a056c023004e00f425082351e6a03f46294023804e39e464e803f0ae231242508ed3187e008c80d834718122d9c0df80ac8047009c2508ed3187e312401f8e79193a008c5b383eb003a31f476181c30dde30242ff8e4a8047312401384a1007e071c0568c091c961bf46be8022815b00f409a8059015a0052011c027038e31242508ed3187e0134629803d1e6a32545da803f1cf232747378023174a025c21f81da8047090408e8c3f174a008c761403f804e00fc1868c3e807f318c013803d007e31241198c5309423cd407e40ad807a2ed42ae8d8c807f318c0268c5304962d9c023859b0166009c01e8a8b151a07242508bb51e6a325403a803f087e10cc21d8137026a2e945548c091cde02b463e83d30ddd02ce0138a8b151a02cc624804d18a6092c5b383eb07e631f464381c9094200fc5da8137086610ec55440b384722d9c1f580f880eb183c643403f807a128403e8bb502e60b1c21f843b03d1009e03a8c7d01da080460480b3004e318c01f8c530202323c5ec8203193a3b8458681ff16cd080e076807518fa009c6318101191e2f646fa849f16ce3b4c1f582430cea30fa076c07518fa03b40138c630202323c5ec83df08262d9c12186c30eca3a4464e866b1941080610080b38202323c2ba8571187e02cc64e420180ea31f40138c630202323c5ec8201187e364c37b86c3040632746fa8b6707d6090a101c02718c604046478bd9040230fc6c98d7d0ec201d463e80ed007e314c7708e9116ce0f9c0198d9b0246321a100c07518fa009c631803f18a604046478bd91dc209045b34075804e318c01f8c530202323c5ec83f900ea30fc1158ed31892127c64e8b0d03bb285c604407587f2009c631803f18a604046478bd900ea2d9c0198df5193a07746048b0d03ff08d462441dd9b360f6c09185b1190e04163048c9880eb03b40138c630202323c0828c4900ea0d1a082c3f91bed03b60138c63007e314c0808c8f17b216642cd859518fa312464c83f904562bb43bd823504fa30fc60484a716ce35b46c98045036604cc16e86d4804f00fc6298101191e045401f8c5302122f640ee8c3f03fe08045b38047004e002c0048039174a19c464e857d0dde1bdc2ff86c304322964722826701ea03b45dd402783ba30fc0808c8f03fe08045b38047004e2e940828c9d0b1a127c1e4840b190e3bec02041058202323c2ba810517b1009e0ee8c3f0202323c0ff820116ce15d45ec8027193a04163b8857c804f04046478bd9004e163424f83cb079210fc1fc8c8718fa017c0828bba840300fc1258c5283ff077461f803f18a601d41258b6680eb0f7c0808c8f041e00fc629804707d60fcc63e8c8700ea002c0048039085a2e940ff86ef0bfe08641338da713d107fe5ec857d1cde32744ff8c9480eb278c64a8101191e2f640138a8b151a1c4c37785ff0432099c03a85b10bf60f542b084b51559077601f823f18a5076e02e8c8707ce31f208ac59b021308cc62440c79bee312203ac603193100fe0808c8f03b604046478075187e03f401f89108167127c769407580ea2eec08080b3021232545b3804d1892323c0638c7d07d618540248c871dee182c5d28c99013a045403040c7809a312464780c70b720a0c6c340b3991e03f421781da80eb040464780b300ea2d9c20781da80eb02cc1ef8075187e040464780431dee04445d28c950b12111c03d80c682230404084c611191d02ce03a8c3f0202323c0848b670086184464a8e19174a3bdc059860b07d6002464c8def18f9042601980b302122e9207ccdf718f902ce2ba80f9013202cc30884271bd23252084ce1901fb184464a40758202323c5ec859100ea) (q (ReplayFast.packedGroup 6 0x31ac1f58b5a8b231e743d887a702921f722c6c45b0fd916262ef900c8b0f14c480945858c0632122bfc5cf014610922bec37b0e963ca43ab41c7862e071a2bcc37b143115c6335867705a9157632e866305a90b0e00082c28a4b2e3425e874719b104161cb8104854f0a9c4b740f9829a03e228cc55f0c79141627780a68333066451d430586c20c1227cc45d134d13ce3c8868b147e403481286190aee28bc71a44f1931e15ec4ae42a793060a9c4d544e7812e366c02b81f6898f11744c642a7860e0a9a144c63f1ffa0a2225fc2e50add12d6008800902ed128e0d98be0893f17f464243a7874e0a12246c6470be5121e30f8e4c88ff0c5c75d445f86c22592056c5191ace02b2034c18d02ae01a2229c36703c103ee07d8a4c888f158c7394441847e13d40ab8e82887b0de446a443b832619444ba442f93ea354c2bd442d86de3542215c5271aca403c74480bb02ae39a411f44298a62235220cc5fb1bad10562ef8918881f39740d4440d80e23eaa204c14b1c250df67728bb50f050bae1be82ea880b3acc7ee44038e9a1d5c7f58f8c88030da483e43fb93da23a21fbc3091c190f6e1bc836514950f4e1c7869f1ea10f361988c1885031a7c14042019e323c1c29081d30cfa14ec37486970e2a2abc1008f550a0d0f2e4f0904913f10f1e1cb8a0103f2063475940358a42303c1d28035013b0e4c06c809d1a710eee1bd82951a3a2ea21d3c13900ca06b21adc36b01fa29dc1a3c60720710c3602580d705eb1b74696836b0a3612140f08d7f0266008436342e7870e0744694879105ce0cf2178c2a906263852170c33f1e150b7e3518f2085b30d9414a861685970b746bb82e0859318e4314426f848634ba136cdd708fe150c1378a2a81170e342a0826d0b3d020e04582af01060052163c541034607f215fc63f1fe500c6018871a852f02ec061801484331be40608527201e055c10c428f8a1e292a03bc0771f0a05840ab824284e335943ad8e8880ef06547c18f8500ee0d2419f80df074a3de4524426f897e130c779426d8eb607e2135c3750e4d09a61cd86591f3509567848d6484a71c7c39c8a28849f121c0ce815b1d0d063e0c78197811e07320c7c18f032e2922123c2430de908660f4833f048607d43958191043239a2121c0df1ccd08fe1cb8eb303e900c610e803084770dbc801423984660e4c29281f51a5e066c27b8a4901da086a119c0df1f0107fe0ff8e9c845b143c2a4421b9ae2389210cc4f701d907fe06f81fe841f0dbc1c689dc840701748208d9e840315442908e891e0e074c33e86e9155e126a0ffc0db1ae21be20efc0391a65077619f8c0e83b70f541eb855f00120f1a0e5c69d0199072655983c4838f0aa47ce41c385520c5459041bf8a7a14842ac41158532145c2ef87ce8223177c0aa4109843a0c841c882f304ee0a3a082ceb303f9040e694879104e104061c88f6e81fb0dac4e640f98af60d643c684e70e720f3a07bc0630ef103b65248ea3014d036629e8fd103f1031e21e8b3c816b0e2414d8a9d1ee208741a8863f1ffa0a1a059c5e7154102b628685a4812b038c14440798d3a1a4a028c0511c2101de0f181e5067e13ac0fc40758c9e375a035c46b025d017e1b88a3080a7144454f404f8bbe0d6a026c38514d901261c2850f14d900c63c88d290a6e00c40f840478a1e35bc2bd40418966141a01fc50f0f9d00c6799868a80572ef407b8ba680530bd4178835c804f012c04c80d8803b0404647801d18e2009c1f88b6707da321c1f18c7d152a32640158c3f048200a2015c02b18c6009c1ef801d18e2040464783ed190e0f8c63e805f07e22d9c02e803118a637dc0918c491c562f646c986ef0bfe387c0ee40318202323c00e8c71004e0fc45b383ed190e0f8c0818c7c80570404647801d18e2009c1f88b6707da321c1f18c7d152a326412580298c16314a013c01d18e20404647802916ce007c0248c87004e1b046b489e5012a072a013c101003a00a401580490836321c6388b67003e323c2028bbb00c6009c0238c490b72013a013c101003a00a40248b67004e318c6388c8f0062302400f8c87080a2eec03c804103722ad45d24027820200740148049190e009c6298c7116ce007c6478053007e1d843b28d690d86279422f8076807f040400e802718a600fc6388e99191d01260148b6700d631f4024804c80d70ffc01540698b0a07e2013c02718920404647860b193216cc0888c950b9a01a414185fa80d30404647802b0c2a321c1ff8c7d0b320074638802916ce007c7718bba809f01141ee84b91811009e0808c8f0c2a321c015802707fe31f2014c02918a604046478615015a321a014c101191e00a464a80ad00e900a60158069048230fc0358c99046a31240148101191e0074638802b0166327435a8bd9080e31f402782471776045c13f85050bfa150c6c440b38b0e356a056c417005501ae0808c8f00561824034c417190d00ae03480ad18fa0074638802b16ce007c0808c8f0eca1b0c059806b190d02ce0598ba50202323c00e8c7100562d9c00f87611ad2279421380b518a6048423940b58eca1b0c3af85ff015a31f400e8c7100562d9c00f8101191e16f45dd8ef31bc632642dc826f189102ce0808c8f003a31c40158b67003e1d846b489e5084e1d9436180ad18fa382c7228c871776) (ReplayFast.packedGroup 6 0xb0a369c37506f22302364c37907ed1ad6287905912e119c61b185110a620de42a487270ce233ca2a0c70b12b90e2e1848956807f00fc48a431992ae122443e42a7833a219a107c375022900fe01f82cd007e0a9a095c7ab0e161efa05ac319016900fe09585410ab600fa095c20f02562032107c12b041e0a34529850d0a62152c3a68d2d0b12205a107c20f0a6204ac286838b108e13ce558874d1a5a16221c5c12b14a604ac279820f88b604ac15386b5007e1d34696838b053e083c37746b58a621434529854a89e7129c28683870a62152c3a587570d7a1d3469686d909e6210a095c12b0a8a1ad423ac45d08ea17a42ef8c828d6b04ac16686b48d8b18ac44e46b58a8a04ac23a85e90f8e320a17dc21d04ad07be10e8f7105f605ec0f786de8b3f0e446db412b8b3e14343a68d2d0b1204aa344c0dd01c20052095c12b121518f607c89928c7722142d2c74d1a5a04422cfc45b0a99085e092809308e104ae01f89bd007e0a7c0958855051a14c410b8d29189a218c18e8d7910dd085e3a58ab082570a340958217115504ae1b58a42805b04ac096802d0195115e2978f250d110cc622b845d0fd5067638588f2807f167c0ce8331007d167e0ce894b08f3143c2f243a98be21ab2198c28d134d067622d819d054f17a42a285df08f2320a10bc36b0f41083e19889b683db14bc46b419d899a07b401f820f0a8a2264146838d0a82167c0fc819d0da611c42fe86730972090c64285a5042d07b601f820f051a23ac0f6803f041e0a341d482a7098a18f453e850d0a62152c3a587911eba34a40f6854508e21ad410b8c69076e1b12153c50d0a62152c3a68d2d0e9634a408882a687531434298854b0e9600fc1c4831d1e160d041508f22854f21c47cb87fa841f00fc14685450a9a1d3438b820f0dfe0a9c0d188aa854f0c9c1b68d2d051a0a9c37b85410b3e07e436984710bfa0ea433984c5022e12e4642902d0b2a085a153cd2d071a1bda107c7170c7615343a68d2d007e0a3437f86c90e26150410782a68d930a342a286c9071a15042cf81f9033a1b4c2388673098a12e412185a510691c5e31d803f051a1bfc286898320b2208a37fc50d13d91b26364880e854f0a9c428463b807e3e2414686ff0c751c4e7fd88be8dff00fc150803f0712195418e850d204205ec17e83411e451bce1b586f28def044442e46f585423c3231dc6c71155174e2e98424841718ec0b8820a8de70da442b46ef82221fe236ac2a11a411b4e2388c888d9321744e188be8d8f14344f688988d8b22d47cb893c8ba7174c1ae46b58a1a1b1c4164671836a288a263c4c70fcd194e35a87f485830c2c16046458532242a2c6c6130ce10ff62338a56859b119c2c642c3859a0b0a06cc39301b1080e1fe820287a70db41e9462b872229a2113c391044d17261b585c8820f0de40834619864219122f0c1d3150d176e1b18a068b4f0ddc1ba893889f30ddc1bd8379117100fe01f84cd07a109b6287826c85b313e43fa41e386121b12027c1491c2500fe02784a7007e078c16c850f0d922264475850f0b4e40e42ce85310a961d2c6948c4d0e9a34b425384c50bb625348068f7b0b8e18ac30c86530eed176e28785a720721674298854b0e9634a4626874d1a5a129c8068f7b0bb6178430c8e328d9320cc404852f2072152c3a5874d0eae34b435e84f285b325140f1c50f13da078c01f804f0da60ddc36488d083c7143c16c803f83c600fc29883790daa143c2a5874b0e9a1d5c6948d2d0d7a07c40bd86ef152628644cd89390dca24ca377c5310a1e152c3a68d2d133620aa36ac03f03c6143c369c5310a961d5c365c6bd092100fe02788cd009e22cc0f1829506ee00fa364c295007f177c01f41e3809e143c0f18943105222c4298854b0e9634a462689350a6241f42008337126207c42dec17b0dc9078e287804f034a152c3a58d2903c6231c1c181f1131a05ec20086e512bd078e287804f034a152c3a58d29108625cc62688c6834b14c4463404f922a2394485804f103606942a687570d7a37243e441a586ee068c2a687570d7a286447a404f809e01d6472850d0d91013e03a8873105a02cc4a781a50b7a24ec184804e80eb078c03a46c993da2492363c9ed10a11b161b18dd2869713144c942d993da265a123c14b12c1078e2f782d88347150412781e3017a02dc12181a303ed078e2a0824f02d6091c0d18243069505ae1b8816b03c519663ea85f10fe91416287854a869734bc1a585050e5509b61b28726834b069432c826c8d830dac83e45198a3219ea2f2c5f10bc9128e2518c188d5f1dbc65540d181a6034435742bb8576418235fc4eb1c0119a622e89668c7b18f433446b591ae03544aa46a7836e2cfa2f1c55f0bc51a2e694874b0ee519d665a86711a0a182c68646718c0e1844683466d905a0354406463d8a9a1d2c694863d0a62313449780f9127918f631e88b48cd320bc412876b1065069e11281a71c4d198e2f888d68c7b22b407c88088b7316e4648461fa0e21e6230bc3cf1ace2a822f3c603192117361548317155516fe1b2907c8b7b0dd41bb893a821b0a44086428f86f20a3a07dc29901f516e61f18c7e8b4f14bc82e45a598ea32041f183eb18d200cc5af45a1806637a22cccd0b0c06343a2cac5950b320f8c336459998ee0fc45ae459598ce))))) (q (q (q (ReplayFast.packedGroup 6 0x54e400884502a620da08ac84f103204542f486a31bcd06f63cf80b10ff104ce34b853b0dd219f40e985211e0e080438a8aaf1ee9045642781151091001e0998006822b045433f8115108606f41b28d7f0f1e1af4248820f10223c54403420f8f1e1af424888110f0a34a440a8d850d3a14fc40f41bd909219fc3cf820f1029045608a882280cb019412b411590860454421884906ca0dec28b85df1afe1f3c3c2878f05220a543c886bd073e0c0c4088239037a281411d41bd86f6145c1b28d7f0f0a177c3e78291052a1e3c35e839f060608e440a81bd100d08e640882391af2201a08ac84906f604543cf423b84d62a6c11d884084d7214c78a883084773c54413423990423c5441641bd8a2e0d94795858881430dc433e839b0a8638247da8e9d1bfe2a9472890171dfe0284066855d1bad0676184826c805b1bdc28781a7033a19143ab86bd005a1804484419d805a067447e41a7834e0f4c27241a7807e08ec490852d033a00b413a81a712ae2574287836504d5069e49081a703060c1c0de83050e3e1ce437841bd9242143c11c87e50c8a1d3c07881bd09aa26220d3c9710fbe069c51a4275854e1394140803f12420674272802d03561ad4278869f12f20c1c1e6426b834e09aa11dc4e50476150c13a855b033a1394016803f05022464296898d034e169c13642758a1e13940ce802d04ea19143a687570dba1af428685410c020c6213ac03f005a067411d84e512f622444b4848902921b7438e860113221a7c74e8e0917b62a94758423b833a00fc0d584e5005a09d427886b504760bac36981a707551ad60c18181118113c64ab88c911750eae29683610a1e1c9a175c6b5118909d64bd88cf12d20da40bf83070a62041c4c8823b8d3e302a11cc99112ba273c4c7419d807e13940ce8921005a143c32287570d7a1bcc175802d121105ae70482331d3a066c524816b04850676175823b033a1394016803f0ca2375c2f789210472143c322874b0e9a1d5c3848d2d0d7a13c41d585430ab63a7406782750dfd08e611c86f10e9a34b44c683ab87561c2e287900c87570eac185888a875728d43e342eb89ca3f3411d427786221a7c32883ab0d2a09dc2e882ea8de3143c322423b8a1e00fc01684e5033a269411d88a10c8a1d2c694802d209626320cec02d10ce143c01f802d09ca1bc44d28645033a24243ab86bd0de71244328862b11c50676287803f005a2694322874d0dba0672378c50f0de50a9e287803f005a269432282a70e99139601686f1134d0e0629783810c86085c2728a4e8def00b437b46ff929a273c49946f7807e2692378c50f005a00fc4d286f7005a1914378874c8def1bdc016803f134a19143a5879113ea26f447146f7807e00b44d286450e9a1bdc378cd2d0de2242237bc03f005a2694322874b0f222a6c47e86f3805a00fc4d2802d0c8a1d34379836d0b9a219a379c02d054f1b7415346f186f624dc80686070d591b6e29786db0dba1b8c3c8874d0f1e3d747f6854a842f2a6c0c182168d731e5c35c8d428a83150444146c786da3c82139c273180d1b060c186431a8508e6119823901b61d6410d8d71068202f45248fd11e5900b601f802d0eea2482322c52d0a9118ee32289b28b4b08742d7445d87360e9c51542eb8de217ec2d989f88377060c175402d8b4a242c07a802d08ba151434f8dec82db060c0c087b6820b04fc0b6815d037605ec08245a592161f24016850d8d3e3d3a1d5c69f075513e627c8a1885130d8447c402d851200fc4d78775005911d629684f28803190c47f43fb8c562392144c52f0b7e00b203ac29106060402016c90b005a151403a84750f9904ae3a686dd147101d601680750255085e3218f3e80eb1f244de845d00e90706104864a825700b4088850d0a5e15243a58791153604ac0568868825714342a4874d0dba1f0409584310f55044601f8920805b2494016890a81970a7410e828905e500b6016836f0a5e143401f80cb0222116c55889ed0e961d3c3c880f103822a6c49d855b13ce3d6c275817b060634fc74441c188b614344f6836f12a20a7c2ad89e71eb613ac74481c100ca0254531897e82231434088845b13da2392088c29f01c61c2a065c52f0a1a032c22d8ab113da1d2c694879102221bbc54d89bd115d044622d850d13da14bc01f89bd127e313445b40cb86de00fc38c845b0a1a27b406586ef1131032e22d850d07f500b6360802d0b4a225a016c6c1022200b4286852d0c761522016c03f0a8a1004363829f01c6279c5528dff0196085c01646c78a1a14b42a4874b0f2227d454d893a880314b42d286c7053e347c20088788d8f143429685490e961e444fa88728b4b143429685a50a911b0601f89af007e14bc3604111807e0444496904f115614342a4874d1a5a1ccc19b8d7e822300fc28686ff0e2e00fc827845b0a1a151c3a587910e9a34b437786c702221bda363c50d0a8e1d3469686c7053e347c3798d7e8e330a7c7914717807e413c360c6c111291c2e1c98d2f03ea13ac3854713953621fa385c2330472066c524875d024a00bc0f246ff932a1bbc46346f78dde2a6c42c46ef870e1cca36fc52d135d1b661c1873287170c2451a42ad88c215320d3c30b0715067e32a839103a60dc418b822705520ab423f81a71b5a15ac0cf8a850e323f6400a82d304c2) (q (ReplayFast.packedGroup 6 0xc441088816864b143c36c43118a1e0b6c32287570d7a311444f40d79242133c06b8325072a239401f8f4b01ea0a3418843a98db6073a188c50f0a6215243a5874d0f220c441d4905907a10c461b6838905520c44230cf0b1556225a1e8c9f510a10ea6025887e872b035c4728021051a143c1c18fa5143e194c32c89b8864b035c4728021051a0c5628785e51155040e081893685eb0e0c43485db1249035e47280211216228c14a8210809714441c1853119e6287c2a4804b01ae0bd43a642db852a227a13bc4670f71024623387ee80d70244035426989be0f42014c6e51fea16bc13b84fb0051061e30686130c4102661bf85310a1e15246798a1f0e9a061c36e82f5013228e20c7c163031e3d62115c51106f214c43a5874d1a521b742a781f31a3640d40a88145004d001e0258007039d088e2e6874c8423143c504420989560072010c8e5004223d20f4cdc7096a32e20f3d07f04b1078669b88608347128c0dc81b7178d05ae132906682b32d5c5ba81b5168d02ce38883ce811741f440c404d84123a32010c04d07a60082043c50f0c8a060c3a5874114061f2a026c08712150086043808b004205ac4cb84cf02b202f4442851112e6265432185f108ae118426f898a8043021c04580b3034601343fa804d071a2b5c490852d1a9e0db4196851109ae119c2a589290e9a0dac07e86dd0b9a1d140e785d90bba241c313813f028a0784312802109260b5c26f82ef01560ca411583c904223102026c04d0f91068e0458087132e02cc3f3804d8a220132059c0b30346225c0d18ad712421eac23389f50b5a14b428241a3871a3d8c1928d3b09d6088c7e340b3910a243c2678999099e24840b18d7509d634d4059837103ce3adc81984c70a8d02ce3a58791153623ea045c0870166022c0b5884309ca017c442408b8166021c04581a300921f0a0d1c9970117206c1b6802d124a07a46cb808b1c5a24840d182690cb21f8418a87ee84d30e044be850b009907a649280490f5d078e045803e83470e341888fb71f01022e2938e89011607a20d0c617125105ae1c686d481b7242c21888fe816724941c28511075102868378928810f021c47a408d829625aa043c16b0166021c04680a1017a151406d81a110e5036e26b80bd03aa19f42a18e9d1c1206343a985291c5e15fc7d740a1811a036c0d180a1005a1fea0d1c4e51059036e0468363005a20ac3aa8830811b133c01f408782d602cc02f808d10e605640f18e9d1c1235dc06d8e69010e068a0f1c4cf034305644a085fd073a15143528c9b129214b453380530e9a34b4303870a811b02cc0b5808d00be21ca046c16b016609a42b881a1011a16220d0c5430c72078c37285af062e0e5418981a10b6602fc2fd82db0ba215047e841e383c6162653389508ae316242b8808d811a1d322c4c3630a220e742a286390bfa169c15483170ae21d3436e8d2d03c2346c054813f1e761a941a1870b0bae3f7c2ea83bf0932192c6ed867a84d305ac2e78269098a1624046c6dd1a36023441645cf9f12169e2b881e38eae1af40f145898e3a078e41681e3127515c64b189548a2f116c446438b8a5e225a0b5c0b3071605ac7048e9d01b639a40438f031aee068e196873f0ed905ae0d1803f014200b428b8802814305ac0504517873a0bac287837706c60e8438e8d2d0b1220620d1c05f0a2e068c1bb829512b614b443641a38a2e068c43445178a2e14fc2aec52d124115061218e468a7f0ddc14a80528a2f131448f881b06ee052c14a8a7889e314b4426431383363a4a134c31304d1037e0af8570817b34ec7ac80bd016e037a1c5c36507160eec49244198a221ab21c5c52f12490b2e2558c7e84a7190c54d87431405028e704818d1d3a1bec2a1867d03aa149c26b862f0146141c24585670ad2191c20c41958e2621ba059c0b3032a23d20e1c51106c6292a0cac38b0f7a094c541839d054618ec1c58467032a2484621837511bd065619681c3032a193c16588de87170e74151863b04a60d941bb850f071624842968a4b0f910e2e19681c3032a193c16588fe84a70e7431d82a30a8a3f22111c66b1d6e40bc7ac410f8c861b82059c81b0f92094c14c850f06ca119c53b839d03aa23ac46e854301660dc40878921033a237c2d7839504463aa2087c1c70716237a059c2a30a1e151442f8e9d189e02cc06788e709e22484296810f00e2135447044f1898611da129c2530921088e2e882230bf506762968375033913b610e83910642194432b82f31ee204047fc85f301ba038409c85c3002a022412c430d86f2311438d871d1a5207cc18681f0827b0d0409e449782363a721a4c1171d39019e03381a882fb002c0be4315862a1d0c34740df9cd213b427581f903ee0d2406f8243173e04f218ac5330d8105667c3819304660c540ac42f986820be2235c46b174108e62e78450812b038c14e821d04720bcc04a82631ab111c605f816682b3036c0478159039907960b081e4872b0e5434d43cd89be11c21d5c07f0029059e047829d024905660ac816700290e7e0c4883e86330dac3fc430786d20dac3fe42eb852a205a158c28d12410a9e428883f0c86213213ac391043a0c8432582b084d718b424b423b86e235d40ad8a4903d105e60bc881c84730a74522420f85321e7a0f7c32103dd08061ec8de32029) (ReplayFast.packedGroup 6 0x33cc50f833d030a034412f40db81ce143c29885490e9634a407d816f1242361406d874c82df0a34485415f8a8a1a9448788fb18ca119c25f905a825319540cc41118a5e0dec0e140e78116228a05ccfe1004e112a053ca6713ae21aa050d01f1141026e29881ec8117022c00089e7032206340718167017e3d7c2a283cc81170004045809b01163a740458001065a1cfc3a9827f0506096204dc1c51c11022e00089db0a8a137c352824a80532a646c2401783a215243a58d29070e1ab4527844b1fc2171c2ce864109521c1c274809b0d5500060008017005a0444296881706ca022a000c81b014e005c0508d971d6a00a4287905902b63c5c1b881d3056e0bac000850f0a6202e432283cf130902e63a58d291206412c47d400187220aa418b8dad150a00041698261002a08940e0821480530adc17580a1014e005c0cf805f0a1e14c446488fb07b61f0200bc81b014202e449080a7002e143c37787330c8a416419b874b0e9a1d0469686830c4a00a40b788fe8053060447f80290c5224a451683ca8173028405382b705d6067c287905911fd028640d80a1002e02e404080e70a1e04a40af886510da0de454c904a82bf143c15b82eb0ce2243c82c85a511f504a628786ef10da143c37786711219039e15b82eb002e028405c80e7114e227c455819d0b4a2272073c50f0a5e227c42a836506b624dc30982bc8173028405385310a1e039c05c886510de0d941bc83f71532153c2de886281cf029c29880a1056e0bac1c380b910ca0d941fb82f110c502e629886710c2e0d2a053c017114502861e9881b06da029c05c80a101ce24b44378a670a1e41643a685cd120d039e28786ef10da037c09f82c920b2240a050c5310a1e039c37780a110dd039e4368617124d02e60538531017221bc30b84c5125102e615b82eb0dda131405c40df8a1e0dac1d440b98a1e02e406ed05910c502e62988617120205fc532856f1a4e1b9c302905e814f0db400b850f0172029c45388550446191205cc017014e229c44e83811155029e00b80a70a5e215430b84c51149029e00b88aa810f0de41bf883c810b098406e84230172029a040c52d08510006154859f00020b4a02ac37b0831005e00b83d0806f27dc3a64017856e0bac01b829d002d013633b82e2802f0cac00b401b8a5e1b7a00bc2b705d6006c01b84c501c618e41cb854501ce068c02a8a2b074e37fc04080cd0ec617cc02682ef15f6005a040c5430cfa0e5c31c80e301ce131429181d50102005406f848302be0d0c6e084d5094a0bbc55680870251020657d8e39009a17cc348863080ab0e5c31c80e301ce068c26281a10d4a01541a882ab072a0a140fe821f09ee005405f80a680ab0e5c31c80e301ce068c262805502be0b5c16a8343050a0a2c118808480ab038c02a8afb02e101561cb81d51b5a0b5416982c304c2005404080548347038c15483131e8a05c60d1801481cf148c1e0817104160acc07384a509021b420d0c3270dd500de1e8801b0a8a00dc0d081c70d4a3a747f88752834300dc15b829b05d50216753867a806f02141958545003600dc29182b705d606841a08343038e1a9452d85b706aa120c0af842105de40042b541a1856e0bac00d8545006e071c35281a114b5071e26a824a83430aac06f40378c720f040b8803709aa11dc6e140e7878205c401b8fde80ab38e402a85f68037006c1e84087872e0a145228a2b045e283416b4085856e0bac1cb8d2080ab08842e082588037068400d82b705d60e5c3b180cd0be6170c2a18ff71c121784249401b83420adc175801b0552071c18b82271e8a0f7463f809505ba0adc175824b07be087431585c51896197c64880551cf6327a00fcdad1509006e19581a1056e0bac133801f00be38b412580e7043e02141ef85c518962da47b6801b1922166c5098c9f0bfe1d7c748401f8a8a007c0718a05053a11ac270401f884e092c1ef85c519221334490808708ce3224205841707fe31cc5b4801f18fd092e2a2847707fa3222043c0870f3d010e33782d680373f7431986371e2e017c12783710a8a197c27080430442006a021c371072e0754755856b0d0236b480b82c51d89006e2a284e1084e0e5c2b28fdb0036092c20b84130771006e2c983df072e0754133825700021874167835d04f216ec1fc83ff0036010a0d1c0bf058d05660d1815885670d441a18fe283430cac263873f098e0adc1758e9d034209fc3a941a1856e0bac1928e9d01ca150c39185e11c120e5c24984fb0342296c6988e5105ae0b541178343050e1a4415985f289f70adc1758e9d04b20a0c3a943258c6e18cc32e8324898f0adc175854513b61a92251c1b50d4d124e19582ef0e5200bc6c6445d902a2a6c41141a1840e3e8a043c52d0f56021c0d0864320de1f8a043c0870f810ee635f81fc849709041258f9080872e645cd860f1725006e00d8cd5177e335c1dc8ccc8037006c5d7804308ba2fda00dc01b03722954357445d97d22f7473f8bf487a300b440d43a786a20aa422e439586a20e9a192c5f31bad0b1e1308e46849f0e5c1278f171d663f7416343118ac6157c32d42eb91ca0bac18883d30a1e179441143158cda1e92188c0d711ca0c94188402986da19f4014431185d6008447283d30629007e2b9907b003e3b42175c0d711ca0084188832505d6))) (q (ReplayFast.packedGroup 6 0xd7c37c8157201e03040b28527003601dc29883790a1e020c067868903e6161c69484550e360e84148806b025e01fc79b80f28107391c06b801508aa01fc61d8291024901de00d80a302ca143c37c8157201e03040738077000e234c45e862d010634f2073c68902cd035e72383ab024d034633188b281770e1c1c1894681630e1c48740a389ae028a03ac5ef0c7e01d2053c01b1145028e43481290d76247a041c377116501de16d889880d301a431a8dd680d318d42c740579fbe2b842e4404788ce1f6a00dc4d700d2020c00d86fb00ae011c78189210a5a143c140897d13260da41ba8a4b0f9501a6023800712d5015e023801b0df6249c29680570106006c0238e09031a3a7412181610736150c7da8a491d02143c279899280af020c00d80571346011e00d86fb1242020c00d80690042015c2968269008d01a6041801b0df62674490852d0a16015c1668069008e006c04182810df62484296800712be06bc0b44069859a14b402380d680af086403480a28037247c00d80570ed6008202bc057003601dc28580a70ed6020c2c589210a5e001c33485470e961e4454d842d000e06bc47785a30c7e14bc003837b0d1a1c9c5fd85ef06060a4408088ec814f029c3f684df0661029e05380d680af133c0418077124211f40348021016201a480785270d9a0e9405d833f1cd207d465c8057066a0732053c52f008d01a68078069031a10147344069872e08fc0fc815700d213d409e401b81a2057c00d8077014e2482068c077000e0a2406889211f06162c1b980210f9a0a4c07383a081a3006c03b80a78a5a0b640238102803701dc04184cf0a4e248423e801b014e00844cb8e89016304fc1ac40a78856265a00dc01b201e142c05880a712aa0ddc3e6800705120a4c5fd40b1820615ec3c7845f1305029e69a8193088101de48f8083014e01dc00d82190042245422d8046814f156c4f380e309d613dc0c8818d149203b40f280148107020c48f408b8d3e4042041c4cf01060e6c2a1808b014e24844eb874b0e9a1d0436e8fe70162058a053c0830736150c05381f9124205ec06889d6814f2214045c08b0a16020c490852d13ae1d3436e80a71fce0d8c0b4c021000e10ec47683751495029e49089d70e9a34b4053892113ae1d5c35e8169060a020c21d887e82d3001c43040b183f205ec058408b81161fc44eb874d1a5a1b7400381691fce1efa0b4c57b0f59020e041891e82c7001c477415f95ae265a041c0830d7604a600388f48107020c010850b07161a82041c58b112a142c2c5801b0a921d34696874b0f2204a47c380e503260abc041831f047e073401d86188253001c2bd887b153621d2045c08b065e022c09486fb1352057c094808b132614b44ce853f129d057e449812981162674094408b923e022c094c021011f1aec434408b8a16162c04780e30036022c0b18129053e057c0968fe708aa3df20b1c08b0b16006c51b80e3011e242c0b1812b1fce1b7438e830512fd058e0b1837b06ea241a0b1c3630a16275c5fd874d05221b7481b81248117279c0c681910b1628dc07184710115057e56b812b800e25b2094c47d04d6001c01089e7146e05ec081825312b1040e00388f881cf16d438e408b8716223c28b85470e961e4404540d7800e1f6a068c74b0e8202c615f8a02814f15ec010408b832a21b2003c50f01160adc0038021014e0f4c44f836511ca0ddc06b852d05b62fea053c08b056e001c01088ab000e1794472408b8002029c79e808b056e001c472838301ae33cc0bd81890dca23fa045c08b056e00040538163000e23941c1832d01ae14b47d28cf30a9205ec3a581970f9a040c3e1408b8002029c0b1800711ca0e0c19687370162022c0b183710636090475640a78a1e001c472838301a2029c81186e4814f034405382b7000e2394000832d01ae14b42a482f50e9a1d2c1548865121e036e17085cc814f0aa415b8001065a001c06b836d02d2029c1c4836d05521d2c230874c81a3022c15b800711ca035c06883830a5a33cc2a481890eae1b2c47d40d19f960002045c2b7000e035c4728383176e179448340298a0a007e26a83fc800f000426b808b00520004003801f02c61be426780d10a1e228423a88a6803f034404580290002001c00f80010f6a227423383750532310c26788a681a3022c01489db113d02c681181cc8053000400380b101a2007c06d800102c61be429880e70002058c37c8531005216fc47e4029800234ec28483790a6200a2073c5bf1231036e00380010162007c06889210a1e0de4679818901b5007e0b1837103a60aa41c8801f1449036e3e082990421034626780008163276c48540998bbe2472003c00701cd005e0c38936800f21a400b850f04ce0adc00081b101320de41b585310a923ddc679874d0dba08ac003409986d614c400b850f000215243a686dd1a5a073c341813f0c4a02647a4890a81331f0c04c86290f81005e43480e70a62143c2a4874d0e96000419680fb01b603444908017055210c41c88f0b121d005e29885490e9634a46c2874d1a5a04ac48380b108ce03f469b8577002d034606d80e701f6143c000832d04ce129c094815f06da14c42a4874d1a5a1b7469b815506d628e45558577015e02ac15280d1120e24041c38a4f0d5a189c71a40d18a6215243a581d106fe) (q (ReplayFast.packedGroup 6 0x145403586ad00ea2fea00bc885000304a4010801f02c2020c0008085000201a40b080170af21c7c39c852f0051005e0b080690616007c51a87cc8003005c0348161004201dc082852f0af21c7c39c83cf00022814469400180d20414297816106160d8431185ef00ee0e74000801f010606c401085450d4a023c1cb80e303ea28c437c8c65026a0d0c25a82ed0359023e0b081050a5e01a42bc871f0e720f3c00b88a480ef058403b852f00d215e438f8739079e02442a6407780d2058418580f9003e28d43fb401780d2005c03b816100d225dc086407780d2058418583611f321c6c3c8853100ee3d0c31f86230bde0de438f8739079e3eec06786c9004204244be407782c214c4034830b06c23e6438f8739079e041c0bd86c912ee007c0108987141626c2034c90b137a0082024c39102dd008605d852f02ae0124010808f02ca057402480af124200840ab80bb0e1e054446f806908ce055c0ae81950092007c0418021056e06c4078836f1b8a149c6b1829701523e0403b8f2280d305740ca806882bb055c0248021017614bc0ae830b06f609b20b2c15110e505760a8894482af05440ab40bb8176054628785e502a102be56b80ae82a3007c492410d898a0572082c13d01f2007c4d540f1871a149c1b78d651d121cec0f4404980922392047c5111efe1222024c1050036023c45e8049021a03c41c28105003e034434687950676216a024c1050036023c45e8049032a0434078852f020a007c1b488c706160344311410d820a0542078c0f1020b239423c850f0036023c082836b027a04340a48036820b007c0828896821b007c4b741058092065400d808f003e043408280c3027a25bc00f84f90e3e1ce40ae84c3055a267a0aec01f135d0416024801b011e007c082813d12de14c400f84f90e3e1ce41e789aa827b006c00f8850821b007c082896f0036007c4bb8850820b0654061c01f132d028e00f87bb101e22fc24480f915461b7446c88db0e9a130c23188ca8093030c051810500922262082c0a301e3007c46b40c38f6a028e05188e48177007c4aa40a3893a01a2040c01f112d01a63ea84790fea007e003801f11e900fe00d8838803f007c01f81610a22350424486e30f1e055430989c2807f058400f8aa3007e04f431e401f803e21a2026c50f08ce0a64201854a803f007c0a2816101f201340ff891e809b028c0b0830b009a13140408069087a09b2034c01f009a131404080a302c225dc0ce8165113a02ec44c404d82c203e4469816101460c2c298837904d9007e051801f02c200b61858a34803f030c01380a3021a006c3d2830b018600b4287854306c20adc01f85450c8a1d343a787571a5a03c435e86830d0a0e8c2eb863b020a01a426a801f15c211dc61e804d0575043608680a302ba1ed40a88277061628ca0aec01b014605741078a550f0d05764bb8026821b028c086815101f22292086c50f06c214c41bc8a4b0187006c3cf80f90f9501a60348189018604340ae8a5a821b1c1426a84fd08ee1122051c03f1215022e09b817680ef033c086403f8d3e3d3c0948187007e028c03b828d12422a8c43440779d3a149c1388e08807f065c1468187011613c452a82810a1e152c3a68d2d0dba1a7c0668543188e17cc4908545007e0c6403b8685103a175c3fc83bf147202a40c44187832e061c1b7869f075d061e0b081b1032e1a7c1468187124206ac5518c0b0302215201fc03f124214b415b8819060e41f20cbc50d056205840cb80210a1e0e3c051854304aa2a8c322874b0e1a217c1c7854304aa1a7c7d08ff30c7e06ec431419782c20a3449081971146127447241978f72143c36c87bc832b3d2c0a241939f1224820c8c0c51f61063636e8452831313546704187871e0c7434a86511e1a3c8413e8d22830b01640d4417187aa3c7c2b3851882df0a740f741698682414a0a9c153048e05360a4814d110d018e031812482cb0c2c1bb826c82c7006c4254085810a28c40608afb043502fe14f855b09ee13ac4f3808504663c8c0cd8fd1068602fc1e08a111aba11420b0c01b1035057e306893682af006c4164151803620320a2c01b07a104f62628994820717c44cb40ed8be22512073c2950619035e696899a802f0d942878531126e005c1a389cc81a714cc10b40bb853a13b2057c36f03c502ae2b18274814f0de405d40a38362069a000c1b10001023e15b82ea810706c4272402d836200b203fc51106b5012e2058aac804f1314490401b89ae247c00d80a70a62142c00387c908ce01fa00dc0a7004e012c298812900360ccc1b78f5b1e96020c1b48e6b11c9020e21788e28097009c00d87371249009e053808f0a62001c430868b06d641f40e8850b0036009c3df84670a9641cc3a685d90dba34b451c81cf03c202bc0558145091e13a402588f90d3e137c125404b8896107c06986b2804f001c00d80f5004e23e434f8f27053e012c47240278a62187c345836b0a16037c5d486db08963f840a28151004e28e201bc531006e152200dc90b014e14c42df8007003623cc053853109ae1adc48b407f8a9601fc3a6406b8a5e01aa00dc90b06ca006c0538531051d006e00d87c8802f143c00b407f9a5a23d42bd891e80ef172c4eb406b86f61c9a00dc0a302ca01ac287801b034a001c4c986a112bd01ae0518a310686) (ReplayFast.packedGroup 6 0x3c5447240078d0e0e74003886906e2005c01380bd00be365c0008031006e3c5401a8028806f17a4352807f192d00a646f88e9030600a2018c36506f60a541dd84e30a6610543e7402991be23a447386430175009e1b88365124214cc1dd801b0a7a148401a80c31402178470d4017800e21a41b28017114e14cc1dd8899004e1ed414c86e10c7e190c362402786ca14cc1dd8899004e3da4403852106e228c46cb823b11422294070899b08fa1e1406987910196227200bc00710d20dc41b285370776005c0189025060600a40c78a3100020bc447488e300922762014c03700ee3eb4014403786e23da451881ab0bd20004184890311fa0604042403186ca14dc1dd837106f61c6c38e8d290f2234b40f88f43133605ec31f803108fe01347b48a3112321ad400040319462238a00bc3650a6e0eec34389211f5a007c00b82130e3634a43c889d908ba204418b8030802f0e7414c863b05e21f02003c36506f60e740038037002e228c05f83a105e218ea00bc03701ea01ac45183650a660eec1bd80bf07420bc400b84dd008e204205fc31705521c6c06d871c80d7229c29b80e705e223a201bc921019e00dc014889d09ba2054023c1812096349c373860720bd00de1b28a9b1f5a1e6c01386bd1f2a137440340078a360d9403580bf124214cc1dd80c3019e0a643e08007153600dc3cd86250d7a3e543cf8329008d033e20086e081870e7431d810f11bd02fe05f892106ca14cc1dd88df002e2a6c3cd86bd1f2a137440840bf86ca3c54071807700522a6c3ca879b0dba1af451c8f950152059c03a40ad9e2a006a035c06b12423e7c2998f430c7e0fea035c31705520d941bd86870f2a1e6c36e8d2d0b9a1af42428d3702aa0d0c24883a1027e189430982910c0e0a6416b80ad0f7a081c805806b148902b605680e3148902b600b80ad08da127a018c3790062084a05dc5330d723d0a05cc6a30bd502d62ef891481670a6c47240af8abe3f4a056c5df11c5028e5238b4903722f0a04dc5df1141025650d89bb03662902048cc5f16c606e45ea408f9016006a042c5df1809020e2c686750c1a185468940818a6a060420440018002045203fc001123501de00089ac80eb0004427406b81ca3f4202bc69d00ae01a61cc8ef480af123434c40558a4235d2026c001120a190c495404981ae1b9a023c53d078d00fe1ea85ab02e100de7d98682805b177c48b402980022602013c001115100862ef8908803f137400dc0011245005e0008952800f1fcc000c0070042006c0168a05002e04ac00080270a5e0dac00b801b005a008401481610166051400f838111ee02fc4764029804e14bc000803f005100b600b88bd006e009c000852f06d6144400d80f50042099c06f86db028e050451c802d0e96152201fc07f02be015201bc017007d006e0138001009202b4297801b006e143c02380170042119c2a580fd102623cc3a687510bae1b7469686cf0e6a121451c8d37027e02a43128fdf076a0ef4478807107ea1844301829b081a115c4e380cf0c7e0bcc4764049802e1f6a023c001004e14bc00b801b11ee185c40940378002009c00b8047006e04444af40378002009c297801700fe1f62014c01712bd0006000801710f1009e00f896f002f00dc00b852f0091005e01b8029002e009c000802102c201d41c0804d140a2152026c001112900de0138021003e01ac288816109121b743a685490a56156c04d4029802e009c014850f01ea00dc02680f5006e0e1c298801b000200843ff850f0a921ab450f83690e9615f42f780cf05ce200412e8f1a806f14c401082670a220d9c01b8549029e050c3a5874d005a0632026c00101b900a600b801b000200a42888367006e052409e4029803e20144648880802f00a42978017009314442a4874d0dba12240b0402d9a5202e200bc021004e007c00b80950099005e0108027002e0a7c014852f063a35e43a5822c802f009c010800100ae005c4e58894802f009c01680290002005c2bc871b10b61e442d1863f004214bc694804880af009c010801f012a0134016800112ee2212016c01b005900a60138021003e01ac2888367027a12240a486dd006e1d342a4855d1396235a013c0690052135c02b852f00ee14442a4874b0e9a1e4436e8489004e007c22e407780d2009c01480570a1e14bc2a4874b0f2200043894075800221fa02bc06909ae01dc035402980d20004014801b00ea14441b3831d010214bc2a4874d0dba34b424484531f5202a409f82bd1a6e06f42eb862500ae2062040c069003601d403bc077004d01d6034808100ea009a040c0290536008203ac029003601a4035850f0a5e152401686ef009a1d2c3a08791063a14bc0108391043a349405a863f02f60ad44e484ad0bde11ec143826309aa014e6ed81e6809b000442a402d80021fe2014c021005a14bc04180290a2201341bd841d0a2a014c03a86ac809b144429785490e9a1b742448842805300b400b850f005100b6034802d01060204026892101863e2407d80a2809b007c2968aa3009a211a040c01f0f521fa40408aa30325020e26b8068805b000400f87b31112135c01688048103007c3d486710f7501de00f8aa3104501ae000808080d3143c082852f0a921d3436e806909123f9c0b14069800204143b5886a80530dec1b0852f0042)))) (q (q (ReplayFast.packedGroup 6 0x8429089c1000e24b2026c0f3004225b408d82c100cd005e00b80f30042229c0a380f3004201d408d8291009a052c493407581e6008444a406781e600844d4406196b604345b0405f968a04145a0404f80be013c087810d16e5017e6648b71022a334a027cb6d01f2332a01ac10319fd00b6615810f183d00862538035005a013c010805f003613642688035009e17a408d809b0302129c00b80610362301451e86b11b1a0242030c11b0362005c00d805514fa056c60280670149017e00d84d909a2013c2f481231442017c6418c6d021a0934645405f809e00b401a84a7004300840038098809f0554027404789b2011a027c03500be026c08d829101ae00b408d809b054222144c980b10101011e2268d6b015e111c21083d500c215aa021c679008500b600d853b0d3a0d3c2538017023606c400d867f0356026c0c085e9005a0084602402d806a17a402384a7002e046c0d8801b0cfe06ac0aa809b030200b46024047803614843c48121138100b6825802d0dcd00d608d809b030214d4253829101ae0a7402380750542029c02780351a4d013e08d82a1019e013c4444075823606c400b82a1003619fc0aa81ab02ea02ec5e14047853a0a4408d809b00360a8406b8181094e14840608047004211b403a86f920d219cc4e0820d006a17f4619860f185d030600d85210542005c2f480af08da030437c89c10bf200d40718093049a38dc57b8c331852041461740e38236005c00d81270362038c0be89d0808f006c08d809b0302129c0d8801702aa045c29d869d0cfe13641a78047035604741be8c2716aa040c6104117853a0a4408d809b01ae045a08ec01b002e0474091824d0f062bdc6168c31021a0414610830f184d045e15080350bfa324a06bd04b06ca34a438d901c819f0a84477409b8136046c00b889b139e0554469409b802e0a8444f80cf0136005c42d409b802e006c02f8d9700aa026c469813f08fa144c806878b0e7a125445084d901ad033e08b811b06d6005c00d829109a2234c7df80cf0dba1c7414e8213113a19fc828415589a2006a08dc01b09ba206a03ac46d0df2030403a4117802e0a844634113822603ec0838b8082272e2c0878cde814b2d8c636810318f101de5b48c73020631fa014c0a50a0d005e00d80ad023600a408d801b02de051c4928167015a17f400b829109b2132406f8077037e044c3398a17122a044c00d8a310df2017c08b81fa80ef0d941bb8c9b07420eec339871d0a663234696889500ee0552016c8690dba3f04016416f82ce02b42fe811b1909059e0b380168227006c73e8a5d0226077208dc017092e046c0b3c5f11249046e00d853d023634bc1c9846d08de007c73e80ad092e17f4091816716ca05bc50b8c7a82df04240818c8d18de1304036416796d62a945b28c7b0212040c6468c6f09a240aa0a3c2a1121500a61a48e0903961364079867f00521cfc26e8e23154a051a08bc117041a0122010c2a10041053e0a78b5e811b0234434416598e6322407d8c7e82c73b94510812e82c317b471d89f8829305240b08c6b01f631da0b0c10d020a319a0afcc5918ae03f462e415d99a6332407e8cce82af365433d414998ea31a407e8c80810f2e4c0818cf880eb147c2ac80311e7235ac01e813480c31604024405390a2014c03a8061029218fc33f80f302ae1344043415780c20524133869d0cce02cc1d84087900e021c40f81791029018629d869d00020d3c07989210cfe01841cf880c80c30c54079867f03561922029c85100ea0e6c2a18fb503f23a74079867d0002147c33f84d90d3a27040e581ad152237fc50e8ef50e5a018409d81390842199c0294153867e38820a8c20f102d051e02484d10791027e04f8146829f320408a8c68829b096412d877b1da6036a0a4c69d00d1051e21b8424828b133c0e4414380120f220a0ce770a0604b2064cc8918e6043407d80c9192104f66308b65036e301a09ac4d109b23cd2062ca3d018a103a095c0d711a504a60388b488193415c63f40a18192028208ac3f1122504462328912821f0fbc489410d87da244a084c3eb1225041e1f48912820b0f9c489410387ca244a07ec3e3122503ee1f0891281f30fcc489402981e600a2055c569015503d625d8486802f005c00d402f8a421e0c017875c81e7132400d40f189a215542a88ed881db174c28340bd811e132401381aa80e301c448940a18bd2028404d8ba28107020c33a80bd0cea18243078cc081cf06d4605405980b23e9c6a381a881cb03440c0894881c7004c00880f281bf116448940dd922616e463940bb836202ea046c1490119036e2ca89128093106c024891281af0edc48940d39ffe3152067c18306120ce2007c3d50ace159400740a181421ed2007c3d7001e004453a40a3948e128c05140cb97922f0c5d689bf17ad030e26083c4814b02941ae40bf8302060c461406b80d61ad44bd40bd9976181465e40bb82a6053443b4037806e166430286091a2902565f281b5183902162038e768093012429284bd13a501e6602807916c501fe4f9809480f306cc5ea40778c1e1612035c6b502fe233a026c37906ca3c72024c52500920fbc1f08b8480932dec1f48cda808f377c7388692806f346468b860f1a2100d60768103128d00c62778e8a80530f5478f85b100f1009e1b782de802f) (q (ReplayFast.packedGroup 6 0x12e47698c95185a30f482a8df7008a15d465482e900a21bf43808d7d0dae0814553818b056e2fc4098807c81370554046c3d7011a0f52048c13f028e060c1eb808d8abe050a03dc001028e051200bc11302b610cc00b81bb095e019e1eb83d500224062031c063020a04345f1406397da03ec5f3405f80be2d0a026c0d7171203e467b403b99e2340c0818b9c805300ec0028155000e00a40b1403b81e60014003814102c900a6002810b0342055404481350792170c6aa8007005100d60848105168500be67f80f9171500a605b802900cd005e099815b093206ea002c155003e005c01a809f0242001c00281d3021e05c40bf81a51fd22ecc01d8119047a00bc0a98137032a06ea01dc035013e06940b88017000e049402686790075013677e8283033217f2002c123006a01347f28def024600d4002807b02420f0c03180b50121018e0918121000a0f0c0e0404d824600d40028121078602bc02681c1002e0924021404d9036023408b8bda806b00d409085e8806b045c0548c970c0e326a00bc007009a005c01a8117015e02da01ac017009a048c09080050786001c08b8063016e026c01a8b9519d2040c67d40b78052345204dc1170246048400283c3002e001c069809080c701340038c50802f01340918121002e3242026c123024200141e18007016e005c2f1807b00c6026c305804c80f7048403d40b7824602dc0638091022e02bc0d740c78246001c3088117015e026a05bc007016e045c01440b7800e045c033cd190c16330a002c1170b86324400380051aaa045c2e180290abe048c033860b1986031c031809a80cf001c0028d55022e170c014855f024634640638063009b33bc07e8d00805300a43018611198900a668b8607197d004e25981ba800b001408e804d0026048c2e180cd0242007c6f08667103600a45108bb5014500a609180dc8027048c6ef4005822e044c0038e23000a0384090804d00220e64097867d0ac6027c0928fbd06a20d0c1ab80290962122a002c1231bde027c00380050362388c056867d0ac2158c090811700ce199c00f85c31bc2206c0e1819f09fa109408f8013016e05cc073419f8ac619f404f8007000a048c6f780670cce388c056801f1bc2206c2e180f3022e06c407880e782be039c0cf8bd28387007c40d80f3013e04840038125014615fc07841b1825e19f404f81210246001c1e2800b00122ecc00281b10226141a0d8c12302420f14006856301e6122a057c09f024602ba031c09f0246018a0cfcbcf01fa2f3208fc15b0226002c0048425000a06ea04fc15b0226048c0cf809f0aca047c07983d4823f045c08f81b1024601da0d7c1af19fe337c08a8b8a833f03cc0cf81b1023e048c82b81c1822e01da0decdd502f5067e0de850109fe06c408f812301b63b3c0cf40358c2200d20cfc3d507ae159c0088155091501a60cf80691c5d06be0d780fd02122e020dfc15501e6140427f80f10966028a0dec1bb022e2a3a0d8c121024639b477280390ac204cc04f815b093206c40ddc0d10a0d06c60e989eb1f2506be5cc810319d901fe03f800083370e4c0cd826e816f004c05b802e835b06b45f7414f9836041460f412d96a22d340868b52802f178c09685a101e619cc1808016825b04b4058811702aa19cc59e814e825b045c00385e3040204b43398016835b2fac07e8be4825b02246f440f7800e39d407b812c834f3c841c48d2281270a8c2fa401b8126006a033c06700350136026801a834b1e2400d4017802e006a023c047003504d609a801a817b02f400d402f805e006a02cc059003503c6078801a8187030c00d40b98172006a013c027003500c6018801a80ab015400d405780ae006a034c0690035068e1be801a813b027400d41a19382006a0cfc6930035036606c801a833b3bd400d41998cfe006a0cbc697003506562cb801a8327280400d418f9e32006a0c6d06b00350626234801a830f2ba400d418389b6006a0bfcc0f003505f6783801a82f734e400d41799cfa006a0bbc793003505c63c1801a82df1ba400d41678a72006a0b0c5530035056e2a8801a8297130400d414789a6006a09fc4cb003504ce28e801a825f14ec00d41278a7a006a091c46f00350486236801a823b1a7400d411b8ab2006a08bc5570035044e2aa801a821f148400d410b8a3e006a076c6a30035038e07180ed172204345cb40ed822a043c68440e399d62dfc07c8ce481af04140848b9081ab136400d40d180361364037408b8a0e126c04540cf9e5e006a060ca5f003502ee60e8c2301fa30aa058c11101be1fb2057c5b100c70f64003805d00c502a60038c54814f40ac044c0070112029a047c291015e006c78380a901e6248404780b10165023e00d801f103603cc099808f004e06ac14d89210bfa034435180bf186d02c606a810b1b7902be057801a8077094412c803b1ed502be08d84d900e1021e0898086814f00e409740a59fca38aa04dccb301fa32c204ccfb103d501d63bd8160805300a4076403599da00d45cc4021804201d2049c51f1cb102460488673192d024654a809318da322c07e8c78810f021c6734081947a366a03acce319ea040c5c740678aae013634980691c45008601080fb020e2df2010ccdd021e2e1a00bc5570291001e0aa802101e60a844ca801b002e01343c4812101e6) (ReplayFast.packedGroup 6 0x40ac1e48f35005e001c018402f82aa035401080370792158c815810f034601bc012802701e6007c49080390cc2058401e8011012e00d43b4802e808f014c32187a2806b009c06a8155006e40ac0268d33003e03cc012806f03460f242b1803d13420044087843900fa022c067803502d2014c3218814807b00dc087875d0916111201cc15501aa008401b83c90ac2157c815810f034217dc6488c890c12326a01bc039007a05c2010c01f0016011c079892101aa009c0aa8ed3004219cc330802f147a06ac6cd82fb05460532017c01d00ba12ac62c8c7518ee0b9407c8b5d0066025c02d82ff017e20fa010c01f008e009c06a81551da600dc01c8033007a03ac59d802f00422f3c59f810717a100be06a802e806f03540aa902b07923cd41e2810b0342355401b405d97fe300c0828c00808f001c06a815502c6042c0d080891e6a012c05380319aaa020a012c031003e009406a81551da603cc0ea81ab068a0d4c1688a411436298415c8a6a808b2484520820914e500c60eb81d501aa055476980f3003e00c451e8185035240ac0324031869a0d4c17e8661151d009e079815501aa0232005c0d501e60554013808d00ba03b478980450062002c06a804700590176013805181e6035482b404781da3c4c0228031031a002c00f80f310360354490804702da01c40888b92808f0354079802701da055403a803e804f03b478980450016035404380ed1e260114018801f1036009c2088158804f03540aa8ed301da3c4c02280310016007c079881b006a00f473c83c90cf6011c01383230621011e0ba8db506da3e2a022c177008e035400f8031001603cc40d815505360934022805d013e0214028405d821e02d2022c0d5003e0904126829b008e00c40c6800b01da03cc40d815506da2484022810f02fa0c8c0478099207e077c0b6865900ba17f461a80bb020a30a2022c0f301aa007c1268155014a0214018800b003e206c06a815505de36840318045036a017c05d810d01f63092023c0ed0062011a028c17500c601142c881b5022202ea023c3b1046a0252018c00b01da007c07980d502aa00c40238127071a0ec408d83ad000e042c1a0802314423d841268148808f28f40d586f51b3500c600f80bd001603b406a80f302aa00c41d880a1000e05d403d810b0236049c062804700a2113a005c0ed07620a6c00f809b02aa03cc06a80ed0016285c1d880050152390c11b867b015e02446998265030d02be06a80da815303b400f809b02aa03cc06a800b142e0344089815b000a02a405781ab034e199412b818901b502be0ea8187071a3a6c8038a910a0e3d4c0d340a9800a0302050c0ed01e6007c05c86c70355002e1d880050536002a04dc0ed1fde001406a84730226007c40d81550152026c19183d302de19340ba8d871c4640240518da10322114204dc0a90cbe03cc06a8f1f0cca063407683b10226001400f881b02aa02bc1208235016640fc04a809f0142026c05ac18f06de12d404c40a9831a03b41d88005003e03cc40d80d5032e02bc11a8095015102be2fe813d01ca04a432c40a9832e001406a8473031a03b41d880d10226056c00f80f31036093411a8085016619ec04f80a10136074c0c7817d086e3654078409b81da0ec400280d5003e08d41268155014a026a050c5fd01de057c0da8bf904e62ec204dc0f31242035400f8191031a03a4089815b1036026c04f80a1032e17f406540a1831a02840548ea7019502a60768c4702de1df41d982388143388c0b78310813f03b407981551b4237d42b1855f1c4619ec0b7865a81372f0c0c080a0812b0be4790400b82b6366c011800b147a0e24702405f80c602540da814e806b017c01a4091947a06ac17b80739a6619ea02fc05f13f606cc0dc81071829017e01a807313f606d45a98105169d00d602f803517da041c5f7407d807210e41e48f930ac6010203dc001016227f2028c1350886014203cc5071c9e03d433d403580be00d407c8bea809b01346848b97020e33f2031c063035900b6096802d022a03e460e402f80f600bc03c8107173101ee6858cf902122e4a03cc105005d01ce5b88b6f020a2dca028ca3d024e046a022c15d008a03ec0868cd08097001404483c8808b332c0828cc68087042c08d402180861642001c04b00060114010815500da042c81580391e72046c339804b808a000c0258b87171e04145ca404b809603e40838cfa809734140848cf4802f0344089815b1d9600f4250843f0866012c0dd8563002e04dc09f848a808b045c64b40198226056c1e283c30016158c2b08a71084a06ea00bc03d026e1d7481d40038006005c5b181151915005e0799056800701f4022800300f231b403d8df7195a29fc0488a171bbe30c464a82e900a21bf43808d7d0dae005c2538167095e052c55384451da62fcc5d58ca30d5200642b6855f040a0f6415b84b4802f377c64a8df7195a285c61880510e061b0c53f80171a0a023428184a117822fcc07f807280f701ec636407d98da076c061800907b2157c0a583c280072c9457a8583000501ee2c190570ece00240a583c8808b011403ccb7d01e6026a022c0f918da011403c81db14fe005c04684a117e206cc50b8c2c80f3011407c8a7f097201e400b8c8280f33b2c03c404581f229fc03d80170122026c253814b096e))) (q (ReplayFast.packedGroup 5 0x6c2fb842108a200440dd81d503a6031402240118002042c00380d5001626d42d4801b0bee10842288d570bfa03cc82b8665000a034408b801f02aa1404259848b01e225d40088fb101460a9c01d401b81aa000400589b50b8616a4332815b022e042c00380f3003e05543438057033a01a402985fb069a10847c78451037e122c0088a50803317042e18245024e0754085813b027240146ed400d896a38aa005c00b01aa03cc33980070191002e00380d50016012450b802d0036035407980070016007c029868700921dec78f80e305fe0a9a005c00701aa03cc04281488003001c06a80f3003e00040058027003200340898025010a006e02781b700c22d7a006c00b01e60214006815b01a2009c00c800b003e000406a80f302aa003c53581b71375003600580d501e63c7c00d80d1004e006406a80f300161dec00f8001000e0554006802903aa049c0074029809e06dc17f806b01be24845bc81810255009e06a8a170015009606a80f300161de473a801f02aa043c0898fe501ee01ea00cc0f30032035482b800a8037014400540198016001c06a80f302aa0034016815b02260344520800e802f03c409b8f5302ad003600580f30109002e06a800b000a11ca005c00701aa002c05880d5029219cc644400b800e03540a4867301aa00a2003c025004e0354079801f02aa001c08b80171242006400d800d00161994017c01d00430b2c605400d80022884051400b800e0344089815b022e009407981550866141c005800d09163d4c30d867a8017001c068802502b6044c219850702aa007c07980d50032006c00b800b000a248408b83c91a66158c33d848b0c7e004404b80a300a6210c0a886e080370344089815b147a0f241e285630866010200cc00701a2044c0ad8117004a0354079815500360e4c0fc817b00420064219807880430344089815b000a03540aa902b00da10cc1328507015612ca00dc00702b6001406a80f3003e055400d80312055006e00f80d5000e00140ad801b0066139a00dc007022e03540aa8ed301e6007c12b825b003600840bc8aa51c8601ca010c117000a03540aa877f0cf60994699401b84f6064a003c01f01e6008400d8127000e00bc018caa503ee07e41cb8264805f055400f80d50042006c093802f000e3b4c00583c90abe00c439180928063025c12b825b045209ec0de401b8042049c017800701aa055400d402f81aa0554339804300d9006e00d8033072605ec76982fb04c9006e79a83c501b2027400d40078042049c04480070726066c0fc40078042001c06a81551da6029c025855f015a17d2010c0d502aa008408781a1006e) (q (ReplayFast.packedGroup 4 0xe00086770cf203540798005010a39c400380030bce326a003c155003e03cc06a815b022603440028001010a001c1eb800907aa157c1e480670cf210d400c81ba800f0f5c004800f03b2074c0eb807f1fca0052002c0050002199c00e867701e600844904005800a000433c80d501e6007c0aa800701b6002c089815b154a06ac1e483c503aa158c219801280170c8400040078002035407983210045000606a80070016045c00880dd0016000407980d5000e004400c8017086e00340028921022e007c0aa877b010a285c1eb85031e3e3f9417f801d014600ac023401994f629bc07e811514e602144dd401780220004005815b022e042c00380d501e605540dd806701b9003600c80010016045c0e98011000a001c06a80f3003e055400b843702fe0dc401f800d01b5006600581170022001c06a80f302aa015401f80dc802f002c0ad8001021606ec00880d1022e03cc0aa80168023006c00880f301aa000400590570cca00144908117000e007c00e8077004205ac00c80588037199407980d50016415c0028921022e001c00f801d00ee020401040118cca004407980d50016415c0028117000e006c03b824d0202008a00dc00b01e6035433290571242045c017401181e60354000800b20ae19940ad80050216001c00f85a9136a) (ReplayFast.packedGroup 1 0x6000433b867901aa03cc0aa80051912324408680f918e6080c5b440058006000433b867901aa3224648810518fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22834 : (runProg 6 (evenMask 217) (s22834,get4 s22834 0) p22834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h39 h56 h62 h64 h80 h84 h86 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4337 u22 22) u39 39) u86 86) u103 103)
  have u81 := (R (R (R (R Z4338 u22 22) u39 39) u86 86) u103 103)
  have u33 := (R (R (R (R Z4339 u22 22) u39 39) u86 86) u103 103)
  have u97 := (R (R (R (R Z4340 u22 22) u39 39) u86 86) u103 103)
  have good : Claims4 f s22834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4910,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z905 u17 17) u20 20) u22 22),(R (R Z6112 u16 16) u80 80),(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,⟨Z1850,(R (R Z7299 u16 16) u80 80),Z1850,Z1850⟩,(R Z2839 u103 103)⟩,⟨⟨(R u84 Z173 84),Z5137,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1190,(R (R Z6332 u16 16) u80 80),Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z363,(R (R Z5447 u22 22) u86 86),Z363,Z363⟩,⟨Z1411,(R Z6566 u64 64),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z7793 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3503⟩,⟨⟨Z519,(R (R Z5682 u39 39) u103 103),Z519,Z519⟩,⟨(R u29 Z1566 29),(R Z6847 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2549 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4961 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z969 84),Z6180,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z1905 109),Z7357,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5213 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1244 84),(R Z6398 u64 64),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u108 Z2177 108),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3300⟩,⟨⟨Z395,(R (R (R (R Z5482 u22 22) u39 39) u86 86) u103 103),Z395,Z395⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6618,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2359 109),Z3619⟩,⟨⟨Z555,Z5773,Z555,Z555⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6938 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2588 49),Z4738⟩⟩,⟨⟨⟨Z88,Z4997,Z88,Z88⟩,⟨(R u84 Z1027 84),(R (R Z6234 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1966,(R (R Z7413 u16 16) u80 80),Z1966,Z1966⟩,Z3011⟩,⟨⟨Z288,Z5249,Z288,Z288⟩,⟨Z1330,Z6452,Z1330,Z1330⟩,⟨(R u108 Z2269 108),Z7678,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3352⟩,⟨⟨Z460,Z5531,Z460,Z460⟩,⟨(R u93 Z1485 93),Z6755,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2421 109),Z3716⟩,⟨⟨Z594,Z5980,Z594,Z594⟩,⟨Z1756,Z7158,Z1756,Z1756⟩,(R u124 (R u84 Z2663 84) 124),(R (R Z4801 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5089 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2047 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z332,(R (R Z5421 u22 22) u86 86),Z332,Z332⟩,⟨Z1368,Z6522,Z1368,Z1368⟩,⟨(R u108 Z2290 108),Z7742,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3456⟩,⟨⟨Z496,Z5601,Z496,Z496⟩,⟨(R u29 Z1501 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2507 113),Z3794⟩,⟨⟨(R Z695 u16 16),Z6034,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1819,(R Z7247 u64 64),Z1819,Z1819⟩,(R u62 Z2751 62),(R (R Z4841 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4923,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z924 84),Z6130,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1854,(R (R Z7305 u16 16) u80 80),Z1854,Z1854⟩,(R u56 Z2846 56)⟩,⟨⟨(R u84 Z179 84),Z5147,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1197,(R (R Z6341 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u109 Z2128 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z372,(R (R Z5455 u22 22) u86 86),Z372,Z372⟩,⟨Z1419,Z6580,Z1419,Z1419⟩,⟨Z2329,Z7806,Z2329,Z2329⟩,Z3536⟩,⟨⟨Z531,Z5708,Z531,Z531⟩,⟨(R u93 Z1580 93),Z6854,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2554 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4968,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),Z6196,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1936,Z7366,Z1936,Z1936⟩,(R u62 Z2953 62)⟩,⟨⟨Z247,(R (R Z5217 u22 22) u86 86),Z247,Z247⟩,⟨(R u93 Z1281 93),Z6412,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,Z7607,Z2205,Z2205⟩,Z3321⟩,⟨⟨Z402,(R (R Z5493 u22 22) u86 86),Z402,Z402⟩,⟨(R u84 Z1453 84),Z6664,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R Z2381 u126 126),Z3639⟩,⟨⟨Z560,(R (R Z5817 u39 39) u103 103),Z560,Z560⟩,⟨(R Z1653 u80 80),Z6951,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2602 113),Z4750⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5021 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z6248,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1971,(R (R Z7421 u16 16) u80 80),Z1971,Z1971⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z297 u86 86),(R (R Z5269 u39 39) u103 103),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1347,Z6472,Z1347,Z1347⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7689,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3373⟩,⟨⟨Z471,(R (R Z5543 u39 39) u103 103),Z471,Z471⟩,⟨(R u93 Z1489 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3756⟩,⟨⟨(R u108 Z607 108),Z5994,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1762 u97 97),(R (R Z7189 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2688 49),(R (R (R (R Z4805 u22 22) u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5094 u22 22) u39 39) u86 86) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1149,(R (R Z6304 u16 16) u80 80),Z1149,Z1149⟩,⟨Z2067,(R (R Z7445 u16 16) u80 80),Z2067,Z2067⟩,(R u124 Z3089 124)⟩,⟨⟨Z347,(R (R Z5425 u22 22) u86 86),Z347,Z347⟩,⟨Z1380,Z6534,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u61 61),Z7754,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3463⟩,⟨⟨Z501,Z5619,Z501,Z501⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2515 113),Z3808⟩,⟨⟨(R Z721 u80 80),Z6052,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1825,(R Z7256 u64 64),Z1825,Z1825⟩,(R (R (R Z2784 u86 86) u120 120) u126 126),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4952 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z6140,Z953,Z953⟩,⟨(R u108 Z1858 108),Z7332,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u56 Z2853 56)⟩,⟨⟨Z185,Z5159,Z185,Z185⟩,⟨Z1201,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1201,Z1201⟩,⟨Z2153,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2153,Z2153⟩,Z3242⟩,⟨⟨Z380,(R (R Z5464 u22 22) u86 86),Z380,Z380⟩,⟨Z1440,Z6592,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R Z7814 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3581⟩,⟨⟨Z543,Z5719,Z543,Z543⟩,⟨(R u93 Z1590 93),Z6861,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2558 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4973,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),Z6210,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1948,Z7383,Z1948,Z1948⟩,(R u124 Z2975 124)⟩,⟨⟨Z262,Z5224,Z262,Z262⟩,⟨(R u93 Z1293 93),Z6426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2218 108),(R Z7651 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3326⟩,⟨⟨Z406,Z5510,Z406,Z406⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6680,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 Z2386 45),Z3649⟩,⟨⟨Z565,Z5842,Z565,Z565⟩,⟨(R Z1657 u80 80),(R (R Z7053 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2613 113),Z4761⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5035 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1036 84),Z6260,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1975,(R (R Z7428 u16 16) u80 80),Z1975,Z1975⟩,(R u124 Z3032 124)⟩,⟨⟨Z302,Z5284,Z302,Z302⟩,⟨Z1354,Z6488,Z1354,Z1354⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7699,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3399⟩,⟨⟨Z477,(R (R Z5560 u39 39) u103 103),Z477,Z477⟩,⟨(R u93 Z1493 93),Z6771,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u108 Z2466 108),Z3761⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6008,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1789 u33 33),(R (R Z7194 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2720 113),Z4816⟩⟩,⟨⟨⟨Z159,Z5103,Z159,Z159⟩,⟨Z1158,(R (R Z6312 u16 16) u80 80),Z1158,Z1158⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7451 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z5433 u22 22) u86 86),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1400,Z6546,Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z7768 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩,⟨⟨Z505,Z5654,Z505,Z505⟩,⟨(R u93 Z1532 93),Z6831,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2524 49),Z3848⟩,⟨⟨(R Z747 u16 16),Z6070,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,Z7267,Z1834,Z1834⟩,(R u56 Z2796 56),(R (R Z4877 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4957 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6172,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1863,(R Z7352 u64 64),Z1863,Z1863⟩,(R u49 Z2895 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z5208 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1221 56),Z6362,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u108 Z2164 108),(R (R Z7484 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3261⟩,⟨⟨Z386,(R (R Z5475 u22 22) u86 86),Z386,Z386⟩,⟨(R u84 Z1444 84),(R Z6600 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),(R Z7845 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3613⟩,⟨⟨Z548,Z5742,Z548,Z548⟩,⟨(R u93 Z1594 93),(R Z6873 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2578 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4983 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),Z6222,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1957,(R (R Z7400 u16 16) u80 80),Z1957,Z1957⟩,(R u124 Z2988 124)⟩,⟨⟨Z277,Z5234,Z277,Z277⟩,⟨Z1321,Z6436,Z1321,Z1321⟩,⟨(R u108 Z2224 108),Z7663,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3333⟩,⟨⟨(R u65 Z446 65),Z5523,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),(R Z6712 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2409 109),Z3670⟩,⟨⟨Z579,Z5968,Z579,Z579⟩,⟨(R Z1735 u33 33),(R (R Z7078 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2617 113),(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5061,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1040 84),Z6280,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u56 Z2042 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3044⟩,⟨⟨(R Z323 u39 39),Z5297,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1358,Z6504,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7733,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3434⟩,⟨⟨Z488,(R (R Z5590 u39 39) u103 103),Z488,Z488⟩,⟨(R u93 Z1497 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2485 u80 80),Z3767⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6020,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7200 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u62 (R u56 Z2736 56) 62),Z4827⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5119 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1178,(R (R Z6320 u16 16) u80 80),Z1178,Z1178⟩,⟨(R Z2082 u120 120),(R (R Z7456 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z356,(R (R Z5442 u22 22) u86 86),Z356,Z356⟩,⟨Z1407,Z6556,Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R Z7775 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨Z511,(R (R Z5672 u39 39) u103 103),Z511,Z511⟩,⟨(R u29 Z1556 29),Z6840,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2529 49),Z3854⟩,⟨⟨(R Z773 u80 80),Z6092,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u108 Z1846 108),(R (R Z7294 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2835 u120 120),(R (R Z4906 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4913 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),Z6114,(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨Z1851,(R (R Z7301 u16 16) u80 80),Z1851,Z1851⟩,(R u56 Z2841 56)⟩,⟨⟨(R u84 Z175 84),Z5139,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1193,(R (R Z6334 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z365,(R (R Z5448 u22 22) u86 86),Z365,Z365⟩,⟨Z1413,(R Z6568 u64 64),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R Z7796 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨Z522,(R (R Z5686 u39 39) u103 103),Z522,Z522⟩,⟨(R u29 Z1567 29),Z6848,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2551 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4965 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),Z6184,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1906 109),Z7362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2942⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5214 u22 22) u39 39) u86 86) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1251 u86 86) u120 120),Z6404,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2182,Z7552,Z2182,Z2182⟩,(R u124 Z3309 124)⟩,⟨⟨Z398,(R (R (R (R Z5483 u22 22) u39 39) u86 86) u103 103),Z398,Z398⟩,⟨(R u84 Z1450 84),Z6620,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2360 109),Z3620⟩,⟨⟨Z556,(R (R Z5789 u39 39) u103 103),Z556,Z556⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2589 49),Z4739⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5004 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1028 84),(R (R Z6236 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1967,(R (R Z7414 u16 16) u80 80),Z1967,Z1967⟩,Z3018⟩,⟨⟨Z291,(R (R Z5250 u39 39) u103 103),Z291,Z291⟩,⟨Z1341,Z6456,Z1341,Z1341⟩,⟨(R u108 Z2270 108),(R Z7681 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3357⟩,⟨⟨Z465,Z5533,Z465,Z465⟩,⟨(R u93 Z1486 93),Z6756,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2424 109),Z3719⟩,⟨⟨(R u108 Z595 108),Z5988,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1759 u97 97),(R (R Z7173 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u124 (R u84 Z2669 84) 124),(R (R Z4802 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5090 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,(R (R Z7442 u16 16) u80 80),Z2048,Z2048⟩,(R u124 Z3085 124)⟩,⟨⟨Z334,(R (R Z5422 u22 22) u86 86),Z334,Z334⟩,⟨Z1369,Z6524,Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z7743,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3458⟩,⟨⟨Z497,(R (R Z5609 u39 39) u103 103),Z497,Z497⟩,⟨(R u29 Z1503 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2508 113),Z3797⟩,⟨⟨(R Z718 u80 80),(R (R Z6042 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1821,Z7248,Z1821,Z1821⟩,(R (R Z2781 u120 120) u126 126),Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4924,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,Z6132,Z929,Z929⟩,⟨(R u108 Z1855 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u56 Z2847 56)⟩,⟨⟨(R u84 Z181 84),Z5156,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1198,(R (R Z6342 u16 16) u80 80),Z1198,Z1198⟩,⟨(R Z2133 u97 97),(R (R Z7474 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z374 u16 16),(R (R (R (R Z5456 u22 22) u39 39) u86 86) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1425,Z6584,Z1425,Z1425⟩,⟨(R u45 Z2330 45),(R Z7807 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩,⟨⟨Z536,(R (R Z5709 u39 39) u103 103),Z536,Z536⟩,⟨(R u93 Z1581 93),(R Z6855 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2555 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4970,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),Z6198,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1937,Z7371,Z1937,Z1937⟩,(R u62 Z2963 62)⟩,⟨⟨Z249,(R (R Z5221 u22 22) u86 86),Z249,Z249⟩,⟨(R u93 Z1286 93),Z6414,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z7611 u64 64),Z2209,Z2209⟩,Z3323⟩,⟨⟨(R Z403 u80 80),(R (R Z5494 u22 22) u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6668,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,Z2382,Z3641⟩,⟨⟨Z561,(R (R Z5822 u39 39) u103 103),Z561,Z561⟩,⟨Z1654,Z7022,Z1654,Z1654⟩,(R u113 Z2604 113),(R (R Z4753 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5029 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1032 84),Z6252,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1972,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1972,Z1972⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z298 u86 86),Z5276,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1348,Z6476,Z1348,Z1348⟩,⟨(R u108 Z2275 108),Z7691,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3375⟩,⟨⟨Z472,(R (R Z5551 u39 39) u103 103),Z472,Z472⟩,⟨(R u93 Z1490 93),Z6766,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2459 u16 16) u64 64),Z3758⟩,⟨⟨(R u108 Z611 108),Z5996,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1763 u97 97),(R (R Z7191 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2705 u61 61),(R (R Z4806 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5095 u22 22) u86 86),Z141,Z141⟩,⟨Z1153,(R (R Z6306 u16 16) u80 80),Z1153,Z1153⟩,⟨Z2069,(R (R Z7447 u16 16) u80 80),Z2069,Z2069⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z5430 u22 22) u86 86),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1383,Z6536,Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z7757,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3464⟩,⟨⟨Z502,(R (R Z5625 u39 39) u103 103),Z502,Z502⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6809,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3823⟩,⟨⟨Z722,Z6062,Z722,Z722⟩,⟨Z1828,Z7257,Z1828,Z1828⟩,(R (R Z2785 u86 86) u126 126),(R (R Z4860 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4953 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,Z6146,Z954,Z954⟩,⟨(R u108 Z1859 108),Z7341,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u56 Z2856 56)⟩,⟨⟨(R u84 Z186 84),(R (R Z5165 u39 39) u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1209,Z6350,Z1209,Z1209⟩,⟨Z2156,(R (R Z7479 u16 16) u80 80),Z2156,Z2156⟩,Z3258⟩,⟨⟨Z382,(R (R (R (R Z5465 u22 22) u39 39) u86 86) u103 103),Z382,Z382⟩,⟨(R u84 Z1441 84),Z6594,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7833,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3585⟩,⟨⟨Z544,(R (R Z5725 u39 39) u103 103),Z544,Z544⟩,⟨(R u93 Z1591 93),(R Z6862 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2575,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),Z6212,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1951,Z7384,Z1951,Z1951⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z270 u22 22),(R (R Z5227 u39 39) u103 103),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1299 93),Z6428,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2219 108),(R Z7659 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3327⟩,⟨⟨(R u1 Z408 1),Z5512,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1458 124),Z6692,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2394 45),Z3651⟩,⟨⟨Z567,Z5954,Z567,Z567⟩,⟨(R Z1658 u80 80),(R (R Z7069 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2614 113),Z4767⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5042,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1037 84),Z6262,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1976,(R (R Z7432 u16 16) u80 80),Z1976,Z1976⟩,(R u124 Z3034 124)⟩,⟨⟨Z305,(R (R Z5285 u39 39) u103 103),Z305,Z305⟩,⟨Z1355,Z6496,Z1355,Z1355⟩,⟨(R u108 Z2281 108),Z7706,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3417⟩,⟨⟨Z478,(R (R Z5561 u39 39) u103 103),Z478,Z478⟩,⟨(R u93 Z1494 93),Z6773,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u108 Z2467 108),Z3762⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6012,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1799,(R (R Z7196 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2726 113),Z4817⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5107 u39 39) u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1167,(R (R Z6314 u16 16) u80 80),Z1167,Z1167⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z5434 u22 22) u86 86),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,Z6548,Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z7770,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩,⟨⟨Z507,(R (R Z5655 u39 39) u103 103),Z507,Z507⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,(R u49 Z2525 49),Z3849⟩,⟨⟨(R Z748 u16 16),Z6078,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z7278,Z1837,Z1837⟩,Z2828,(R (R Z4878 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4958 u22 22) u39 39) u86 86) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z6174 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1867,Z7353,Z1867,Z1867⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z5209 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1232 84),Z6366,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u108 Z2166 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3263⟩,⟨⟨Z389,(R (R Z5476 u22 22) u86 86),Z389,Z389⟩,⟨Z1445,Z6608,Z1445,Z1445⟩,(R u62 (R u45 Z2339 45) 62),Z3614⟩,⟨⟨Z550,(R (R Z5753 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1595 93),(R Z6877 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2579 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4985,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),Z6224,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1961,(R (R Z7402 u16 16) u80 80),Z1961,Z1961⟩,Z2992⟩,⟨⟨Z282,Z5238,Z282,Z282⟩,⟨Z1322,Z6440,Z1322,Z1322⟩,⟨Z2231,Z7673,Z2231,Z2231⟩,Z3337⟩,⟨⟨(R u65 Z447 65),(R (R Z5524 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2411 109),Z3677⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5970 u16 16) u80 80),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1736 u33 33),(R (R Z7080 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2626,Z4783⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5065 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1041 84),Z6284,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u56 Z2044 56),(R (R Z7436 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3051⟩,⟨⟨Z328,Z5302,Z328,Z328⟩,⟨Z1359,Z6512,Z1359,Z1359⟩,⟨(R u108 Z2286 108),Z7735,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3451⟩,⟨⟨Z491,Z5592,Z491,Z491⟩,⟨(R u93 Z1498 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2496 49),Z3769⟩,⟨⟨Z688,Z6024,Z688,Z688⟩,⟨(R Z1815 u97 97),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u62 Z2742 62),(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5126,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1180,(R (R Z6326 u16 16) u80 80),Z1180,Z1180⟩,⟨Z2083,(R (R Z7457 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z3100 124)⟩,⟨⟨Z357,(R (R Z5443 u22 22) u86 86),Z357,Z357⟩,⟨Z1408,Z6558,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z7782,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3498⟩,⟨⟨Z512,Z5674,Z512,Z512⟩,⟨(R u29 Z1557 29),Z6842,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2530 49),Z3855⟩,⟨⟨(R Z774 u80 80),(R Z6098 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1847,(R (R Z7295 u16 16) u80 80),Z1847,Z1847⟩,(R (R Z2836 u103 103) u120 120),Z4907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4920,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z6118,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u108 Z1852 108),(R (R Z7302 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u84 Z177 84),(R (R Z5140 u39 39) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1195,(R (R Z6336 u16 16) u80 80),Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z366,(R (R Z5449 u22 22) u86 86),Z366,Z366⟩,⟨Z1414,Z6570,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z7803,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨Z524,Z5687,Z524,Z524⟩,⟨(R u29 Z1568 29),Z6850,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4966,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z6192,Z979,Z979⟩,⟨(R (R Z1920 u97 97) u103 103),Z7364,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2946⟩,⟨⟨(R u65 Z239 65),(R (R Z5215 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z6408,Z1254,Z1254⟩,⟨Z2187,Z7567,Z2187,Z2187⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z5487 u22 22) u39 39) u86 86) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1451,Z6656,Z1451,Z1451⟩,(R u109 Z2362 109),Z3632⟩,⟨⟨Z557,(R (R Z5790 u39 39) u103 103),Z557,Z557⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2590 49),(R (R Z4743 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5005,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),Z6238,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1968,(R (R Z7415 u16 16) u80 80),Z1968,Z1968⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z294 u86 86),Z5259,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1342,Z6460,Z1342,Z1342⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7684 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3359⟩,⟨⟨Z466,(R (R Z5534 u39 39) u103 103),Z466,Z466⟩,⟨(R u93 Z1487 93),Z6758,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2435,Z3722⟩,⟨⟨(R u108 Z600 108),Z5990,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1760 u97 97),Z7180,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u124 (R u84 Z2674 84) 124),(R (R Z4803 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5091 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R Z6300 u16 16) u80 80),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u56 Z2049 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z340,(R (R (R (R Z5423 u22 22) u39 39) u86 86) u103 103),Z340,Z340⟩,⟨Z1370,Z6528,Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z7746,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩,⟨⟨Z498,Z5616,Z498,Z498⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6789 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2511 113),Z3799⟩,⟨⟨(R Z719 u80 80),Z6046,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1822,Z7249,Z1822,Z1822⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4929 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z934 u81 81) u86 86),Z6134,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1856,Z7320,Z1856,Z1856⟩,(R u56 Z2850 56)⟩,⟨⟨(R u84 Z183 84),(R (R Z5157 u39 39) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1199,(R (R Z6344 u16 16) u80 80),Z1199,Z1199⟩,⟨Z2136,(R (R Z7475 u16 16) u80 80),Z2136,Z2136⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R Z5458 u22 22) u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6586,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z7808,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩,⟨⟨Z539,(R (R Z5717 u39 39) u103 103),Z539,Z539⟩,⟨(R u93 Z1582 93),Z6857,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2556 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4971 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z6200,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1940,Z7372,Z1940,Z1940⟩,(R u62 Z2965 62)⟩,⟨⟨Z256,Z5222,Z256,Z256⟩,⟨(R u93 Z1287 93),Z6416,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),Z7618,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3324⟩,⟨⟨(R Z404 u80 80),(R (R Z5498 u22 22) u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u124 Z1455 124),(R Z6672 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2383 45),Z3642⟩,⟨⟨Z562,(R (R Z5823 u39 39) u103 103),Z562,Z562⟩,⟨(R Z1655 u80 80),(R (R Z7038 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2605 113),Z4755⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5030 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1034 84),Z6256,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1973,(R (R Z7425 u16 16) u80 80),Z1973,Z1973⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z299 u86 86),(R (R Z5277 u39 39) u103 103),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1350,Z6480,Z1350,Z1350⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7696 u64 64),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3385⟩,⟨⟨Z475,Z5552,Z475,Z475⟩,⟨(R u93 Z1491 93),Z6769,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3759⟩,⟨⟨(R Z612 u80 80),Z5998,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1765,(R (R Z7192 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2708 113),(R (R Z4812 u22 22) u86 86)⟩⟩,⟨⟨⟨Z146,(R (R Z5096 u22 22) u86 86),Z146,Z146⟩,⟨Z1154,(R (R Z6308 u16 16) u80 80),Z1154,Z1154⟩,⟨Z2071,(R (R Z7448 u16 16) u80 80),Z2071,Z2071⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z5431 u22 22) u86 86),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1394,Z6538,Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R Z7758 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩,⟨⟨Z503,(R (R Z5626 u39 39) u103 103),Z503,Z503⟩,⟨(R u93 Z1527 93),Z6829,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2522,Z3827⟩,⟨⟨Z724,Z6064,Z724,Z724⟩,⟨Z1830,Z7259,Z1830,Z1830⟩,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z4868 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4954 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z957 u17 17) u20 20),Z6154,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1860,Z7344,Z1860,Z1860⟩,(R u56 Z2859 56)⟩,⟨⟨(R u84 Z187 84),(R (R Z5166 u39 39) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u56 Z1210 56),Z6358,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2158 u44 44),(R (R Z7481 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3259⟩,⟨⟨Z383,(R (R (R (R Z5473 u22 22) u39 39) u86 86) u103 103),Z383,Z383⟩,⟨Z1442,Z6596,Z1442,Z1442⟩,⟨(R u45 Z2336 45),(R Z7836 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3589⟩,⟨⟨Z545,(R (R Z5726 u39 39) u103 103),Z545,Z545⟩,⟨(R u93 Z1592 93),Z6869,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2576 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4979,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z6216,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1953,(R Z7387 u64 64),Z1953,Z1953⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z273 u22 22),Z5228,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1304 u81 81),Z6432,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2220 108),Z7661,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3328⟩,⟨⟨(R u65 Z434 65),Z5521,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6696,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u45 Z2395 45),Z3656⟩,⟨⟨Z568,Z5958,Z568,Z568⟩,⟨Z1712,(R (R Z7073 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2615 113),(R (R Z4769 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5058 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1038 84),Z6272,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2030,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2030,Z2030⟩,(R u124 Z3035 124)⟩,⟨⟨Z308,(R (R Z5286 u39 39) u103 103),Z308,Z308⟩,⟨Z1356,Z6500,Z1356,Z1356⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7711 u64 64),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3422⟩,⟨⟨Z483,(R (R Z5565 u39 39) u103 103),Z483,Z483⟩,⟨(R u93 Z1495 93),Z6774,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u108 Z2472 108),Z3763⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6014,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7197 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2731,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨Z163,Z5115,Z163,Z163⟩,⟨Z1172,(R (R Z6316 u16 16) u80 80),Z1172,Z1172⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7453 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z3096 124)⟩,⟨⟨Z353,(R (R (R (R Z5435 u22 22) u39 39) u86 86) u103 103),Z353,Z353⟩,⟨Z1403,Z6552,Z1403,Z1403⟩,⟨(R u109 Z2318 109),Z7771,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3493⟩,⟨⟨Z508,(R (R Z5664 u39 39) u103 103),Z508,Z508⟩,⟨(R u29 Z1554 29),(R Z6838 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49),Z3850⟩,⟨⟨(R Z771 u80 80),Z6086,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1844 u44 44),(R Z7282 u64 64),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2831,(R (R Z4882 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4959 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z967 84),(R (R Z6176 u16 16) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u45 Z1879 45),Z7354,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z5210 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1233 84),Z6368,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u108 Z2175 108),(R (R Z7486 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z391,(R (R Z5480 u22 22) u86 86),Z391,Z391⟩,⟨(R u124 Z1446 124),Z6612,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2356 109),Z3615⟩,⟨⟨Z551,(R (R Z5762 u39 39) u103 103),Z551,Z551⟩,⟨Z1606,(R Z6883 u64 64),Z1606,Z1606⟩,(R u49 Z2586 49),Z4733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4991,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z6228,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1962,(R (R Z7403 u16 16) u80 80),Z1962,Z1962⟩,(R Z2997 u126 126)⟩,⟨⟨Z284,(R (R Z5239 u39 39) u103 103),Z284,Z284⟩,⟨Z1323,Z6444,Z1323,Z1323⟩,⟨Z2235,Z7674,Z2235,Z2235⟩,Z3339⟩,⟨⟨Z455,Z5525,Z455,Z455⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6733 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2412 109),Z3710⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5972 u16 16) u80 80),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1749,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1749,Z1749⟩,Z2628,(R (R Z4799 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5072,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z6288,Z1042,Z1042⟩,⟨Z2045,(R (R Z7438 u16 16) u80 80),Z2045,Z2045⟩,(R u124 Z3079 124)⟩,⟨⟨Z329,(R (R Z5418 u22 22) u86 86),Z329,Z329⟩,⟨Z1360,Z6516,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2287 108) 124),Z7736,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3452⟩,⟨⟨Z492,Z5599,Z492,Z492⟩,⟨(R u93 Z1499 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3773⟩,⟨⟨Z689,(R Z6028 u64 64),Z689,Z689⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7226 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u62 (R u56 Z2745 56) 62),Z4831⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5129,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1181,(R (R Z6328 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u45 Z2084 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z359,(R (R Z5445 u22 22) u86 86),Z359,Z359⟩,⟨Z1409,Z6560,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z7785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨Z513,(R (R Z5680 u39 39) u103 103),Z513,Z513⟩,⟨(R u29 Z1564 29),Z6843,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),Z3857⟩,⟨⟨Z776,Z6108,Z776,Z776⟩,⟨Z1848,(R (R Z7296 u16 16) u80 80),Z1848,Z1848⟩,(R (R Z2837 u103 103) u120 120),Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4922 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z923 84),Z6120,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u108 Z1853 108),(R (R Z7303 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u56 Z2844 56)⟩,⟨⟨Z178,Z5141,Z178,Z178⟩,⟨Z1196,(R (R Z6340 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u109 Z2122 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3211⟩,⟨⟨Z369,(R (R Z5453 u22 22) u86 86),Z369,Z369⟩,⟨Z1416,Z6572,Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z7804,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3524⟩,⟨⟨Z529,Z5692,Z529,Z529⟩,⟨(R u29 Z1569 29),Z6851,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2553 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4967,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z6194,Z980,Z980⟩,⟨Z1924,Z7365,Z1924,Z1924⟩,(R u62 Z2952 62)⟩,⟨⟨Z244,(R (R Z5216 u22 22) u86 86),Z244,Z244⟩,⟨(R u29 Z1255 29),Z6410,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z7576,Z2189,Z2189⟩,Z3317⟩,⟨⟨(R Z401 u80 80),(R (R Z5488 u22 22) u86 86),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 Z1452 124),Z6660,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2364 109),Z3633⟩,⟨⟨Z558,(R (R Z5795 u39 39) u103 103),Z558,Z558⟩,⟨Z1650,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1650,Z1650⟩,(R u49 Z2591 49),Z4744⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5011,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),Z6244,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1969,(R (R Z7419 u16 16) u80 80),Z1969,Z1969⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z296 u86 86),(R (R Z5260 u39 39) u103 103),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1345,Z6464,Z1345,Z1345⟩,⟨(R u108 Z2272 108),Z7688,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3372⟩,⟨⟨Z470,Z5541,Z470,Z470⟩,⟨(R u93 Z1488 93),(R Z6763 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2456 u44 44) u64 64),Z3735⟩,⟨⟨(R u108 Z606 108),Z5992,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1761 u97 97),(R Z7187 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2682 49),(R (R Z4804 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5093 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z6302 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u56 Z2050 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z343,(R (R Z5424 u22 22) u86 86),Z343,Z343⟩,⟨Z1376,(R Z6530 u64 64),Z1376,Z1376⟩,⟨(R u45 Z2302 45),(R Z7747 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3462⟩,⟨⟨Z499,(R (R Z5617 u39 39) u103 103),Z499,Z499⟩,⟨(R u29 Z1506 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),Z3800⟩,⟨⟨(R Z720 u80 80),Z6050,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1824,Z7251,Z1824,Z1824⟩,(R (R Z2783 u86 86) u120 120),(R (R Z4851 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4936,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z6138,Z936,Z936⟩,⟨Z1857,Z7323,Z1857,Z1857⟩,(R u56 Z2852 56)⟩,⟨⟨(R u84 Z184 84),Z5158,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1200,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1200,Z1200⟩,⟨Z2146,(R (R Z7477 u16 16) u80 80),Z2146,Z2146⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z378 u16 16),(R (R Z5463 u22 22) u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6588,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7811 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3575⟩,⟨⟨Z541,Z5718,Z541,Z541⟩,⟨(R u93 Z1583 93),Z6858,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2557 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4972,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),Z6202,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1943,Z7373,Z1943,Z1943⟩,(R Z2970 u60 60)⟩,⟨⟨Z258,Z5223,Z258,Z258⟩,⟨(R u93 Z1292 93),Z6420,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2217 108),Z7641,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3325⟩,⟨⟨(R Z405 u80 80),Z5509,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1456 84),Z6676,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2385 45),Z3644⟩,⟨⟨Z563,(R (R Z5827 u39 39) u103 103),Z563,Z563⟩,⟨(R Z1656 u80 80),(R Z7052 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2612 113),(R (R Z4760 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5031 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1035 84),Z6258,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1974,(R (R Z7426 u16 16) u80 80),Z1974,Z1974⟩,(R u124 Z3031 124)⟩,⟨⟨Z300,Z5279,Z300,Z300⟩,⟨Z1353,Z6484,Z1353,Z1353⟩,⟨(R u124 (R u108 Z2278 108) 124),Z7697,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3395⟩,⟨⟨Z476,(R (R Z5559 u39 39) u103 103),Z476,Z476⟩,⟨(R u93 Z1492 93),Z6770,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6000,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7193 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2719 113),Z4814⟩⟩,⟨⟨⟨Z148,(R (R Z5101 u22 22) u86 86),Z148,Z148⟩,⟨Z1155,(R (R Z6310 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2074,(R (R Z7449 u16 16) u80 80),Z2074,Z2074⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z5432 u22 22) u86 86),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1396,Z6540,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z7765 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨Z504,(R (R Z5631 u39 39) u103 103),Z504,Z504⟩,⟨(R u93 Z1529 93),Z6830,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2523 49),Z3830⟩,⟨⟨(R Z746 u16 16),Z6066,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1831,Z7266,Z1831,Z1831⟩,Z2787,(R (R Z4876 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4955 u22 22) u86 86),Z35,Z35⟩,⟨(R (R Z958 u17 17) u20 20),Z6156,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u108 Z1862 108),Z7345,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z189,(R (R Z5171 u39 39) u103 103),Z189,Z189⟩,⟨(R u56 Z1211 56),Z6360,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2159 u44 44),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3260⟩,⟨⟨Z385,(R (R Z5474 u22 22) u86 86),Z385,Z385⟩,⟨(R u124 Z1443 124),(R Z6598 u64 64),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7839 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3596⟩,⟨⟨Z546,(R (R Z5731 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1593 93),Z6872,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2577 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4980,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z6220,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1954,(R Z7394 u64 64),Z1954,Z1954⟩,(R u124 Z2987 124)⟩,⟨⟨Z275,Z5229,Z275,Z275⟩,⟨Z1307,Z6434,Z1307,Z1307⟩,⟨(R u108 Z2223 108),Z7662,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3331⟩,⟨⟨(R u65 Z441 65),Z5522,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z6704,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2398 45),Z3665⟩,⟨⟨Z573,Z5964,Z573,Z573⟩,⟨Z1723,(R (R Z7074 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2616 113),Z4772⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5060,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1039 84),Z6276,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2041,(R (R Z7434 u16 16) u80 80),Z2041,Z2041⟩,Z3038⟩,⟨⟨Z314,(R (R Z5291 u39 39) u103 103),Z314,Z314⟩,⟨Z1357,Z6502,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7722 u64 64),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3427⟩,⟨⟨Z486,Z5589,Z486,Z486⟩,⟨(R u93 Z1496 93),(R Z6778 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u108 Z2478 108),Z3764⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6016,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7198 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2734,Z4819⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5116,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1175,(R (R Z6318 u16 16) u80 80),Z1175,Z1175⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7455 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z354,(R (R Z5436 u22 22) u86 86),Z354,Z354⟩,⟨Z1406,Z6554,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z7774,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨Z509,Z5671,Z509,Z509⟩,⟨(R u29 Z1555 29),Z6839,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2527 49),Z3852⟩,⟨⟨(R Z772 u80 80),Z6090,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1845,(R Z7292 u64 64),Z1845,Z1845⟩,(R (R Z2834 u103 103) u120 120),Z4888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4960 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z968 84),Z6178,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7356,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5211 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z6392,Z1235,Z1235⟩,⟨(R u108 Z2176 108),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z392,(R (R (R (R Z5481 u22 22) u39 39) u86 86) u103 103),Z392,Z392⟩,⟨(R u84 Z1447 84),Z6616,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2357 109),Z3618⟩,⟨⟨Z554,(R (R Z5767 u39 39) u103 103),Z554,Z554⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2587 49),(R (R Z4736 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4994 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1026 84),(R Z6230 u64 64),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1963,(R (R Z7409 u16 16) u80 80),Z1963,Z1963⟩,Z2999⟩,⟨⟨Z286,Z5246,Z286,Z286⟩,⟨Z1327,(R Z6448 u64 64),Z1327,Z1327⟩,⟨Z2241,(R Z7677 u64 64),Z2241,Z2241⟩,Z3351⟩,⟨⟨Z459,Z5526,Z459,Z459⟩,⟨(R u93 Z1484 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2420 109),Z3715⟩,⟨⟨Z593,Z5974,Z593,Z593⟩,⟨Z1755,(R Z7127 u64 64),Z1755,Z1755⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4800 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5088 u22 22) u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1065 u17 17) u22 22),(R Z6292 u64 64),(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,⟨(R u56 Z2046 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z331,(R (R Z5419 u22 22) u86 86),Z331,Z331⟩,⟨Z1362,Z6520,Z1362,Z1362⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7740 u64 64),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3454⟩,⟨⟨Z495,(R (R Z5600 u39 39) u103 103),Z495,Z495⟩,⟨Z1500,(R (R Z6785 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2506 113),Z3793⟩,⟨⟨(R Z694 u16 16),Z6030,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1818,Z7240,Z1818,Z1818⟩,(R u62 (R u56 Z2748 56) 62),Z4840⟩⟩,⟨⟨⟨Z172,(R (R Z5130 u39 39) u103 103),Z172,Z172⟩,⟨Z1184,(R (R Z6330 u16 16) u80 80),Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z360,(R (R (R (R Z5446 u22 22) u39 39) u86 86) u103 103),Z360,Z360⟩,⟨Z1410,Z6564,Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z7786 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩,⟨⟨Z518,(R (R Z5681 u39 39) u103 103),Z518,Z518⟩,⟨(R u29 Z1565 29),Z6846,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49),Z3861⟩,⟨⟨Z883,(R (R Z6110 u16 16) u80 80),Z883,Z883⟩,⟨(R u108 Z1849 108),(R (R Z7298 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R Z2838 u103 103) u120 120),Z4909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22834 ok22834)
