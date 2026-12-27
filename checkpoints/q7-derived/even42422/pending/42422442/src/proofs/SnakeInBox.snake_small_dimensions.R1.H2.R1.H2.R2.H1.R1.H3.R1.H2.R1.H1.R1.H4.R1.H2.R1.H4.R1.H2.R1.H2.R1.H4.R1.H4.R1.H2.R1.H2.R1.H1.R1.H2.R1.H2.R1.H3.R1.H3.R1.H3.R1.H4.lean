import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s43560 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15906709681) (lf 828759099599945766) (lf 286739)) (node (lf 846763051944411276) (lf 734173610880778264) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651826838) (lf 6346436651858344083484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12470512451469747699730) (lf 91268592222216) (lf 12470512451469747699730) (lf 12470512451469747699730))) (node (node (lf 4899020807) (lf 140753999085758) (lf 1153040265016705092) (lf 4899020807)) (node (lf 6715398561535624495238) (lf 810737553727979550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094074909) (lf 7084333437505344225310) (lf 4094074909) (lf 4094074909)) (node (lf 48934106505241) (lf 107761535320076) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 96217938911367) (lf 3162407) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390292645) (lf 1008901984982138926) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713432342661) (lf 8264925065921484406828) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1153030365788028942) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84023517546404981246148614) (lf 3539279) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 7895909108658213191704) (lf 16308953267) (lf 16308953267)) (node (lf 7969930299079227113608) (lf 7896125297933001785398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 108863999754296) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 7158066364012550996100) (lf 16443662547) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 1335331) (lf 900803493190197272) (lf 1335331) (lf 1335331)) (node (lf 31339638497305) (lf 8264916049926136627228) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443449493) (lf 8560027915313891016712) (lf 16443449493) (lf 16443449493))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 918841536971112478) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4228309039) (lf 7379562407478526738462) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905540248) (lf 1062946278478807052) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1543675923) (lf 3457327) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 1008905283517022260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 963880284776317062) (lf 7527172396562072010796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564909264) (lf 91269531746326) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 7379454317788934766616) (lf 101716973740181) (lf 101716973740181)) (node (lf 59928820162573) (lf 140747891343368) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 114362497499206) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 10000375941) (lf 16577880279) (lf 140750777352262) (lf 10000375941)) (node (lf 99517413531813) (lf 878296495806578716) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288604825) (lf 7527091322972686172188) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426781003847) (lf 140749300629512) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 1155085) (lf 3522833) (lf 1155085) (lf 1155085)) (node (lf 128104447385737) (lf 963862685005709347) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047702584) (lf 7895981175048344272936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 107761669537806) (lf 1728715) (lf 1728715))) (node (node (lf 83417800140907063963435012) (lf 3473723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221903) (lf 918841539252813888) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874309) (lf 7379562416274619760686) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819))) (node (node (lf 10330573028832560988180) (lf 3178861) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9002857885867424759956) (lf 7895990173451506008088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117504253868195217548) (lf 12348489755) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 130856380121176) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4764917767) (lf 1693418338862825528) (lf 8781541992974418231352) (lf 4764917767)) (node (lf 30239724216359) (lf 918841536836894748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564861) (lf 6715371534432717832222) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 7969930263337716285448) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 112711552835717) (lf 3440925) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 918841537910636588) (lf 11745468587) (lf 11745468587)) (node (lf 1597507) (lf 7379562412976084877352) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7674593210272011567118) (lf 1826911) (lf 1826911))) (node (node (lf 99516339626117) (lf 3162439) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766697) (lf 963882483530252364) (lf 106114751766697) (lf 106114751766697)) (node (lf 110514274869385) (lf 7527136372163099492404) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 129753513033766) (lf 15638241445) (lf 15638241445))) (node (node (lf 972878684850667656) (lf 3219847) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107957911) (lf 7527172385566955733016) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 101166881374235) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 17181884534) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 1204357) (lf 17248886993) (lf 1098975077242667046) (lf 1204357)) (node (lf 8117414155484147122316) (lf 774708756306296856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 31339772813353) (lf 7084306414808068325404) (lf 31339772813353) (lf 31339772813353)) (node (lf 16309215443) (lf 108860778528776) (lf 16309215443) (lf 16309215443))) (node (node (lf 4899151881) (lf 2105569) (lf 8560262136579375169606) (lf 4899151881)) (node (lf 8486322024707295297670) (lf 819741998096760862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 499741) (lf 8264925058224903012382) (lf 499741) (lf 499741)) (node (lf 6510288921) (lf 127552744914956) (lf 6510288921) (lf 6510288921))) (node (node (lf 95668115988618) (lf 3375401) (lf 95668115988618) (lf 95668115988618)) (node (lf 130303739125925) (lf 819754092724666420) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758931077) (lf 7527082324569524437036) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401323098192) (lf 1153040261392826382) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 87421443301511) (lf 3408215) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579237) (lf 6420178589958019465240) (lf 31339638579237) (lf 31339638579237)) (node (lf 8560262142083443753096) (lf 7896107289032050409536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 129754720993336) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 2483101701) (lf 2007157) (lf 972878686393663544) (lf 2483101701)) (node (lf 417827) (lf 963853888912646168) (lf 417827) (lf 417827)) (node (lf 4362543145) (lf 7379481341585722294300) (lf 4362543145) (lf 4362543145)) (node (lf 16443285653) (lf 7969741112153366380552) (lf 16443285653) (lf 16443285653))) (node (node (lf 900812294652502148) (lf 3383707) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92919941079177) (lf 1008893184392585246) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575599) (lf 7527172388865490616350) (lf 12953575599) (lf 12953575599)) (node (lf 761883) (lf 7674674273965792755724) (lf 761883) (lf 761883))) (node (node (lf 14161191059) (lf 3375413) (lf 14161191059) (lf 14161191059)) (node (lf 61026049810471) (lf 878307492667850806) (lf 61026049810471) (lf 61026049810471)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 114359276273686) (lf 1925349) (lf 1925349))) (node (node (lf 7896026205551422750854) (lf 3539297) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702322573461) (lf 6641602569237720039448) (lf 134702322573461) (lf 134702322573461)) (node (lf 100344827939107644646129676) (lf 140747891376140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742763) (lf 134153707094086) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 13221666949) (lf 16577650871) (lf 1071971072335528016) (lf 13221666949)) (node (lf 125906229469349) (lf 810737553593761820) (lf 125906229469349) (lf 125906229469349)) (node (lf 833265998702641304) (lf 7527136358968959959068) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103366625961301253300994070) (lf 8781478916191355863048) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 42333143932939) (lf 3277077) (lf 42333143932939) (lf 42333143932939)) (node (lf 128105521160329) (lf 783720904101576748) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691389105) (lf 7379481348182792060968) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 127552879132686) (lf 6510321741) (lf 6510321741))) (node (node (lf 86321931657363) (lf 3408193) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010555477762724118670) (lf 1008911876090232867) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729259970569) (lf 7527172397661583638574) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 127554355527716) (lf 7852597349) (lf 7852597349))) (node (node (lf 101715094462613) (lf 3211631) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 7379508360984463310872) (lf 1499191) (lf 1499191)) (node (lf 8707854109071898083468) (lf 13288824902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 129757942218856) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 11208302727) (lf 208914994790492) (lf 8781587028970692018232) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 1008895937198424092) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564851) (lf 7895963155152276619294) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 1153049057083326472) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 918828891447050372) (lf 3359007) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15772016811) (lf 1008900885470511148) (lf 15772016811) (lf 15772016811)) (node (lf 680003) (lf 7527172394363048755240) (lf 680003) (lf 680003)) (node (lf 778327) (lf 891809492772634638) (lf 778327) (lf 778327))) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 1008918479804039244) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128107668906183) (lf 7896107282434980642868) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 12349472824) (lf 16443547845) (lf 16443547845))) (node (node (lf 221203) (lf 3441021) (lf 221203) (lf 221203)) (node (lf 135802505339063) (lf 8265060162915189489688) (lf 135802505339063) (lf 135802505339063)) (node (lf 794705) (lf 936856485035114564) (lf 794705) (lf 794705)) (node (lf 16040960233) (lf 1153012775078117412) (lf 16040960233) (lf 16040960233))))) (node (node (node (node (lf 1204359) (lf 1153052362330144976) (lf 8560118003799113007142) (lf 1204359)) (node (lf 10551960982613777399830) (lf 810737553325326360) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558553) (lf 8264898035527627112476) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564352149) (lf 129751499767816) (lf 14564352149) (lf 14564352149))) (node (node (lf 92919001325703) (lf 3162371) (lf 9002983999846767853648) (lf 92919001325703)) (node (lf 57727112241189) (lf 864777994370547742) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685058221) (lf 7527082316872943042590) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 135249326424076) (lf 14564384921) (lf 14564384921))) (node (node (lf 5435940877) (lf 3326251) (lf 5435940877) (lf 5435940877)) (node (lf 103915728511117) (lf 878307492533633076) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 7379517379178834346028) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 107762072190996) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 118207768879239) (lf 3359067) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638464533) (lf 7379409281792660979736) (lf 31339638464533) (lf 31339638464533)) (node (lf 15772262603) (lf 8265105220901695832128) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 17181376568) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 4630618117) (lf 16443662517) (lf 1098979475960266808) (lf 4630618117)) (node (lf 1466531) (lf 1008889885857701912) (lf 1466531) (lf 1466531)) (node (lf 101717107974313) (lf 6715425576528734748700) (lf 101717107974313) (lf 101717107974313)) (node (lf 1098997070428668052) (lf 882802293115224072) (lf 1098997070428668052) (lf 1098997070428668052))) (node (node (lf 80396297311661228071944203) (lf 3326217) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104984289447) (lf 878297596123529256) (lf 128104984289447) (lf 128104984289447)) (node (lf 12819292319) (lf 8265060166213724373022) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955020955674) (lf 81373390077966) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (node (lf 11142328842320922066958) (lf 1008906378532118582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 40136939708425) (lf 7527082325669036064814) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 135249997512726) (lf 1925351) (lf 1925351))) (node (node (lf 48929945346069) (lf 3260771) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 7527046284777389129752) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886871693) (lf 140747891392526) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 127557308317776) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1006706695) (lf 7986913337) (lf 1044953872617767000) (lf 1006706695)) (node (lf 125905692565637) (lf 819740898585133084) (lf 125905692565637) (lf 125905692565637)) (node (lf 499763) (lf 7896107269240841109532) (lf 499763) (lf 499763)) (node (lf 103367511432038389123694614) (lf 7674728314962298044424) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 5167751181) (lf 3277079) (lf 5167751181) (lf 5167751181)) (node (lf 8560118005452542083208) (lf 864785690750451747) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197728433) (lf 7379508369780556333096) (lf 141300197728433) (lf 141300197728433)) (node (lf 6241755165) (lf 135249460641806) (lf 6241755165) (lf 6241755165))) (node (node (lf 10537312403) (lf 3522881) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715618958) (lf 918844280247222339) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57730333745161) (lf 8265060175009817395246) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 135250937036836) (lf 7315693637) (lf 7315693637))) (node (node (lf 119309428007063) (lf 3482023) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 65424767508503) (lf 65424767508503)) (node (lf 7449747471) (lf 15570526312) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 130857722298476) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13355835527) (lf 1711431637323710524) (lf 1153056756886061112) (lf 13355835527)) (node (lf 100617059377319) (lf 756691603313459230) (lf 100617059377319) (lf 100617059377319)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 9076770979996205891734) (lf 1152999579327774732) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 2080497675) (lf 3490079) (lf 2080497675) (lf 2080497675)) (node (lf 59926403964965) (lf 819750800632234030) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 8265060171711282511912) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1062946278613024782) (lf 1843423) (lf 1843423))) (node (node (lf 47830836387863) (lf 3457357) (lf 47830836387863) (lf 47830836387863)) (node (lf 7717953587) (lf 6198808653873847435288) (lf 7717953587) (lf 7717953587)) (node (lf 128107132035269) (lf 8265105214304626065460) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 14496956504) (lf 7449944167) (lf 7449944167))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 135801968418983) (lf 6420178592157042720796) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 6789032397843495747592) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936169) (lf 8560118002699601379364) (lf 17248936169) (lf 17248936169))))) (node (node (node (node (lf 1335435) (lf 1153052362061512880) (lf 9076626837863919976486) (lf 1335435)) (node (lf 999886538786652302) (lf 819738699561877528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 3825655833) (lf 7084324429206577840156) (lf 3825655833) (lf 3825655833)) (node (lf 16443482329) (lf 17180983304) (lf 16443482329) (lf 16443482329))) (node (node (lf 110511187370117) (lf 3260675) (lf 1153051260938453072) (lf 110511187370117)) (node (lf 31338833158153) (lf 900827138461597726) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564735) (lf 7379517371482252951582) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 891809492638416908) (lf 15101272265) (lf 15101272265))) (node (node (lf 1225023080049508360) (lf 3457325) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 130303739076749) (lf 918841538447507508) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 7379562415175108132908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005191888) (lf 135249863294996) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 100615985488007) (lf 3539291) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 6420223625954293252120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 127556503011396) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 9463472261) (lf 7986896983) (lf 972885283463430212) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 878288799225069596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101717107875993) (lf 7896017197248293535772) (lf 101717107875993) (lf 101717107875993)) (node (lf 48934106587207) (lf 1044931879700856840) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 11476787339) (lf 3408145) (lf 11476787339) (lf 11476787339)) (node (lf 101716705222821) (lf 878307491728326696) (lf 101716705222821) (lf 101716705222821)) (node (lf 1564831) (lf 6715389554328785485864) (lf 1564831) (lf 1564831)) (node (lf 1810587) (lf 90169483231246) (lf 1810587) (lf 1810587))) (node (node (lf 15944596496389) (lf 3522871) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524510351) (lf 900827140743299136) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745223) (lf 7379517380278345973806) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 9076626829067826954262) (lf 1990891) (lf 1990891))) (node (node (lf 48929945329673) (lf 3211625) (lf 48929945329673) (lf 48929945329673)) (node (lf 134702859460757) (lf 6715398552731947221016) (lf 134702859460757) (lf 134702859460757)) (node (lf 121509793800333) (lf 11007123492) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 135253889826896) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1543626759) (lf 7852597337) (lf 140753059053672) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 878307490923020316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516139) (lf 8265105201110486532124) (lf 516139) (lf 516139)) (node (lf 122610110881991) (lf 7674737322161552801800) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 112710479093899) (lf 3473689) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485291) (lf 900814494413422636) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151800) (lf 7084369471799921393704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 6789140487533087719438) (lf 15101304989) (lf 15101304989))) (node (node (lf 10537345173) (lf 3227973) (lf 10537345173) (lf 10537345173)) (node (lf 11879702701) (lf 963880284506996808) (lf 11879702701) (lf 11879702701)) (node (lf 99135754527527676485861384) (lf 7527091336166825705524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 108862791794726) (lf 6778560549) (lf 6778560549))) (node (node (lf 828746454143238280) (lf 3424633) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407855638) (lf 7379562404179991855128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12322920488879407054862) (lf 16509747227) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1648378493627318318) (lf 135255903092846) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 7305658333200028598407) (lf 17248936159) (lf 1153030369411907652) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 878296495940796446) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 90169349013516) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 385039) (lf 3227941) (lf 385039) (lf 385039)) (node (lf 11068532865973856059428) (lf 918829986595848227) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 11953940559313576148996) (lf 7084333445201925619756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1826975) (lf 8781478919489890746382) (lf 1826975) (lf 1826975))) (node (node (lf 47830836371475) (lf 3408207) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282405043) (lf 6715317487938654404632) (lf 12282405043) (lf 12282405043)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 16376004724) (lf 7449927751) (lf 7449927751))) (node (node (lf 10478164998020038606868) (lf 112163272884259) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7010591510958326464662) (lf 7379409283991684235292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159329734856) (lf 1152999579059339272) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248936113) (lf 1153030367264423972) (lf 17248936113) (lf 17248936113)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17248919761) (lf 936845490657034278) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 711652308504789016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9076653868811560468630) (lf 6420223628153316507676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761491) (lf 11812274184) (lf 1761491) (lf 1761491))) (node (node (lf 1677795333) (lf 140753998954686) (lf 1153049061109858372) (lf 1677795333)) (node (lf 8486322024707362447522) (lf 810734798842003486) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 499765) (lf 7379481342685233922078) (lf 499765) (lf 499765)) (node (lf 5973401625) (lf 108861046964236) (lf 5973401625) (lf 5973401625))) (node (node (lf 783713206178758790) (lf 3211559) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390292621) (lf 1008901980485607470) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369576645) (lf 6715425585324827770924) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401457348696) (lf 7969930266636251168782) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87421443301523) (lf 3277139) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308920467) (lf 8264843990133075312664) (lf 16308920467) (lf 16308920467)) (node (lf 8560226109437932765320) (lf 8265060179407863906358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 114361557975096) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1089541) (lf 16577880275) (lf 882806693846089784) (lf 1089541)) (node (lf 303139) (lf 918823944382414872) (lf 303139) (lf 303139)) (node (lf 3825639465) (lf 6641611578635998052380) (lf 3825639465) (lf 3825639465)) (node (lf 16443482309) (lf 1153011673687425032) (lf 16443482309) (lf 16443482309))) (node (node (lf 900812293645844612) (lf 3482023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 10920940896786378424328) (lf 963859941058854942) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4228309023) (lf 7527136360068471586846) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 1071953477733564428) (lf 778333) (lf 778333))) (node (node (lf 5570207763) (lf 3506479) (lf 5570207763) (lf 5570207763)) (node (lf 8707709974640019669132) (lf 1008905279020490804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035937878814244998) (lf 8265042159511796252716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214430691536) (lf 11812388886) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7896026205551489900690) (lf 3473761) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702591025331) (lf 7527028270378879615000) (lf 134702591025331) (lf 134702591025331)) (node (lf 59928551661581) (lf 10403020812) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 118760544075846) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 11074117765) (lf 16577880247) (lf 972891880533196880) (lf 11074117765)) (node (lf 95119098552453) (lf 783715955829489692) (lf 95119098552453) (lf 95119098552453)) (node (lf 7084382990303170461848) (lf 7896026204447548293148) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 47834326425623) (lf 7305739390291907379208) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1946263563) (lf 3391763) (lf 1946263563) (lf 1946263563)) (node (lf 101716705222793) (lf 963862690173468712) (lf 101716705222793) (lf 101716705222793)) (node (lf 175926223028284) (lf 8264916056523206393896) (lf 175926223028284) (lf 175926223028284)) (node (lf 1663131) (lf 108861181181966) (lf 1663131) (lf 1663131))) (node (node (lf 10182836929063844724740) (lf 3506491) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 96218744414351) (lf 963875884313002048) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120437257) (lf 7527136368864564609070) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 108862657576996) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10330573028832560988168) (lf 3244397) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9002839869819446395028) (lf 8264925054926368129048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707800064226900869260) (lf 12349300792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 134154915053656) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4765048839) (lf 1693418338862694456) (lf 1153030368606601272) (lf 4765048839)) (node (lf 30239724199943) (lf 963859940924637212) (lf 30239724199943) (lf 30239724199943)) (node (lf 1548467) (lf 7084306415907579953182) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 8560226073697495678984) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 112711552966797) (lf 3473693) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234443) (lf 963864889196724268) (lf 11611234443) (lf 11611234443)) (node (lf 565315) (lf 7527136365566029725736) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 1153012773601722382) (lf 6510338135) (lf 6510338135))) (node (node (lf 10537312389) (lf 3211591) (lf 10537312389) (lf 10537312389)) (node (lf 11879686313) (lf 1008918473160097827) (lf 11879686313) (lf 11879686313)) (node (lf 119311039013063) (lf 7896071253637961613364) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 134151559610406) (lf 16443613413) (lf 16443613413))) (node (node (lf 972878684850651272) (lf 3375485) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802102669491) (lf 7896107267041817853976) (lf 135802102669491) (lf 135802102669491)) (node (lf 663629) (lf 101166882185272) (lf 663629) (lf 663629)) (node (lf 1958063) (lf 6789149506826970382372) (lf 1958063) (lf 1958063))))) (node (node (node (node (lf 1335429) (lf 17248886961) (lf 140749300875302) (lf 1335429)) (node (lf 1302559) (lf 774702703288090648) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 7379454319987958022172) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134419) (lf 114358336749576) (lf 14430134419) (lf 14430134419))) (node (node (lf 4899282953) (lf 2105537) (lf 1153040265150922822) (lf 4899282953)) (node (lf 1384489) (lf 878301993499017246) (lf 1384489) (lf 1384489)) (node (lf 12953559221) (lf 6715425577628246376478) (lf 12953559221) (lf 12953559221)) (node (lf 5973286937) (lf 129751768203276) (lf 5973286937) (lf 5973286937))) (node (node (lf 95668115988614) (lf 3457321) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915728511141) (lf 864790088797028387) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840311429) (lf 7896017206044386557996) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179345) (lf 1153049057485979662) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 100615985504407) (lf 3424599) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 6641539518842936737816) (lf 31339638579221) (lf 31339638579221)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 130854232637496) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 4630585349) (lf 958579) (lf 1044936280431722552) (lf 4630585349)) (node (lf 1351843) (lf 963859940656201752) (lf 1351843) (lf 1351843)) (node (lf 4362543129) (lf 7527055294175667142684) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269854691524) (lf 8560036922513145774088) (lf 1098999269854691524) (lf 1098999269854691524))) (node (node (lf 1138699) (lf 3178761) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 774711505823563816) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575583) (lf 7896107270340352737310) (lf 12953575583) (lf 12953575583)) (node (lf 778323) (lf 9002893890470824935436) (lf 778323) (lf 778323))) (node (node (lf 12013723795) (lf 3391797) (lf 12013723795) (lf 12013723795)) (node (lf 61026049777679) (lf 918834390481076278) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 6715425586424339398702) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 118757322850326) (lf 1990885) (lf 1990885))) (node (node (lf 1253401) (lf 3162467) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 6715389545532692463640) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724082885) (lf 10403037198) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 135253218738246) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221798021) (lf 1112522164304265398) (lf 1098992670099800144) (lf 13221798021)) (node (lf 125905424130181) (lf 810733699330375708) (lf 125905424130181) (lf 125905424130181)) (node (lf 864792845495894168) (lf 7896071240443822080028) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038939215151126) (lf 9002839845076273135624) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1946263557) (lf 3326229) (lf 1946263557) (lf 1946263557)) (node (lf 6789194545579406164104) (lf 878297596391964716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744817) (lf 7895990182247599030312) (lf 141300197744817) (lf 141300197744817)) (node (lf 794717) (lf 129751902421006) (lf 794717) (lf 794717))) (node (node (lf 99516071190675) (lf 3440961) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 1008911880586788928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57730333810761) (lf 7896107279136445759534) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 129753378816036) (lf 7047258181) (lf 7047258181))) (node (node (lf 119307280507029) (lf 3244399) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772796967) (lf 7527082313574408159256) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449747531) (lf 13959913552) (lf 7449747531) (lf 7449747531)) (node (lf 15906676909) (lf 134155988795496) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 13355786375) (lf 208914994790460) (lf 9076734934150581715000) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 1008892084880957468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564843) (lf 8264898036627138740254) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 78074720927756) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 918828892453707914) (lf 3408159) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15771984011) (lf 1008900880973979692) (lf 15771984011) (lf 15771984011)) (node (lf 1614019) (lf 7896107275837910876200) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 936845489046421518) (lf 6376054815) (lf 6376054815))) (node (node (lf 1237015) (lf 3490121) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1008923975214694486) (lf 1466419) (lf 1466419)) (node (lf 119310502125705) (lf 8265042163909842763828) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 13154779204) (lf 16443547813) (lf 16443547813))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 8265105198911463276568) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448841) (lf 140750776483867) (lf 5436448841) (lf 5436448841)) (node (lf 17248936173) (lf 828759099465728036) (lf 17248936173) (lf 17248936173))))) (node (node (node (node (lf 1335431) (lf 1153052362330144944) (lf 8707691956389057855526) (lf 1335431)) (node (lf 10551960982613777399822) (lf 810731500307120152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543159) (lf 6420241642551826022428) (lf 4362543159) (lf 4362543159)) (node (lf 16443400389) (lf 130851011411976) (lf 16443400389) (lf 16443400389))) (node (node (lf 110511187370119) (lf 3187075) (lf 9076770976141740277840) (lf 110511187370119)) (node (lf 31338833174537) (lf 878307491057238046) (lf 31338833174537) (lf 31338833174537)) (node (lf 12685058205) (lf 7896017198347805163550) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509769) (lf 17181016076) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 5435940873) (lf 3375405) (lf 5435940873) (lf 5435940873)) (node (lf 130304007577741) (lf 900818892459933748) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839069255) (lf 7527091331768779194412) (lf 5839069255) (lf 5839069255)) (node (lf 141302345474265) (lf 118757188632596) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 118209782161559) (lf 3391835) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864357) (lf 7526983234382605828120) (lf 64325255864357) (lf 64325255864357)) (node (lf 13758980235) (lf 7896125307828606435400) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 2483200005) (lf 16443547829) (lf 1107986675215024184) (lf 2483200005)) (node (lf 1351717) (lf 1008913529116033048) (lf 1351717) (lf 1351717)) (node (lf 101717107974297) (lf 7084360458003596869660) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269451923604) (lf 891809492369981448) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 9597722763) (lf 3358987) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 810740302842593320) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564855) (lf 8265105202209998159902) (lf 1564855) (lf 1564855)) (node (lf 1827037) (lf 6789068429939049660430) (lf 1827037) (lf 1827037))) (node (node (lf 15944596496403) (lf 3408183) (lf 15944596496403) (lf 15944596496403)) (node (lf 11142328850567594852366) (lf 1008913531129298998) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933703852103) (lf 7896017207143898185774) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 17181098006) (lf 1990887) (lf 1990887))) (node (node (lf 31337759301641) (lf 3309923) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702591025317) (lf 7895981166252251250712) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510062301381) (lf 9932333076) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458493610) (lf 129756331606096) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1543577607) (lf 7986815065) (lf 1108004267401068632) (lf 1543577607)) (node (lf 125906229436549) (lf 878301993364799516) (lf 125906229436549) (lf 125906229436549)) (node (lf 499755) (lf 8265042150715703230492) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 7969876220142187741192) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 42333143932933) (lf 3375385) (lf 42333143932933) (lf 42333143932933)) (node (lf 8560118009301034123400) (lf 864785697394393132) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197695665) (lf 7527082322370501181480) (lf 141300197695665) (lf 141300197695665)) (node (lf 761885) (lf 17181032462) (lf 761885) (lf 761885))) (node (node (lf 12147925139) (lf 3547567) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959233624260750) (lf 918844288233209928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 99135754527527676485877828) (lf 8265105211006091182126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 17181212708) (lf 7315693605) (lf 7315693605))) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 30239992635415) (lf 7379517368183718068248) (lf 30239992635415) (lf 30239992635415)) (node (lf 7449665551) (lf 15838961772) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 134156257230956) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11208417415) (lf 17249001711) (lf 7674737355146901635140) (lf 11208417415)) (node (lf 96218610196615) (lf 878294296917508126) (lf 96218610196615) (lf 96218610196615)) (node (lf 855787295240175770) (lf 7084324430306089467934) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061472918) (lf 81373255860236) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 3154239499) (lf 3522847) (lf 3154239499) (lf 3154239499)) (node (lf 59926403964941) (lf 878301994572759086) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613893) (lf 8265105207707556298792) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 140749300678670) (lf 15101321375) (lf 15101321375))) (node (node (lf 47830433718279) (lf 3490125) (lf 47830433718279) (lf 47830433718279)) (node (lf 3691405331) (lf 6346382606463792283672) (lf 3691405331) (lf 3691405331)) (node (lf 119310502109321) (lf 7379562420672666271798) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815079) (lf 15570698344) (lf 7986815079) (lf 7986815079))) (node (node (lf 1269899) (lf 89620398759960) (lf 1269899) (lf 1269899)) (node (lf 135801968418967) (lf 6641539521041959993372) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027432137) (lf 78074452492296) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 1153022670682914852) (lf 16040927441) (lf 16040927441))))) (node (node (node (node (lf 1597579) (lf 1153051262549885104) (lf 1153022670817132582) (lf 1597579)) (node (lf 999903581552459926) (lf 864780748853870616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953542185) (lf 7379472334386467536924) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832836757) (lf 6125057697579801018376) (lf 14832836757) (lf 14832836757))) (node (node (lf 110512261111941) (lf 3293443) (lf 1153049062452035672) (lf 110512261111941)) (node (lf 57728185999397) (lf 918821190502735902) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592311) (lf 7527091324072197799966) (lf 4362592311) (lf 4362592311)) (node (lf 15101272217) (lf 936845488912203788) (lf 15101272217) (lf 15101272217))) (node (node (lf 149538950201356) (lf 3506477) (lf 149538950201356) (lf 149538950201356)) (node (lf 6936768500368374268044) (lf 963869287243235380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127008023060679) (lf 7527136367765052981292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 17181081620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 118208171532423) (lf 3318163) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 6641584554839210524696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 59928551710733) (lf 10402988040) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 134153572876356) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 10000343173) (lf 7986798679) (lf 140750643134532) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 756694358065217564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288703145) (lf 8264952078723155656732) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426915254343) (lf 1062946278210371592) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 13624270987) (lf 3440913) (lf 13624270987) (lf 13624270987)) (node (lf 97318121808009) (lf 900812295390167080) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581121) (lf 7084324435803647606824) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 91268994875406) (lf 1827027) (lf 1827027))) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015240155303) (lf 918839882200645667) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933166964745) (lf 7527091332868290822190) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 1153040261929697302) (lf 1925315) (lf 1925315))) (node (node (lf 48932092846101) (lf 3228009) (lf 48932092846101) (lf 48932092846101)) (node (lf 134702322458773) (lf 7084333434206809341976) (lf 134702322458773) (lf 134702322458773)) (node (lf 130305886822541) (lf 11141341222) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 17181573200) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 2617368583) (lf 7852597305) (lf 1153029269094957112) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 900809546141335580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516123) (lf 6346436652957855711262) (lf 516123) (lf 516123)) (node (lf 122610110881943) (lf 7969885227341442498568) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 112711552835723) (lf 3490073) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468875) (lf 900827139401121836) (lf 3154468875) (lf 3154468875)) (node (lf 1153027620231151792) (lf 7379517376979811090472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1810637) (lf 8560027918612425900046) (lf 1810637) (lf 1810637))) (node (node (lf 99516071190661) (lf 3260741) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783081) (lf 1008916274136809539) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912455614661) (lf 7896026217641687826484) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 114360350015526) (lf 15906709733) (lf 15906709733))) (node (node (lf 972861642219094152) (lf 3449251) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104703966975552176150) (lf 7527136356769936703512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12322920488879407022094) (lf 16510050422) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1958123) (lf 17181818990) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1122313) (lf 17248936127) (lf 7969930296323065118788) (lf 1122313)) (node (lf 100617059360903) (lf 783715955963707422) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575901) (lf 8264916051025648255006) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 91268860657676) (lf 6510288983) (lf 6510288983))) (node (node (lf 3154239495) (lf 3260709) (lf 3154239495) (lf 3154239495)) (node (lf 11068532857727317475340) (lf 963865988708352046) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 11953940561512599404548) (lf 7379481350381815316524) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 1153022669206519822) (lf 1843297) (lf 1843297))) (node (node (lf 47830836371463) (lf 3440975) (lf 47830836371463) (lf 47830836371463)) (node (lf 12148170899) (lf 7084252369413516525592) (lf 12148170899) (lf 12148170899)) (node (lf 128107132035209) (lf 7527172402059630149686) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 16510222454) (lf 7449927719) (lf 7449927719))) (node (node (lf 10478164998020038606860) (lf 734172511369134104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651925158) (lf 7526983236581629083676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 81372987424776) (lf 1728595) (lf 1728595)) (node (lf 16040730801) (lf 8560262117887677497380) (lf 16040730801) (lf 16040730801)))))) (node (node (node (node (node (lf 1106053) (lf 17248919729) (lf 972874287676063782) (lf 1106053)) (node (lf 990895282651873428) (lf 878288798956634136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1515577) (lf 6641584557038233780252) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 101164197019656) (lf 1990867) (lf 1990867))) (node (node (lf 2751537157) (lf 140753462083774) (lf 7969930297422576746566) (lf 2751537157)) (node (lf 8486285992611741450374) (lf 878300893987373086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094009373) (lf 7527055295275178770462) (lf 4094009373) (lf 4094009373)) (node (lf 6510288969) (lf 114358605185036) (lf 6510288969) (lf 6510288969))) (node (node (lf 86871016292486) (lf 3309863) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304007577771) (lf 1008913530592428078) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495621) (lf 7084360466799689891884) (lf 13490495621) (lf 13490495621)) (node (lf 1585320401457348688) (lf 8560226076996030562318) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 100615582834835) (lf 3342675) (lf 100615582834835) (lf 100615582834835)) (node (lf 8929043885775664726162) (lf 6198817661073102192664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8560262138234951729288) (lf 8265105215404137693238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 118759604551736) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 872488965) (lf 16577880243) (lf 891813893100847160) (lf 872488965)) (node (lf 319523) (lf 918817891968114712) (lf 319523) (lf 319523)) (node (lf 3825639449) (lf 6715398554930970476572) (lf 3825639449) (lf 3825639449)) (node (lf 14832672917) (lf 792724803009429512) (lf 14832672917) (lf 14832672917))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 963857187447791646) (lf 97318121824421) (lf 97318121824421)) (node (lf 4228243487) (lf 7896071241543333707806) (lf 4228243487) (lf 4228243487)) (node (lf 761939) (lf 1098975075497836556) (lf 761939) (lf 761939))) (node (node (lf 82814444134824463330082835) (lf 3522863) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488437388) (lf 1008913530995081268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 101165136543766) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7896026202252887867526) (lf 3490145) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 8264898033328603856920) (lf 99517816152213) (lf 99517816152213)) (node (lf 100344237589254090412032012) (lf 882790748511567884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 127556637229126) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221601413) (lf 16577781975) (lf 1044949474571255888) (lf 13221601413)) (node (lf 125905692598437) (lf 783712101566103580) (lf 125905692598437) (lf 125905692598437)) (node (lf 864792845495992488) (lf 8264961085922410414108) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426780905495) (lf 7674674271766769500168) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 3020005387) (lf 3178773) (lf 3020005387) (lf 3020005387)) (node (lf 128105521225897) (lf 1008898686447255592) (lf 128105521225897) (lf 128105521225897)) (node (lf 175926223028280) (lf 6715398561528040243240) (lf 175926223028280) (lf 175926223028280)) (node (lf 999920077649821850) (lf 114358739402766) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 10182836931262867980292) (lf 3350935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 131403384971407) (lf 963875879145463872) (lf 131403384971407) (lf 131403384971407)) (node (lf 57730333745221) (lf 7896071250339426730030) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069))) (node (node (lf 10330573028832560971784) (lf 3342701) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9002857884217955877012) (lf 6715425574329711493144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854109071898132620) (lf 13153894427) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 135254426697816) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 9597689991) (lf 1693418338057388088) (lf 7969930289725995352120) (lf 9597689991)) (node (lf 56628540203047) (lf 963856087936163868) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548459) (lf 7379454321087469649950) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 8560262102494514708488) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 774704907278172292) (lf 3490077) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772000427) (lf 963864884029186092) (lf 15772000427) (lf 15772000427)) (node (lf 581699) (lf 7896071247040891846696) (lf 581699) (lf 581699)) (node (lf 794719) (lf 828759097989333006) (lf 794719) (lf 794719))) (node (node (lf 12147990677) (lf 3260743) (lf 12147990677) (lf 12147990677)) (node (lf 12953460909) (lf 1008918477656555596) (lf 12953460909) (lf 12953460909)) (node (lf 128107132035271) (lf 8265006135112823734324) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 135251071254566) (lf 15906676933) (lf 15906676933))) (node (node (lf 237595) (lf 3391869) (lf 237595) (lf 237595)) (node (lf 105015777091751) (lf 8265042148516679974936) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 127555161251944) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 7969741127546529169444) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 1597573) (lf 15638077617) (lf 7305739406784581795878) (lf 1597573)) (node (lf 10551816850382935736334) (lf 783715955561054232) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3825655861) (lf 7527028272577902870556) (lf 3825655861) (lf 3825655861)) (node (lf 14564352197) (lf 118756383326216) (lf 14564352197) (lf 14564352197))) (node (node (lf 40134926082057) (lf 17248821441) (lf 1153049061244076102) (lf 40134926082057)) (node (lf 31338833174565) (lf 864777994168983582) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559213) (lf 7084360459103108497438) (lf 12953559213) (lf 12953559213)) (node (lf 15101272279) (lf 130851279847436) (lf 15101272279) (lf 15101272279))) (node (node (lf 783713206178758790) (lf 3506473) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390243469) (lf 864790095440904244) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369543813) (lf 8264952087519248678956) (lf 15369543813) (lf 15369543813)) (node (lf 141302345490649) (lf 11812372500) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 118208171548823) (lf 3473751) (lf 118208171548823) (lf 118208171548823)) (node (lf 29140480991253) (lf 6715326495137909162008) (lf 29140480991253) (lf 29140480991253)) (node (lf 630859) (lf 7896125303430559924288) (lf 630859) (lf 630859)) (node (lf 16040911015) (lf 134152767569976) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1409392645) (lf 958565) (lf 1062950678941237304) (lf 1409392645)) (node (lf 1368227) (lf 963853888912908312) (lf 1368227) (lf 1368227)) (node (lf 3825541145) (lf 7895990175650529263644) (lf 3825541145) (lf 3825541145)) (node (lf 990910679371776148) (lf 1153012773199069192) (lf 990910679371776148) (lf 990910679371776148))) (node (node (lf 1006739467) (lf 3211529) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222823) (lf 878296496611885096) (lf 101716705222823) (lf 101716705222823)) (node (lf 1581247) (lf 8265042151815214858270) (lf 1581247) (lf 1581247)) (node (lf 778315) (lf 1153029266142167052) (lf 778315) (lf 778315))) (node (node (lf 14161207443) (lf 3424565) (lf 14161207443) (lf 14161207443)) (node (lf 11142112669538808283150) (lf 963870381587218467) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166964805) (lf 7084360467899201519662) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 127553416003606) (lf 1876163) (lf 1876163))) (node (node (lf 13745439023113) (lf 3195235) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 7084324427007554584600) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724082829) (lf 96767426281486) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 17181491270) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 7231862348606289805445) (lf 7986913385) (lf 1107999869354557520) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 878300893853155356) (lf 99517413499013) (lf 99517413499013)) (node (lf 864792845361676440) (lf 8265006121918684200988) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103367511405016791359471638) (lf 1153022668803866632) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 3020136461) (lf 3162391) (lf 3020136461) (lf 3020136461)) (node (lf 8560118009301034123428) (lf 810742501865848876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115557171377) (lf 8264925063722461151272) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321693) (lf 130851414065166) (lf 6510321693) (lf 6510321693))) (node (node (lf 10268876947) (lf 3473729) (lf 10268876947) (lf 10268876947)) (node (lf 8781442908838841073806) (lf 1008911876090257472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933703852041) (lf 8265042160611307880494) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 130852890460196) (lf 7047258149) (lf 7047258149))) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772698647) (lf 7896017195049270280216) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449747527) (lf 14496235547) (lf 7449747527) (lf 7449747527)) (node (lf 15906480301) (lf 135255500439656) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 10134610055) (lf 208914994659388) (lf 1153035866164822072) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 1008913529384468508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564827) (lf 6420241643651337650206) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 6789041407241773760524) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 918828892453707908) (lf 3440927) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8633859947400709554314) (lf 1008913530458210348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 8265042157312772997160) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 972874286065451022) (lf 778271) (lf 778271))) (node (node (lf 47830433718291) (lf 3375437) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 1008923970718318659) (lf 3691421747) (lf 3691421747)) (node (lf 128106595147913) (lf 7896125296833490157620) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 13288996934) (lf 15369543845) (lf 15369543845))) (node (node (lf 1286299) (lf 3506557) (lf 1286299) (lf 1286299)) (node (lf 135802102669479) (lf 6198817663272125448220) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223437) (lf 76974940848136) (lf 6510223437) (lf 6510223437)) (node (lf 16040960209) (lf 1098975077108449316) (lf 16040960209) (lf 16040960209))))) (node (node (node (node (lf 1597575) (lf 1071986469257216176) (lf 8781478932684030279718) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 819738698689306648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 6641602571436743295004) (lf 31339772715033) (lf 31339772715033)) (node (lf 14161584277) (lf 134149546344456) (lf 14161584277) (lf 14161584277))) (node (node (lf 110512261111943) (lf 3195139) (lf 1153040265822011472) (lf 110512261111943)) (node (lf 57728185999399) (lf 900809546275553310) (lf 57728185999399) (lf 57728185999399)) (node (lf 12684992669) (lf 8264952079822667284510) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509721) (lf 828759097855115276) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 5435924489) (lf 3391789) (lf 5435924489) (lf 5435924489)) (node (lf 103915460010125) (lf 918833285130780707) (lf 103915460010125) (lf 103915460010125)) (node (lf 6912925767) (lf 7896026213243641315372) (lf 6912925767) (lf 6912925767)) (node (lf 141302345474257) (lf 127553281785876) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 100615985488019) (lf 3440987) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325255864341) (lf 7895918115857467949080) (lf 64325255864341) (lf 64325255864341)) (node (lf 15772246155) (lf 8265060189303468556360) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 114362363281476) (lf 1908841) (lf 1908841)))) (node (node (node (lf 4630683653) (lf 134706416615604) (lf 140749837828152) (lf 4630683653)) (node (lf 29140078370853) (lf 734173611149213724) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288719529) (lf 7379508363183486566428) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098999269854576788) (lf 936845488643768328) (lf 1098999269854576788) (lf 1098999269854576788))) (node (node (lf 11476770955) (lf 3522827) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160359) (lf 819747502097350696) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819226783) (lf 6420241649148895789096) (lf 12819226783) (lf 12819226783)) (node (lf 1810643) (lf 1153002877996924942) (lf 1810643) (lf 1810643))) (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (node (lf 11142328850567594819598) (lf 900825489529700416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729796874311) (lf 8264952088618760306734) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 140749300744214) (lf 1892547) (lf 1892547))) (node (node (lf 48929945346057) (lf 3342691) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702591025301) (lf 8264916047727113371672) (lf 134702591025301) (lf 134702591025301)) (node (lf 130306155323589) (lf 10403086356) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 130855843250256) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2617319431) (lf 7986815033) (lf 140751985311832) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 864780749122306076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 499739) (lf 7896125283639350624284) (lf 499739) (lf 499739)) (node (lf 135804250415315) (lf 8560172030501967134728) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 42334217805837) (lf 3408153) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009301034107016) (lf 864785690951942188) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 869299194305118384) (lf 7896017203845363302440) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 6125057700878335901710) (lf 1843421) (lf 1843421))) (node (node (lf 86321931657349) (lf 3178821) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524526761) (lf 963880282359513160) (lf 97318524526761) (lf 97318524526761)) (node (lf 99135164195684672269221896) (lf 7084369478396991160372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 11812519974) (lf 7852564549) (lf 7852564549))) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (node (lf 93694038668630720082395158) (lf 7527091320773662916632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12322920488879407054918) (lf 16375513115) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449960495) (lf 135255768875116) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 13355901063) (lf 17249001695) (lf 7969885260326791331908) (lf 13355901063)) (node (lf 127005338443943) (lf 774708756708950046) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548349) (lf 7379472335485979164702) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 792714907673067532) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 3154370575) (lf 3178789) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 864786796906020910) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940561512800755778) (lf 6641611587432091074604) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1827031) (lf 7305739393590442262542) (lf 1827031) (lf 1827031))) (node (node (lf 47832447000599) (lf 3539277) (lf 47832447000599) (lf 47832447000599)) (node (lf 7717969971) (lf 6420169582758764707864) (lf 7717969971) (lf 7717969971)) (node (lf 128106595131529) (lf 7527136373262611120182) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 15839133804) (lf 7047274567) (lf 7047274567))) (node (node (lf 1286173) (lf 89620801413150) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 6715326497336932417564) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101206733) (lf 792711608869699592) (lf 15101206733) (lf 15101206733)) (node (lf 16040927409) (lf 8560172045895129923620) (lf 16040927409) (lf 16040927409))))) (node (node (node (node (lf 1335443) (lf 1990771) (lf 8560226090190170095654) (lf 1335443)) (node (lf 999903581552459918) (lf 864774695835664408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953542169) (lf 7527046286976412385308) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443449541) (lf 6789140484234552836104) (lf 16443449541) (lf 16443449541))) (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 918823944785068062) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592303) (lf 7896026205547059920926) (lf 4362592303) (lf 4362592303)) (node (lf 14564270233) (lf 972874285931233292) (lf 14564270233) (lf 14564270233))) (node (node (lf 149538950201352) (lf 3359023) (lf 149538950201352) (lf 149538950201352)) (node (lf 8707709976289488486564) (lf 963869282075697204) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118210990497927) (lf 7896071249239915102252) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564942040) (lf 9002893894868871446548) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 118209782210711) (lf 3375457) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593222676) (lf 6715371531134182948888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 59928820162629) (lf 96767426232328) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 135253084520516) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 11074084997) (lf 7986798647) (lf 936857585956028486) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 878294296783290396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288703129) (lf 7084369465202851627036) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 1071953477465128968) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 13624500363) (lf 3457297) (lf 13624500363) (lf 13624500363)) (node (lf 101716168319113) (lf 918826693899681832) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187619047702584) (lf 7379472340983537303592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 11812323342) (lf 1827019) (lf 1827019))) (node (node (lf 29138736029701) (lf 3391803) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318524477583) (lf 918839888039215168) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283))) (node (node (lf 48932092846089) (lf 3309929) (lf 48932092846089) (lf 48932092846089)) (node (lf 6936804533563976614036) (lf 7379481339386699038744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130306960629901) (lf 1441819) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693613) (lf 127557845188696) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 4764852231) (lf 7852466233) (lf 7674737348549831868472) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 900827138327379996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 417835) (lf 6420223629252828135454) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 8560181037701221892104) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 95118293049477) (lf 3375389) (lf 95118293049477) (lf 95118293049477)) (node (lf 7181033515) (lf 918828887084204067) (lf 7181033515) (lf 7181033515)) (node (lf 1153027620231119024) (lf 7527091329569755938856) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810589) (lf 792724803412082702) (lf 1810589) (lf 1810589))) (node (node (lf 10268876933) (lf 3293509) (lf 10268876933) (lf 10268876933)) (node (lf 11879702697) (lf 1008916280780783688) (lf 11879702697) (lf 11879702697)) (node (lf 119310502125765) (lf 8264961099116549947444) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 118758396592166) (lf 16443580645) (lf 16443580645))) (node (node (lf 972878684850667668) (lf 3539321) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93696104730989123407757334) (lf 7896071238244798824472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12322920488879004368910) (lf 2097179) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040943791) (lf 135256305746036) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1677795335) (lf 17248805055) (lf 8560226106682844512324) (lf 1677795335)) (node (lf 127005875364007) (lf 783713201077731358) (lf 127005875364007) (lf 127005875364007)) (node (lf 532541) (lf 6641611579735509680158) (lf 532541) (lf 532541)) (node (lf 53332287348761) (lf 11812306956) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 3154370575) (lf 3309861) (lf 3154370575) (lf 3154370575)) (node (lf 11068532865973856059404) (lf 963877534318641198) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13758963909) (lf 7527055302971760164908) (lf 13758963909) (lf 13758963909)) (node (lf 53332555800657) (lf 1153029266276384782) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 47832447049751) (lf 3457359) (lf 47832447049751) (lf 47832447049751)) (node (lf 16308936883) (lf 7379400274593406222360) (lf 16308936883) (lf 16308936883)) (node (lf 128107668906121) (lf 7896107283534492270646) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 2097328) (lf 7986798631) (lf 7986798631))) (node (node (lf 85837127663780156267462668) (lf 702645109250031640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653869361651925142) (lf 7895918118056491204636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7718232147) (lf 82472499068936) (lf 7718232147) (lf 7718232147)) (node (lf 17248919785) (lf 8781695104366632828964) (lf 17248919785) (lf 17248919785)))))) (node (node (node (node (node (lf 1138821) (lf 15906513073) (lf 1044931881714122790) (lf 1138821)) (node (lf 990895282651873420) (lf 756694357796782104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953558581) (lf 6715371533333206204444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728659) (lf 107761266884616) (lf 1728659) (lf 1728659))) (node (node (lf 2751668233) (lf 135255903944894) (lf 8560226107782356140102) (lf 2751668233)) (node (lf 8486322021408760414342) (lf 819744752982736926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 499757) (lf 7895990176750040891422) (lf 499757) (lf 499757)) (node (lf 53332287234073) (lf 118756651761676) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95667109314694) (lf 3326247) (lf 95667109314694) (lf 95667109314694)) (node (lf 95119232770189) (lf 819754099167117364) (lf 95119232770189) (lf 95119232770189)) (node (lf 15369609413) (lf 7379508371979579588652) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457315920) (lf 1153035863346249742) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 8560262142083443769480) (lf 7527172407557188288576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 127555697705016) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 1409359877) (lf 1108019665060905138) (lf 936849889374634040) (lf 1409359877)) (node (lf 352291) (lf 918841536568459288) (lf 352291) (lf 352291)) (node (lf 35737953443865) (lf 7084333436405832597532) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443482261) (lf 6789149491433807593480) (lf 16443482261) (lf 16443482261))) (node (node (lf 900812294652502150) (lf 3547567) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716168335525) (lf 963877533244899358) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575607) (lf 8265006123018195828766) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 140749300662284) (lf 761931) (lf 761931))) (node (node (lf 10134659219) (lf 3309875) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 864791194952532022) (lf 1433647) (lf 1433647)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 108861718052886) (lf 1892581) (lf 1892581))) (node (node (lf 7896026205551489900678) (lf 3514795) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702322573477) (lf 6420241640352802766872) (lf 134702322573477) (lf 134702322573477)) (node (lf 100344827939109294114947084) (lf 936833944040112140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 129755660517446) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11074183301) (lf 16577781943) (lf 1062963873080770640) (lf 11074183301)) (node (lf 99517145063557) (lf 878297595318222876) (lf 99517145063557) (lf 99517145063557)) (node (lf 864792845495992472) (lf 7379562406379015110684) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103367511432038939215151174) (lf 8560117987306438590472) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 24740957888523) (lf 3195157) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104984289417) (lf 1008913530189774888) (lf 128104984289417) (lf 128104984289417)) (node (lf 175926223011896) (lf 7084333443002902364200) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 118756785979406) (lf 1810525) (lf 1810525))) (node (node (lf 10182836931263069331460) (lf 3375425) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 131403384938639) (lf 963877535526600768) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933166948361) (lf 8265006131814288850990) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 118758262374436) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122774184073) (lf 3162479) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 7084360455804573614104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8707854107422429315212) (lf 13154607172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 17181638744) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 10134560903) (lf 1693417238545760312) (lf 8560226100085774745656) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 963877533110681628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548443) (lf 7527028273677414498334) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 1153040260990173192) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 918820095354028164) (lf 3522845) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452171) (lf 1008900880973791267) (lf 11745452171) (lf 11745452171)) (node (lf 614467) (lf 8265006128515753967656) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 882802293517877262) (lf 6510338079) (lf 6510338079))) (node (node (lf 12147925125) (lf 3342663) (lf 12147925125) (lf 12147925125)) (node (lf 12953460905) (lf 1008918473160097859) (lf 12953460905) (lf 12953460905)) (node (lf 114912455614601) (lf 7527172400960118521908) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 17181229094) (lf 15906676901) (lf 15906676901))) (node (node (lf 253979) (lf 3416479) (lf 253979) (lf 253979)) (node (lf 105015777091735) (lf 7896125281440327368728) (lf 105015777091735) (lf 105015777091735)) (node (lf 663625) (lf 1098979474550980664) (lf 663625) (lf 663625)) (node (lf 16040911023) (lf 8560036937906308562980) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 1138823) (lf 17248690353) (lf 7674674288259443916838) (lf 1138823)) (node (lf 10551960965571011592206) (lf 878297595049787416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558569) (lf 7895963154052764991516) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443449555) (lf 127552476479496) (lf 16443449555) (lf 16443449555))) (node (node (lf 79791760605869319544422404) (lf 17248821441) (lf 8560262142076933308496) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 864780749256523806) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559197) (lf 7379508364282998194206) (lf 12953559197) (lf 12953559197)) (node (lf 14564384969) (lf 134149814779916) (lf 14564384969) (lf 14564384969))) (node (node (lf 1006739465) (lf 3522857) (lf 1006739465) (lf 1006739465)) (node (lf 130304007577765) (lf 864790088998453300) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 7084369473998944649260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490641) (lf 101165002326036) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 100615582834823) (lf 3539287) (lf 100615582834823) (lf 100615582834823)) (node (lf 64324987412517) (lf 7084261376612771282968) (lf 64324987412517) (lf 64324987412517)) (node (lf 876619) (lf 8265060184905422045248) (lf 876619) (lf 876619)) (node (lf 16577781959) (lf 135252279214136) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 2483134469) (lf 958517) (lf 1071957878195994680) (lf 2483134469)) (node (lf 1400995) (lf 1008889885857439768) (lf 1400995) (lf 1400995)) (node (lf 106115288719541) (lf 8264925057125391384604) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854691476) (lf 828759097586679816) (lf 1098999269854691476) (lf 1098999269854691476))) (node (node (lf 2885787659) (lf 3293449) (lf 2885787659) (lf 2885787659)) (node (lf 97318121824393) (lf 783718705078321192) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819292335) (lf 7896125284738862252062) (lf 12819292335) (lf 12819292335)) (node (lf 680011) (lf 1153035863212032012) (lf 680011) (lf 680011))) (node (node (lf 7748434236364146507923) (lf 3473717) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11142328850567594852390) (lf 1008906383028650038) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 130851950936086) (lf 1876131) (lf 1876131))) (node (node (lf 31337759301653) (lf 3228003) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702859493557) (lf 7379472332187444281368) (lf 134702859493557) (lf 134702859493557)) (node (lf 112713566560397) (lf 140747018035214) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 118761215164496) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1105927) (lf 7986913369) (lf 140751448440912) (lf 1105927)) (node (lf 125906229502117) (lf 819744752848519196) (lf 125906229502117) (lf 125906229502117)) (node (lf 516157) (lf 7527172387765978988572) (lf 516157) (lf 516157)) (node (lf 103367511432038939215052822) (lf 7305793433487435923464) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 5167620109) (lf 3211543) (lf 5167620109) (lf 5167620109)) (node (lf 8560081976655523119240) (lf 819749701120606252) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197728441) (lf 7084360464600666636328) (lf 141300197728441) (lf 141300197728441)) (node (lf 761933) (lf 134149948997646) (lf 761933) (lf 761933))) (node (node (lf 99516339626131) (lf 3506497) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651726) (lf 1008913531800387648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729796874249) (lf 7896125293534955274286) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 134151425392676) (lf 7852630117) (lf 7852630117))) (node (node (lf 119307280507017) (lf 3342703) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424767508519) (lf 8264952076524132401176) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436399631) (lf 14496784472) (lf 5436399631) (lf 5436399631)) (node (lf 130307497500845) (lf 17181769832) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 11208351879) (lf 208914457788476) (lf 1153049060304551992) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 756694358199435294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1466539) (lf 6641602572536254922782) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 7674485122781442850828) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1171471) (lf 3473695) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 810743601377476654) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 7896125290236420390952) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 1044931880103510030) (lf 15101321431) (lf 15101321431))) (node (node (lf 30238650343447) (lf 3391821) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 5829873772398985314328) (lf 3557187603) (lf 3557187603)) (node (lf 119311039013061) (lf 8265060178308352278580) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 13960085584) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1302683) (lf 3539325) (lf 1302683) (lf 1302683)) (node (lf 135802102669463) (lf 6346391615862070296604) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510223433) (lf 792710509358055432) (lf 6510223433) (lf 6510223433)) (node (lf 16040960177) (lf 140749300858916) (lf 16040960177) (lf 16040960177))))) (node (node (node (node (lf 1204363) (lf 1153052362329948336) (lf 9002839861568947552294) (lf 1204363)) (node (lf 855771350710796430) (lf 819744752580083736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825655849) (lf 6715389547731715719196) (lf 3825655849) (lf 3825655849)) (node (lf 14832836805) (lf 135249057988616) (lf 14832836805) (lf 14832836805))) (node (node (lf 92919001325701) (lf 3219847) (lf 9076843033735778336848) (lf 92919001325701)) (node (lf 57727112241161) (lf 900806791725080606) (lf 57727112241161) (lf 57727112241161)) (node (lf 864795044384964764) (lf 7084369466302363254814) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 119311441666201) (lf 882802293383659532) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 149534520999944) (lf 3440941) (lf 149534520999944) (lf 149534520999944)) (node (lf 130304812884133) (lf 918833290969448500) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839052807) (lf 8264961094718503436332) (lf 5839052807) (lf 5839052807)) (node (lf 141302345441489) (lf 134150351650836) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 118208171532435) (lf 3473755) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 8264852997332330070040) (lf 64324987297813) (lf 64324987297813)) (node (lf 1053954476615417994) (lf 8265105225299742343240) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047028777) (lf 118760409858116) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 936856486444400708) (lf 4630814725)) (node (lf 55528894341157) (lf 711654507528044572) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288719513) (lf 7527082315773431414812) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 972874285662797832) (lf 1761367) (lf 1761367))) (node (node (lf 13624254603) (lf 3375377) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 864783498371137576) (lf 128104447402121) (lf 128104447402121)) (node (lf 1564847) (lf 6641602578033813061672) (lf 1564847) (lf 1564847)) (node (lf 1810635) (lf 82472901722126) (lf 1810635) (lf 1810635))) (node (node (lf 29139004465171) (lf 3506487) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524510375) (lf 900825483422752832) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 7231952421693516349462) (lf 1892515) (lf 1892515))) (node (node (lf 31337759285257) (lf 3178857) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460773) (lf 6641611576436974796824) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724033677) (lf 10403102742) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 134154378182736) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 4764803079) (lf 7986683961) (lf 1108013063494090856) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 864776894858919964) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516147) (lf 8265060165114212745244) (lf 516147) (lf 516147)) (node (lf 119311441748119) (lf 1153029265873731592) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 95118293049483) (lf 3424537) (lf 95118293049483) (lf 95118293049483)) (node (lf 1400875) (lf 878307491996762156) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545776) (lf 8264952085320225423400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305037) (lf 792723703900438542) (lf 15101305037) (lf 15101305037))) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 963880277192015939) (lf 106114751783085) (lf 106114751783085)) (node (lf 99135754527527676485877768) (lf 7379517383576880857140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 101166210285606) (lf 7852564517) (lf 7852564517))) (node (node (lf 119309428007049) (lf 3408249) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123407855654) (lf 8264961083723387158552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12322848423588385046542) (lf 16375832692) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449927727) (lf 17181802604) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 13356032135) (lf 17249001663) (lf 8560181070686570725444) (lf 13356032135)) (node (lf 100616656707719) (lf 774706001822973982) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362575925) (lf 7527046288075924013086) (lf 4362575925) (lf 4362575925)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753))) (node (node (lf 253967) (lf 3195173) (lf 253967) (lf 253967)) (node (lf 11068316684945203691532) (lf 878307492130979886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 97926681079912863791333380) (lf 6715398563727063498796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 7674674275065304383502) (lf 14967038111) (lf 14967038111))) (node (node (lf 30238650327059) (lf 3359055) (lf 30238650327059) (lf 30238650327059)) (node (lf 92487031301390908245950482) (lf 6641530511643681980440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 128107668971721) (lf 7896071254737473241142) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 15973351534) (lf 7047274535) (lf 7047274535))) (node (node (lf 10478020865789331144716) (lf 98966985793588) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135801968320663) (lf 7084261378811794538524) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206729) (lf 6789041405042750504968) (lf 15101206729) (lf 15101206729)) (node (lf 17248936145) (lf 9076680879959936892964) (lf 17248936145) (lf 17248936145))))) (node (node (node (node (lf 1597587) (lf 16577896691) (lf 8560262118987189125158) (lf 1597587)) (node (lf 8191210140077751713934) (lf 878307490654584856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543157) (lf 7895981168451274506268) (lf 4362543157) (lf 4362543157)) (node (lf 14564237461) (lf 7969732104954111623176) (lf 14564237461) (lf 14564237461))) (node (node (lf 756688309476966532) (lf 3350935) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 57728185999369) (lf 918821190502998046) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592287) (lf 8264961087021922041886) (lf 4362592287) (lf 4362592287)) (node (lf 123709622395033) (lf 1044931879969292300) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 149538950184968) (lf 3408175) (lf 149538950184968) (lf 149538950184968)) (node (lf 8707655931444491223180) (lf 1008905279020367907) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035945575462789314) (lf 8265006130714777223212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564942032) (lf 1153040261795479572) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 6715326495144419672198) (lf 3408225) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740197) (lf 7084306412609045069848) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535388872717) (lf 828747552714588168) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 17181474884) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 13221568645) (lf 7986667575) (lf 972886382975057990) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 774708756574732316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 101716973658265) (lf 7379517370382741323804) (lf 101716973658265) (lf 101716973658265)) (node (lf 65426915254295) (lf 1098975075229401096) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7453250302387237781643) (lf 3490065) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 918841537642201128) (lf 128105521160357) (lf 128105521160357)) (node (lf 1441187619047702584) (lf 7527046293573482151976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 101164599672846) (lf 1826971) (lf 1826971))) (node (node (lf 29139004465157) (lf 3440955) (lf 29139004465157) (lf 29139004465157)) (node (lf 131403519221927) (lf 918839882200670272) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852101) (lf 8264961095818015064110) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 11812503588) (lf 1990851) (lf 1990851))) (node (node (lf 10330428896601853558792) (lf 3342697) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857885867424759972) (lf 7527055291976643887128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854109071898132676) (lf 1441947) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 129756868477016) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 2617434119) (lf 7047159865) (lf 8560181064089500958776) (lf 2617434119)) (node (lf 1368103) (lf 918823944650850332) (lf 1368103) (lf 1368103)) (node (lf 11584834534455200006170) (lf 6641584558137745408030) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441649815) (lf 1153030365385375752) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 112710479093893) (lf 3391773) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 918828892922937388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1153027620096901296) (lf 8264961092519480180776) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14832738461) (lf 6789149494732342476814) (lf 14832738461) (lf 14832738461))) (node (node (lf 12147957909) (lf 3342661) (lf 12147957909) (lf 12147957909)) (node (lf 12953460911) (lf 963882476215304259) (lf 12953460911) (lf 12953460911)) (node (lf 128106595147973) (lf 7379562419573154644020) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 127554489745446) (lf 15638241477) (lf 15638241477))) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 8265006119719660945432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1712209) (lf 2097307) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 17181868148) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2751537159) (lf 140753999085790) (lf 8560262135479863541828) (lf 2751537159)) (node (lf 127005338427527) (lf 878297595452440606) (lf 127005338427527) (lf 127005338427527)) (node (lf 4094074925) (lf 6715398556030482104350) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 101164465455116) (lf 5973401673) (lf 5973401673))) (node (node (lf 96217938911371) (lf 3326245) (lf 96217938911371) (lf 96217938911371)) (node (lf 11068532865973856010252) (lf 1008901980485435427) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 125907840344261) (lf 7895990184446622285868) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 7674737325460087685134) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84022336846697872777953286) (lf 3490127) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 7526974227183351070744) (lf 12282388627) (lf 12282388627)) (node (lf 8560262142083443769540) (lf 8265042165009354391606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 107764488110136) (lf 6912794663) (lf 6912794663))) (node (node (lf 103914386137229) (lf 878287699444989976) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076626847213796245654) (lf 8264852999531353325596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151123) (lf 90169080578056) (lf 5839151123) (lf 5839151123)) (node (lf 15906709713) (lf 9076870031144286797860) (lf 15906709713) (lf 15906709713)))))))
set_option maxRecDepth 524288 in
private def p43560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8405c8102a39b12e410d51cb8b1a1b242d251c9831a1bdc10f40ed8df212e444240eb81d6001c07651c78bda046a86ac4b121a946d68da8702a38b1b6c27e85c0a3871bd44248882a38322041f68350a37f079c251816f042146f60f384a501fa084a835c49d20d546ee24387bf10dd46e623e86cb0dc646de38291b5898646ce4d289a7129d086e0f7821aa35f1bc48d751b185c20d5c1a751af911a464e2568884a24f1bac0f38171041e425e3259053a29a23b226fc35f10251376115803d0ed60ecc15e825a8153137c23084dc814f02a400280a6912f019c05348958006225c44a4f218f5e165a46bc0b70b5a03a2465c017016e069433286c48a4301d4290485786ae449a293c9db11ad148627686690f1e149a158d0512056215c82b410b821640a442a90528217217c429903280ff12dc443405180a6015402b8051009e01fc7618f271eda3d6419e822d23563e9408587911f5621547c082ad07d60a02085d1ab1f4a08b48c982891f020fdc42a8faa81031d3411d407f80a60154028804f09da01fc6db8eb71e423c8c19e87930216149c8b386f70962086a03fc11500aa0144027807f1ede3b147ad833d0f2646ac8b391931f620fdc7c188551f7101fe03f807d01020154028804f212e14843c988cb23260ac48d891ab235e3b22158c7932326232c19e82b1235f3b1c8d0c85f1d7d464e11691ae919713b4465509789da3d543c991a0856308b43c9833d1d9215941589193212d46c68b3879309da042c0ce8526a35f0ab41f58286a327464c14351ad89662202311c65d0a49184e30986230d8946ae116878705620a12152c2a506160da21a1c0b90686040a8d4c38108e5469e36d85c4a12f13b42b287850a49424e1bc83faa0d711f42615065a1264194833885320d5424e849908f10ae425a849c85f10aa424a8d2c1270349464e0c98ba08a43013c29091931eb914862768520a327013c8c98f5f09da469c293878f2349469e02791931ebe19a48d2c8531ec9468e2ad918ca343464c8c685271ee6158c3348f7110a63dea8cfc4eb0456012c010519d8c061b128cdc3a7076e11ca463c9e1118d46664db89c793be271a8cbc76d0096143a4aec99b12b923de4f088f6a32b207c42545218cbe158c29051938aca23fe3c2918c9197197c2b18524913f227c47f433b913e232a05fc1f3017d0cde19d833708e5464605d8104a31f13b4290518d89da148a8c1c78b0f260d2a8bbc4ed2305090e1218020914f23cc38288a7135123a68bb88e8a3171f4c1a751898bae461e45188eea30b0a243c68791110d460e3c98522a3031e44143517f845a0a228bec12b033d45ee093819e8be317c438d50b78db242da8bcc495040925de4bb917793e226728bac16302a200820aec14d02ba00828b9c2e1069d081636e8204a2e31b6c316516f8f1e45b62768526a2d7453c382516989da1e4c293514b83da452a8b3c22d0f260a228b2c48f09b5458e3018632a2c31b740ac8634a2bf22244458d8ea29307b48a4515d93e225da8adc14312b623264e688c89387274c4e15159900620143fe9044a2af27844ab51558f260a1a8a9c9c313a625628a8c99d130f27c44c3497d91be267a451c8a312f924564f38914a29f27944cf514d9142262a8a5c6df2293123c103514786b6135a8a2c95d133623f28a1c48d223942e636f90b8a28324b44ed88e0a27f255c4f089b8a27b07bc0f98104a17720b441587c10e4a42ec4e0513b905e120c436512586b6449289cc92d13b627a289bc2e1069544d689a885910b63e1289acf8710ba3ef2899cf8d1f86217c7e55131884608d47a0512fa16227b2896c0c10f6a4472895c0871c0544a64f2910ea24f123426a510f8902443a892c44109a9448e21e90bea243037c103511f845e08c4239511d85c20c8288dc851109e3e1288ccfc510ba3e3a88bc46506954456427884d1f79444e1488f50a223019405180070209443e369882f10d9436e24d90daa21b228c45e811aa217252446fc9e711bd442687384be917f253c08d88a5914a22fa883c4471ed1441612084910635440e080821c825b04b410d5101929224ae4f3892aa1ff13bc27886c4a1fb0db41cd50fb8b5a1b1287cc4870da642ba87bc39f21e143d609888290c5d43ce1bc90f185c2124423950ef83ca1b4c0fc50ed82620702875c3ef110d43a620f882f097e21ac873c9e51291439632585fb0d89438e24990e182ae131a454c8a9130e192a86fc49d093634e286ec33308ba0f6286dc36d07b14366369886ca1af057c0f150d583de062c10d50d391ea24064ef8900935703d475e41098212003c0854951914e2542492c8a71249224e44989ab0e4924864e88920923b27c448e50d1824e0082867c1ef04394336301862ea197091c16849e593ce2792864c0650209431e4a390c593e223a2478c9a711e1430e35385d8a18310ec85fc48b09a942f6248831ca177277c4d550b983da038c85bc495040d42d624e90b388f6079426180cd129e07ec858c8a511c942be0f280cd03f642b608d90ab91be279c45c50a98dca1c12102c1ed02b20812853c7390e6207bc10d818d0316212a263c1ed04091316263844f098942960f286cd08f607e2851c1e70dce127c10850a1813a078a384c5910b7d1c1e38486a30e0d427e208849b098942763d984710d89) (q (ReplayFast.packedGroup 6 0x22f64e888bc925b276c496492793ce249a459c9e7116504964f3812492df279c4b7493d93e224f2058c9f1016124c64f8893092232734488489193be2242392c9b50e49260e4d98724928726c43924941935e1c92358c9990d6124fe4cb86b0927b2644358492793261ac2300c9850c0124464c1860088bf250c22f48c3927e117a45ac94108bd22ce49e845e86ef249c1bb42df92220b7a092c8c3024902c645980b0913322d405840039132000a448c8910005226e44d8002913b2274001528b83da4a2a92bc1d724ad49ce0319272880313b4200525589da4952144c22d051148e6115923884771d4c11d4e77806639da8e4c1ef23913c862778f20a53b1bb48de51d18536474242bc4a910ad0d0e0378342a16f07b485b412f83e204ba176c22f05d90a161168284850708b4141459789de165a100c1ed0401080e0f68202841307b4104425d8456097212dc22b04b5095e115825684b308ac12c4281845a0a02292c4ed0a490e16118838484ab08ac12a421983de086210fc1ef043d085e0f78216a1b3122486c450f89d6143a8c0c0732301470e3c7929ca32f12cc8e1516780ee459a76ac4eb232d017602e80631da94b462db850ea59f11bc23583fa912f0abc44b52cd83060082965c2b322a90ea61d48472864b01a411682af067a0a1218fc31f08ca0c92964c56123194b1e161809ea58b01ac8b644f9806a13e2961c169002e0392960c78b231945de2b5806b22ed43ce25790f291cb239422f89a712854af609392bca57f01a41599276920f251448352bd87ee06921efc3df08e513de01880d109ed47c68f88798a4bb00fc2b9925ca577027c95cc007020d460611683f723014ade44a8962a56b0fb422552b3845a0fb43c88282850f08b4143828507be0cda93bc22d24ed493e3c7924e89f3138c3a584f8a5630ab48aa52afa21612f24cac4e5132948d63c883ed232945a603b91688c4b189491a52ad844a0cac13552ab89c613e2136c22504d94aa63a58798a54f0ab41f5844aa42b01cc11683f7242945561169154a54b009c0dc808e932b18f428c498b8d62262c4ed8994a2ab0fac8aa52a3816e1b12950c07122d949de3c89276830304840d88180a533074c94c529f920e1c944a289b48c231844362529d89da01d43348524a5371b6c31749d38f0a148e276806b0a45272e4e989caa53300ec052529791121bc438f493b93e224ec22f521b895a486a94ac49107894a4e0ea929180760282947c4ed0f0a15b4291528d845a455231ac03b013d18c631886b50c694a2e36e8202a51311941a4477d8aea1df2943c035024213e40c08955119b277c46643ad875a0e8423952858f4e1f02941c80b0fea03b2940c121030149fe19381068b7316e42d786c48c4713b43c185690c45278637a888487eb072422443f187e20fd423949ad93c226b4392527d845a0a1a93dc7850abe1df63af87a4879f089402a877d079d49e625b8472a4ef0fb4143527589c600ac27c51a5839246928fac8df11d5255e8fa8956a4e708943bf826ca4e31fc4937c4b90df2220a936c1d724d70b0c0535269897226fe37c821a916322c44a289bf0f31499e188830308e519ce4258789235d196e35e85be8caf196c32b86c48ce319c435d8672a4cb01dc8bb52638d224986301866ea4bf207c3b48742915f266c457525d839e019c05244018f1e01ac29243ff87fe11a4200525b8072487292cc75d0f49474611191d0a24712b4891451f89da147a468c9cd11a1495e164857d014d49560388522878f091c0b383c3878e118c1e1515580ee4552929c18d0dee19ba928c1590dba18ba927c65d0a3d493623e84871a09492e2598882834f00e404f800f01d1068e0d3801103454926924924b1e920a647c3524b853a0a7c7a052499c1e381414d8dfe9e373f7c7a983971e35491e115804304a9491624f86e72369490e0938168a4831b5434c871aa47f1b3c06891bb0f7e0bf491ec9eb1233274448c523b85b20cca91cc76d04b948de1fb83ef059948d630a86c4a46702cc0725231903e20d2233c81f0ed220d210ec46708c21bcc10e522f87d20f8c2394289896212d4144522d8de21c6a915c4af07f148a609381a0a44f2224390522581a2315a11dc223005e0bd411d522382ca0f02910c0b3020d487e0598102a43b02cc074521b9116136a096c1ef025a1b1290cc1512415485e11692158f220a228d8c4a92361484e08382e301660c8a908c48d241f12b426d520d88ca11ac391c36109b51c8639186b30e4124d64ed8934a4171b742635209863a0c9417180e6840f07b410352078de61c6a902c0b301cd480e0f981ed01cd48063028826a09b02cc08242b1a09a4112085c10b056147fe11782e300414306860844102d10f3e1e7826ca3fb12a426a51fb80261d0a8fcc37908e547de03291cea3eb278445651f38c1a1b128f8c901136d47be0088017020947b64268f7aa09b412c426904ca3d71d0c41186c4a3d3088c017874d047d479e22f894713e224ea8a2c223228a08fa8f2c49d097d478e4cf8702a3c311ec26049d993d2218c450c8a113b1477e23e886a90d31b2c43451dd89c613da73bc02f006e39da4b0c9df12c1476e79f8f7305223d528ecc2230475475e03380a0a3ab120c43551d389c61d2c2a084f69043208436251d187221d34019823ca39f) (ReplayFast.packedGroup 6 0x4c0e2539302a8071e544095401886a13529ffc36527fb12b426a53fb84820ef29fcc37907814fde35e85c4a7eb442443653f384ee0fe29f8d0e710dd4f6624193d8a7df128c375817d107e08541ec93ed926a23b29f5c7690a1d4fa63c68282a7371bc49cd53e78fc612dc1a5806f069d4f9611993aca7c7181c09753e192a227729efc9e510d94f7618d93db8ece096a9ecc39b125a27a443653d7891a0d9426d53d582ae0f029e9c241077d4f46301866ca79f20a41e053cd84c20f5a9e5c131098d4f2637786950e394f1e2c685d8a78b057c1e053c380de00829e0c1091de54efe246836524354ef64f6897f0dfd21a64f28868a777461c2ec53b98de643529dbc67b0e0d4ed63c7851ea76704ec0fc53b182ea193a9d7c9e522754eb6060831ea75703040fe53a9895a223426d53a782ca131a9d2c4ad09b14e8e30786c4a743144c327539f82ea0f629cec36d12754e663779398a72b4e542d2539b8daa1c729ccc68d0e394e5e3c38282924b24944c0538ba71606fa9cac97111c54e4e3c78522a72325ac4f6538f8ed6095a9c6c9eb12e2169a9c5c8df11a942fe253842f217d4e260238254a70f09c41a453859146175a9c1c76104ad4e0636c9148a6ff1b64103537d80ea463a9bdc4a7086e13628e3c0d101ea084c8e39379917a23ba9bbc03d04b1277e2b689dea1a301b486853758efe09aa983c06f260d4dce028808e916b0ccc49088b4a6e31ddc9b7c74d0f314db63788882a6d701c4960519b800e02e48cd825aa15f01bc8575369808609629b3c6f7219d4d96155825aa6571db4025932aa6c70a14879927ca6c301cc1f5927ca6bf011c3b583bb04b54d764c486469e4302dc790535b929213023d8c3010f620bb29acc02b011d4d5e26684728cb30ae41d9825a8ca7196432986c48ae31d7c2b889a6a6ab012c99649a7808a269a996c2ab26594d4e1d8825a91ff01d447f53518eb247722b2c7850ac94d3e2c887b2a69b0de41fe534b8f0a49529a4c06d24254d1e03b82868acb159492a45698f0a15a43d2534586160a1c393825b04b20e7c180833708e60f94140430b86160eac12a53438f260a129a0c30108e54cfe03480a4a3af073c8eb531da63a477293fc065016649fa99ec035072208f21e6c05f079a09b299dc76b04b54ce6359866ea66f1c9c12c533589224472999c187025d4cc60c291fea65f1d8412c489f913e08f298ed15726394cb63c38761265749f4142825b21e60962994c76d04b54c9e3b68258a64b0c3412c532380ce073404f52b789ca4adc4ca5321807a095298fc8f7263b26e43cc531b91ee103411e531980d20abc04f531780d615b4051528f80d64a3a98ac03f0aea028a989c15709264c4636f84c6a61f00dc3a687991372455c47b91dd23b21664177925aa61b0d04083530b8eee0a5c13552a5915a22ac47b8901047a4764135826d08fe0e3416c84a1116624cc1ec45c980aa0a5c95245c38b861adc2e4527f8efe018c480927f04d54c263e68814a60f0d1c3c6917ea15f0d1c8575305a27e44ca308c61b0c2126560308994a60710dc26a5301894e135a97fc91911694bf63818927133d4bee1bc83bca5f30e0490052e985d21d0a267c3af099e1132963c7b123a702d4176516f8956136a3c5c78b1e7d3ffe36f92e08f173ae43c58ffd90163d4a7fbc06b013d1e2e974878a9feb16748e9478ba58e1e2c2b58f428f173d1c9748ff51e8a4b1c33b84f30afe01ac2e88ffd22da214c3c7878b1ffd3fd633b92c725f215fc7fa806b10a645bc7fb52f9a58e15847a152f7896611ca1f0c3e103494bd62698f52a5e7125410452f18072027a0bfc78b22d903c6078817ea5df12e4976c6f9219d3ff62e8916d0f163ff2975c153025d44ce0189132a5d3173c7a24caba5d232ac0b78d7ca5d305d40b88c98a5cf118420152e5807e1d7c28752e38f061e92970c48f098d4b7e2558216a5bb0dec09752c79d724af49638f44a5b71b7c10152d98c5a4b5e36085c0a5ab1be410c52d3855e01a486d52d18de60862963c5cf1e854af6035918e93bf01ac4ef5287909612c410b40bf8b2602fa92fc89b120948fe75c81111cf1472e4dc92a8a27f44fc95451c1928e13028c2d2a90e9600d44dc915725552f8e33d868917c544d68628210a267167c8e951219e8e217c7a4511b8de6433a88cc88d0151440e36c8202a1b70cfc857c78d050927c6464800293cf1e4c29249df8f0a14924edc1b1250d232e00788ca850f0ab414349d1896647024e6c485215d13de27184f6936b121c91f49b3845a46124d8d11b223126be89a9132934f13ac96849a580724b1a4cdc065258d266603992bc932f13ac92f4081844602024c9c5e1239507e60f281f8841b079c106421383ce084a4c8c6df224108fe111823e8473088c11c423d844608f20fdc1e503f507f60f281fc83ef07940fb44f589c613d227dc4e309f5261620390da842b079c10a421183ce0842107c1e7041d09be112826e84cf0894133451989ca1462135c22504d509a6112826892a712d488144f98a8a13e244cc953113124e64a98938921f254c48748f392a623ca473c95311cd23064a988c092ff269c4d24973934e25fa4b5c9a712e525164d3896a91b7269c46d42df928a0b7a44ec9451139226e4cd889a92e327444b8496993a225a2485c9d11215))) (q (ReplayFast.packedGroup 6 0x5606255911aa1d311f4874499183da26424a9c1ef12a555fe247820486331d9c18c532780964c9a972c57525c9279e03b89e6a473012c91c557d8df203b493790d50f12212aabdc4ab2979509ea1382f681ab1b4406a55798de655de34d871caaeb1b3424086890e0625f4a6b5573898e081c0599174aae309dc03282ceaadf058c10453cf89121b4c46f89e503f24f3c86c556d84e248aaab5c5bf0b861b040608633026207da925c6f1249555a636b85f50e31559e23c84bcaa8f1b44aa35565aac61d0c1be90f0aac709d43f09136aac3222c8c9555f8dc61b34381555d8856131284bd0970421556e1099379023927c62498204815b02b401689f0aab31bac0b88210a22f0d7c88b84d6aaaf1bcc447871ea70f12bc9c35555831612c41fc554d88de118c120831ca7870d2c1a780b32785552636981faaa8b12e425684b71a823284aa28d8b253a23ac46f954d0d8e1b6436b9548aaa711ac23083630f9a0c82aa6c4ad2a8a362c44484ad0972328425b8d41253a23bc45e95451b161bc407a84610e3e177ca158d872a9a046aaa8c06f242d553606080cf040e311aaa2d54d097212b46508499096e350407a86e7042623bc45e86fb08c20424aa285e92a9e17e4762554f8dbe081aaa6c4b9095a328424c84b71a8203d43738213218a267462386cd2a9717a43825549988e361c2449547819e07eaaa2c0c11b1617a408d5543896e1f8c44055418dda220c43f84990fa64eec109553f88ba126c25e83cb065954f603482af014554ee01e82bb28810c66021831904b90f76153927687b70f7422b83daaa731e9c3ec42898512086a985c0552615274e2ba89d2aa6f00dc3ac92aaaa6b3b5c76e828f1be954ce34586892a631a0c6cb552f9b46043c6d5552d872e08f28f8d1f104d5373e6e38dcf0a5a37228fdc01523f54cf63ac933caa571d2c8ee4de5909219d23b2c55b0ec9378e6f2829f1bc554860219520aa5301142c155279092100aa92c19303b9548e0e3809eaa431d9c18c82588efb1e0c3be551f8d7e221aa7ec1f103e653f2a20c30f2881547629488b08cb31dac32c551b94860334564551980860c72a8bc04101c9545601c80a2aa270d0408455118d8607b435c81f301d6039402285beaa1b0cf4a8653058ef615041489304aa1f1d1c14b8798aa1b07cc0f7806f0219542e369848910dd542694e9507a18e13029a1c07726855416369886eaa0724644a654ff9b7e53fc402950188da1afc44254ff8fd6377a4f8c9f1028553f6396872f004137466e88dc6a9f71e0c44343bb808e0eeaa7cc049248553de02b8518a9eb13ac27685848ecb1d942da850ea9e7150498241bd852606f404754f19836033c69054ef8ac64b02a76d0d3047537466e4852f1ba153ae373949aa50318dc1e48053035a4a026f4c7870509369e24f84c09b4b369c2d0859d1b49369e6d385a31bd153a60b8820ea6571e4c03b932aa9cf0ecc12b40d581aa07eaa72c27108720b4aa71c15f087e077aa70c7c30f921d0aa6fc6cb221221baa6ec9351295536e3d786c4a9b31b7405d86c4a9af1b349d954d5832e066c01054d38c0619d2a45c6030d1e18b21ddc3bb29155346173834ea99f13ac27785bea99b1b242d354cb810e047aa64c4b10dee067410d54c78b1216043c2916ca98b1b34a4a54c38962062c10b54c18dee063410c54bf91462632a5ec6f7031a086aa5dc0d9004152e62588199042d52de366949512fa1c0aa5ac5e90dca52ce3669495296325f438254af81ee17a410994ad91d21c1aa55c7072953046ca53c8c113515296045811ea947082431485c2a9431e6c28d857ea93f037c104549d8d821af4337549b84260bfe474870285f70bfc22982faa9330d74a4854978d2251eaa4ac485019a07eaa49d07d1cc614c4843549184e20d321ffc27707fd523e79086c4a91b1b3c9c69416a90b11e4a425447925a511aa45c76b04b90d4637a8882869b0d44235834ca913056494551bb8d9246eaa21c4932885521e36493bd2375521616c82fca9072224a40c7e328ed51fe444871ca8a32124a28547d906e220aa3dc1590c594b3e13892cf069551e60c881e0a8ef12dc44254758db2438aa39c34f055a0d4aa38c0f727dd51be37786950e3551b6818938f1fd551ae256888d28ad51a61b693eea8cf247419654658ed60962a31c791050551860608200a8bf1b2c89d545d85b226d2a0dc4412835516e305812ea8b30dac239512589524492a2bc48b087a1362a2ac06f0501514e8e189e707f551460c983fca89f1bc438e544d8d361c82a25c92d0731512637a9192a88f11fc11a84230739511606082f6a887055c10054418ece0962492c333124a17629e7c131279d50fe24584d8a87b276486c543b8db2123c8d7921b0ff64a5aa1cc7d3235d50de07e93eea31703bc8c55433a8660ccaa1ac76704ad50ce4788922a8630984196542fa2720e62a16c0f91df550ae2fa86d7252d4e6636a9398a853123c905542788ba0e62a12c2710695508e232846108c609c41a5887307f550861b6840d0731475641791d4a83f246c85881fca83b2474199541b86ce02a2a0cc4a906be136aa0bc7bf0d9e21c2a0ac6cf2375504e4a889748b4f16342d35411a75e2522a07c27b2455503644d8982a817210c42394098f961f143a1540790524362a02c41b23c9) (q (ReplayFast.packedGroup 6 0x3af4b03c0f901ee3222b02c8871ef61acc42690d91ef221b41da86cf098e315ab01c4910df212e4867951f017202cc19056018dda541c8df55ff85c6041aafec2e32a3f086c867806d020d0f7624884b70fc60d64170913727ce0c741cf83dd2a3e43c2afdc58d01f2178c37485d8abf3019490955f789220e7c9a055f5802e0692af9c8230e8557c603292d4abdf380caf68f54a58b1624962857eabdb01a414055eb917a242c08f82a3018208cc19150f785c212446df90f7063557a622e832eabcf13f42df55e581720bb2af1c0f72bc31bb410955df89fa1a7431855dd863a56d61cf8472aa931be425c8886a2c3059410443e9873e0c8a158cd6508fa0fa415887b52a923434ad98d6f0be656d469a849d20d60b644a389491296431448e88df122a27942939599290a21bc4358c3b01821b1c354882922c2471427e893b179e1b041b5842b0c5618cc33b868f026203e494e8d7103820cb464a816b02ea097c25c83f91ab956d66b295b513de254426284290856577466b8bcf0f4602741ae82d2ab6b1f8c6b785f30f6a359423e886f10d61a8c35286d3187645845e7842b098a251c4c38f91100a1ff4813902f2056216442690290d1e35c42e68646aa931ed423e87cd1ade1b3c43789ef12a255248358d34aa9312dc3f18359226e5774262516190d620a434e84fd22c139264218742856335941f4847d1c9234d424e906b128e25244a6891d11be245445e82b11a1a56cc16c95991ade30ec2f986db09fa16fc2e186c1018251ec17b8bcf01f208cc08b832d00f6021c12f8cd7163f1e8c16842b19aca392469a906b1292237cada8d6508fa392469a906b129227944a6890b117a237c367954710de21b461d87b70f7620ac8bc8bcf08563e44158879510161e8c40487f1204e40bc66b85a1010e045c19582a0856320a41588b1f06c6335c0438ff781f2178c08e4b1f96462c7c2948815205640bc2ef88590ee240a444980f90ade255408e927520450ac63fc8873056139263f195491a1a56cc6b785f32b9a335c21484c51292253446f88bd2b3230ec36f84fd0b7e170c36080c101be51ec5e794cb010e045c2e885cf1c923fdc83055498fc612dc23e835905c24f9c89b95dd098a252446f95df1ade17ccae384fd0b8630ec0609548abbf0b841ac834f16422c94aa38c3b092a55ce36e9572abbb10a42098d5d04e2335aaedc271013a0b4aaecc0d12baf178c2d355918f7e5642adbc0f91d7955c6172934e87d3359423e8b21164a0fa43da95711a6a127483589471292431448e891513ca21bc43586c70d9e1b4c4148d6f187617cc3e684fd1a1a0b64a4282f9018208cc2e086c10b264a7407c947b0c663254196844d22ea56dc12f87a3012a201416755718f6a3594202847d16422c943f184b7098a252448a89e510de21ac36386cf0da620a46b78c3b0f9a13f468695710d3a4582ab8c44d088e1e8c1ae827129320d2c16b846505ce0bf417c80c104660824ab89174abab254426055d3826220a431843e99aca101423e83e91a1a56cc2628d6f128e25244a685f3123a237c48a88bd2b3230ec36f84fd0b8616fc06086c128f62f3c226844705160f24ae68d35093a0b64a4280f905ee1ef41968333022e1dec041807d2ba308f4869826cab9b1f8cae6547b8d3a51eaae6c7a306ba20521f4cd6508fa573469a906b1292237c1f495b59ade17cc27e85c30182038cac18c3a87d3359423e95cd1a6a41ac4a489e511be251c862849d16422c94367954710da30ec41481ed092a45e422684472b6a1e8c423884307c60fa423982e50e860914281876eab7f1bac10955b5ab6a2f3c22684470f460d8c25982b1110e1bd437c95bf1ae10ac63fb85e30561573620287e306b20b8425b834b069e4f9c07795cd24ee01fc26286e10df2251c64a95cfa18a127c10955cd85c20d6420287a304e20a9c40a8d5d063a17cc24d84951ade130461d95cb9292572646f9546ab8f12540718320ab8b03bc86755c381ea05bc10655c18fca4d3aadfd559192956deadb80ecab7b1b84addc0f7042556e63e980ecab6f1f4cad455b5aa8649bc69a929d192956ce23e9415136a27bc22c95b192a2130aad7c4b108e556b61b182412a9a0ef2ad5c16b03b94c960219324ab5303e419953a789264e9aad3c17d2b4b1bac10855a3892209041b1954d0789568636085beab3f12440b280e3041156760af8630ab370d747b455998da65252acbc35d0fba204aacac4ff0edd564e2378322ab23034417e496b92d6246aac7c3332b1b24744a3558986c65622ac5c493098d562604e958784820b52abec49106b2093c170831caac70ed426347dd8fba1f843a154a38dbe528a8cdc1f32335471e25291c6a68b0a9c9a2552daaf655f288bc4a9222d543e3bb950ea9b307b4a6c54df88fa537aa57c6e5295d06f602a81bca68f1e4c9a354e986b2558aa66c7572a5951462599450a92f180ca4b53d58bc253329e9c6eb29d14ece24993d4a6e712049d94be3804a4dca488c49127a517262a885c887c304ac1f046018d0a2f8a1bbc4e9122107ae274860083d308a41bb412583d20492058c1eb016122660f5889885bf089c16f5585890a0352ac1c4892a914d4601b9350a6eb018c9ba54e78ed6539aa0bc487282d4e9e36e93a6a6cb1d849b2430b85720c2a927c4ed249d) (ReplayFast.packedGroup 6 0x1f8c1ae8811101e202c0a3844b2cda1b6c27e815f0d3a5684316566d880a27c4b224147828e4e9c95a966b8d661af4af352b5aa2210cc1bc84b700fe4ad442383ef1086086cb34846507560ebc1a995c12b2a47ec082801900361d0aa88c6b90d8654442e25669908e212425b847305ce599c2e184eb09fe5992b33c0e5000a140401c916d0b05599625b884710864ba20a3c405028d59867d88f4505223d6a408c35d0fc651dc35986bd1022112cb3096638be6579ab30c4050fc651dc35990e32c89204625b87e328ee1afc35e86b32a860de442383ed1086597c2f994cf0b7e20442e2875f0a024ba4232849324660d4a974d11f25d211cab2fc4050abf157cb225651970646fc5ff487b86d611bc1eb825f06a521e607b8c9e8ad3127c24d8c9e8abf1afc3598493098e081c1d0804108e60b9c074408585620f5420280850abe10c43d185692ca220522b4c7a308620a2c3ed87df1efa1fdc439887b10f215a2b2ad2c705da02f42e243a387460e7c1be95950e8515a620285291eea36fc9ad8f732cb63dec3a38ebd0ee604243cc951f137202cc47b8e7d0b8608ec27f8f3f0756588a2afd6552cbe112c2028f7726b617cc40a8f6f0f3e17442e68ebd1eda04242af85690ada01c425c94bd298d595e0769656acbf12ccb2d8ebd0212597637c90eba1d6086ab2dc0ef25da581ab2ad65527d23df43f887f710f6112c2028dbf028e4c4cb2591db07560e7c9938473258e170ab2cc0432465595e08496071de558ce24e9632acab1f6c1bc84b31efa1fc43fb88731b7e3dcc7bd884d1ef20ebc23992c705da02e4b1b408585620f54202808508625734b28c5f326b5593623e8bb51a2e349c24d86cf0b1a13044a38949130e25bc4f285a510da13cc414948b0c6618c469485fb0cee1ba40ba864aa6b74e9c075887d2b6639f40668c5690fb11f468b8d27093658fc9ad408585620f5443e8084ab77127cadd54d180de49da042c7e3096e0c9c1ea84051efa53442258085102a1e543cd81472626592c7b784c5129a242cb268ebd069a044c12f82a0ac9b3dbc7bb951306960b9c2e6810500e23db2a89c06f24f9051e9d39644810b06ac2ef85f310123c14b2281f52886055c7ba8f771ee613140608f0d0f4e1dc44a687d9117a272408f88c7010a051aa68cf7d0fc612dc20295130f3e1e6c40494d107da210cb26834ca9a312dc03f86b30d7a3ddcb2a96452ca2124c10384c729a2010407456559ede16fc2af96538b9a3db2b28d6450926581610384c700824872a89c4330fc612dc23e8405102a17cca89964501de124c1a68f73098a0fb44a489e52c09593e25b89d107da210cb26c34b05ce0ba48fd810490fb1f8c25b86f901da21f403f564b99863044b24d5992c8f442c262564588fa13144a488df2c7e315cacc8d26ac7f279446f94152a8e3082a89c5df0be63c14262894d117a04740438bb52b662fa2782ccc32b6633c243ec21b219e254c1f78521230203fc225834b297a07240e88183039a11bc232822f10fa1e6c40491950b024c9c1e2487d8b0a53d4282802087ab544c1ea87cd1b1e21f43f7830f100e2014400835906c603b47828ce6ac7b39eca2180cf18993c166538d4701ea129408485e30dda3c14aad829d1e8958be75e8ce71a8e35e4a2a960384c23d5243ec7cd1b1e178c43e88030fd658bc653962b01ee3b1243ec87d01da58ac653934981ee3af243ec7cd1b1e178c2c687d30fc6351c07c887d194e4a7437693ba90fb1f7c3f18dbf0f961f14248962287ab544cb01836319ce0f746a3840501f258f49a48ca70212129494e88ef11da22f449089352c7e59144059647096621f443b8d7908960984196845d07aa4fbc0b592631b21591e653929d11de22f407c91e8ac8b0f746a393490212590e07c8ed2ac83098475d563f9a8e03e41b18ce70bbe17cc08d811d1b1e03040678087189a510c5ef563d87ba351c07c836319ce12443e99349194e0424252929d11de2484199833505ae09846bc8379096636ac2395603aa26580ab1dc5a31dcd580e1ee8d4701f2580cb0cc1091d79580e1ee9602ac1309041675513aa2658243f7880506b25862b1cceb91d920a741488df32bda3aeab1bce7d1ede044475e5635a39e487c8825633893634fab12c1151cf95826b129608ac4f13b4b135609ac5e58acb169608ac5f36fc24886f9097203b410d90cf110e200c3fe85212c5e547c05c80b32c6311cc1cf831aac5f0fbc878913706fa4afc3c8884b0cc2161ab16c4b722e558ae08484b705c243dc9f3904cac4b36fc3e587c509221fac3f187df2c4958a60599104ac4f5024038884122d95896b0b96238df212e4867951f223e006c05c87432c1b0df42395513aa265832b10c17d0419587e281961d90661dbab0dc72b0e4e212ab08d5930789544ea8983dd2c22202cb0cc0ed2c2f0424b038ed2ac23544c1b183dd080a4d2408496072c2220442628947129a431445e961323d221dc259844b1d923b4442996158d3a3b1a8f4c2ef1d9a3b247628ecb1b561e9c3a395f71d720a7408b85a123d21f044e188f8ac27333494e8c6aac230f749a496070212203c769534987ba4d22a89c3dd0ff24d24b0393492a263b4a9a4c49103de1be425c95f704364d24867560f88e6447c1728742abbb1244aee560d87ba580cb05c1092c13)))) (q (q (ReplayFast.packedGroup 6 0x576636787bf2bb15a362ef85f31962195462b80f713995a2e25b8ae915da349ca7994e12cda5702b44c49d093e3222b43c42b17855a162c9951ead071b6c87f5681a42a26ccb3fc06f25a959f612082cd05aa02544d9567b936601bc9765307a60e26cc039821eace705d40e0566d88de119423892e8acd72fac0be8b96acaf11bc23283beaca303fc010564f843604b40d255f3919611bc2329528abaf2f5c6c28171193d558e6088b83084e3da2a94c3bf0782011c12c54f395d22bb43a148db91b6253a44fcd1708222ed232ac6cf0da6315a1d7c37b00410e8e24890f1223e0df43a140d5a3f61d0c0d284eb0cc215fa042c2b107aa021468f80d51a8e51746c785f3075e54a4ab18369100a202c1458431087e0b0c6bc8bdf09420e8ca798ca68747351c6bc84a12a22347c16c848716962d3c5a68b490df212e4aa4966f0746195462681e52b3203344da90cf11ba238c3de87b901de247449d88bd12320ccc1968375022e0bdc3bd87250052227a32ac4930dbe11ccb3885bf0d8a195427f95f2aac70354a9483af1a3e351ca2e8d8f0be61014ab187b50f861f243fe89b51b7e3134989960b17be1b7c2498d1f1a8e0b642438b4b169e1be425c95491c92597c6bc88452cde364403d81750d06070c46a891505fa0594b27556381aa0ebc68f8d4728ba363c2f98405102a1e7c3cd960b0f2a347c37c84b92a9220dcab18c4d2b322384450886510c219dc41495a18db613f4ad0862aaac75444b2f934f05d6547aa94c3af1a3e351c0768ca7094a595c1b48431087e35e45ef94f3ab8652ee9d388eb2cee31321d7cd1f1a8e51746c785f305b2121c3e987db0fbe03e49e18ca703de12e41d787eb0fe21fe4a5d8c4d2b32033446e88e3123a22f448c8331022e0bdc12f807b04660a3c1678ce6a977124c36f9672875f351c68f82d90fa603e49e18ca7097207bc3ef87db28ba363c2f98b4f256a1f243cf84ff1036170c1b492c7057259b41d79594a7874a742529432a56b347c6a382d916962d3c37c84b924de597c7248c4d1af25664250925ba83a2372460c32d07a6083206acd1f16962d3c3f180d524b61ed4402947701da550c3708ca701ee23046c787c30f924e9c7248c4d1af2566425185a711b9230636780d11181496e1ae87e31a3e121c4138d8f0be625d440593a7189a1b4cacc88e713de21b441486db09fa47b42df844b0d7a4ad24bac5f30fc659aca3b48278d9e1efc41348c181da329c2f195d701ee25d4460811a81ab347c06a87b5136a46969d38c4c936b121c3699599225e21ba413c0d1282a157e4f589712bad03563f18d1f090e2d2c5a780d51b1e17cca8895cd102a1e7c3cd855f189a1b4cacc88e713de21b441486db09fa47b42df870908961b043a183791c92209a2afcb4f0dbe4c4c2af45a7a18a084a2afc493096e112c1bc814725d201fc35d9563104d03563f184b7090e1b3c3df80d11ba621bc4f589ed12e242c406a8c4d0926157cae688150f3626d416b91f91195157e2ef85a6810b0ac41ea8405010a1ed42af91a50fde20141b480ed086210fc9d393c2a34b157c3da847d080a4694b2887c30f9254a4b2b87fd098a252448a89e510de21ac36386d3105252ec92d8c2f18420a2ca4284fd1ed63dbc7bb8f730ee253caa5dcdbf2626582c24986f90972552487f911f2cbe3924b37844b0136025427e81650c66082430394baacf31b7c104567791be5662b3ac0bb01661702b2fc4930dbe447c87f874306fa208c23996710d8959462af87b508fa10142628949122a279443786c70d9e1b4c6a88d2718ae0594a4284932c9f030410455298fd63df28d2c8030fda595a2afc7e30abe4694402835d28ee550c35d93a72a52112c27e815f0d3a45c2a94c801100a10141f68f671f9e592c14882971ea654ec70c51a58f921f8c8d287fd0f461e6ca3b80ed2a86593c37a844b232a47b28d2c5f30fc61f243e184b70f6a10149d3925b086210fc9e186f9234a01fa9e1c47d0ad213044a38949218a279443786a30da6594462251a5906e10fc21887b508fa1014872821b0a4213f42c1857f05660af433b868f06960f848d293c308ca548641483c4a7872764435525b88fa1014262894913ca21bc43586d3105229a453691ed089639243ad51ed82be577a724c8471c914396139810106991eb636f849308fa2ed468b849b09fa0594260948b0412251c69485b1130e1ba40ba868321c91d6e8f68f728abf1f8c25b84050eb620142af94768eb759d4b2f84052cee36fc25b8493223e1f8c202925b0ffa1d6c3cd80ed2a861f44b2787ad1195496e24987b508fa13144a4891513ca21bc43586c70d9e20a45b48d2702ca0824060952105fa0f1416b837906f60d2c1a793c3251a496ca94565f8fc612dc401965f28ed59de218935aaceb1014b2253b1914a253a465c34b2a260d3a0a3c49303da0de4b32408588fa0ac41ea8405010a051c1b484310f4610fc1619633097a251c4a4898711be232c2f993a709fa16242e185830cee1a3c06085112b062e0c6228c590dd220fc9d85673a99e5954b3656718b22164c17643a388de4d3c1d1566f8f1e427627e85828cab1cc439c8887213a212c32a86630b0d59b688f83a308e5232e23e840506d210c4b1984bd1292237c9d3963f18ae566443e481181d24874465821e828f) (q (ReplayFast.packedGroup 6 0x9245da946585ea3d4aa03d26f0fe21fe47b98f6910aa3dea43dc2d924b656623d6c91d11b9042e93787f10ff2042a3adc6f903de12cc1bc84912bfa11ca2aec14f02c200820a3c14708fa021415887ad280e15a43ad964d0aba130c4a38949218a237cacc95e317fd1576a03964d0ad21f8c25b847d0926055caf388372b66130c4a390c5126221e420995bb0dbe082406c855d06ba51941b5887b07b204140b5869d0126077a2aec5f30fc612dca94828b0f4657343da855cab7732c437695ba90f3327c3768878abcf59342b487e308fa550c03f86b30d7a1b8437a95b30986251c86295bb0be621e420995e7205e40cc813883f196617441094879993e21e4109564d8ad211f468b8c7b08261bb426090c72d1d58063598208a80f1f8c25b847d2a924e9c996935b2b66501c24d84c31292237c4f2959918ae562634e815f23da13f436d85f322e220a4360886b0f6a16faa03d5b31b0631142f99599136a237c3da89492b9a13142148cdea6b711f468b8c210936104c261887d129247b44f29406a65b0d6417091370f22232c44fc7a32b111eb63d685690eb6227c8149567128e252486288df2b324e9c6228b8317fe05bc07b820c8eb71f8c25b849106b20b84b16913727ce44f4826810521e2441418d800711960e9c99687910eb63de244fc56908fa345c44f8bb52c0231ea3d6c7e3096e1be4076954901aa1eb4ad9821b0a424d6cb29835d2be6589e7c58f830b9a3e029adc5f3101e360c209935aa05310ac2098bd68abb11f429484c5204e40bc81589490ee22794435882d10b21e6481489b922ae13d481185cd0aba4092a94d5292be710a42098cdeaa5320dc23e84c51292252c4f288a12c4e20543da87c910d620a4af995290f2211bc1a556278f2a1e7c3cd8861105257caab5c493106e07bc6c18be90826427c4a586dd02ca22841048811000a141401c80432916531c1e186771052218a830c4932b6614a42ef85f31006203c4048d8317d2104c84f902d205e40ac4a686dd02ca1ef43b888bd041254e406089cb299626ee4dd87988f5b03543f180ed08fa345c44f849b0982252446f89e50f5a308443e90d90be61b6c27e8f6910522014ab547ad9a2e126c3f1847d113e13044a688bd176a552437c84b709261b740b287ad0412330c0608087022e047c07785cf0ba2087c290906081ab0d6406a47ad9a2e126c3f1847d113e13044a489e52a9220dc37c81ef09261b740b282090182589cae687b50f5a21bc3678d26ac4f227c2ef85f32c9903563f1954901da1be40f784b709220b84878962d226e447c9f3837d06f61e449b187a32a9a200c3e287cb2c4e035410d4147810a051c1585645893e576eacc9563a216130a782cc7b1a522ed44bac49f0856541caac4147ad2625d41bc87e308fa051cb5195b32ac65144b4b8875108e5a0cb4695db1e0a5aa4b29880510165444b3484652cce11f478291ed1052591486c8a68ad531484a07916cabb71e8c1ae95daad070de40f684932766055c1de876b2cca5a0c5b4569786f2558ca28847d12ea051cb4996a32b661f8c25b807f07f61acc35e86e104fa09c413d969722da17ccb2995e7900a579ab33c9ed13de42c44a895990986127c5ff546589264ecc0ab8209077a037ca32556388fa051cab189ef12a2130c262849f08562e5aab1c975028e5aa44248847106e11f4b4996a306f25a7c2f986db09fa4e9cab188051016170c2df85932ccd558e7b49563085210ac42d8ba50f463dcab54c47d2d265a8cad983790fc612dc03f83fb07fa1acc35e86e10dea09c413d922903425a5c00b80090be60414ac580e52c6e5a9e40285c4ad4731ecb45c49f01ee1bb491bc213244743144a384c2828f1f8c37c95492d16488c4f689ef21622544acc84c5085210ac86a8379170628cc5d281470f460d74ab68249246d488e37c90d524455a862149646ac8b20a443590d90f6a29b4ae088331c913c16b2284291e09488e4ba968b0fc655244248847106e1be40f7969306f212dc23e969f0be65a84402880b2d46488c86780ff2cce5a9627e85c2ad47210c42384b7105221b486c86c721fe20ccb3681472b8229a472456a18be61f8caa48849108e1be44a9916d2ca73ddcb298f6eaac717cc3f1847d10d621b486c87b50d8e533cae688152ac61e7c0a3569fab6636645f4842b0d0613144a4894b11be2284acc88632d42315ab45c7e32a92210c4248847106e1be4b4983791a525a7cb458d270f921e7c27f85f30b86573496280c1198619dc21484c51292252c46f88a12b06218cb508c20ad3f0de423e969f13d227b445090b12a8e3084b5190d517695a8e215868310c65a864149222ad3f1b3c2cc837908fa21b44149223184203ac067969b2aaa1a740af82712d3b0f0c9938630ad372ed42158e7ea447124c911569386f21f8c25b835905c243c4b1693e7227925d63f1847d28ee03b435f86e121e625d44f189ef218a2544b4795b32b7617cc261849f2d3613141ae9692ad3720643d190352d2710a463555bbab7632c2b47d5bb18f525d63f194770d7e43ccaa186e10d661aec076847d1efa0d74b49968f2b665a5c4ba87b510d65a6641491ecad2f32c4782849f01ee10a4ab39695a18e084ab49cf912d2310a42158ba4ad1f11f4576869d02be18bc3168829106613f443681470ca9) (ReplayFast.packedGroup 6 0x17342908e828163051c158808506ea035468f80b11dea1f8c6bc8ca709462f7c0b780f7136a083447588df12de5664aec8c4d1b1e124c36f85f3040e4134038806d1e4e3ca42e68f2e9deb329c6a380f5021226d2058c6f90972571468f80b11af22f7c20c959b1de94e469c895d8a60f17cca7095cc9deb2f7c20c86f90fc651dc77c8ef5101e3b9277cc4b903de040407f8ef91ed2124c5a58b4f067211cc413837b1b1e008436f913d82c2527a77ccbdf19ce021c62680cd1c0a4bc473f4ef589721be410f95490a42106477c8ef70b9a3bd2058cd1f1a8e2d245a68d790162469206ac0d52d26351c44f8ca701ea04241bc849117be3afc2168ce70f4609044888ec9077a217c3108ec6913f0de4259849103de11cc37c96932b7503565ef8d79113e12dc1ac82e127ce106406a8ca702de370c792917d21e1227e5ef8d47113e329c07a89b51dbe1e8c1b182412c6a0b3403482d49dbf351c6bc8ce728aa105480649b597be35e420c8ebe913f227c25c86f90f460d8cb3e489f9af22f7c20c8d4701f212e437c8491169a2d246738261010e1d6c9838edf2002389c3f795f900ca093404f45cb86f207b4249815727660ef43b5966504b201fc021960086eb051c44f82b11a3e4e9c6269599136a239c3df89ef1b1e5a6486c40b181f2128416c848703ca1b4c06689cd2b322374471891d127622f448c832d06660dcc1ba811705fa0bdc3bd82630faa172c3de80290162503244fc147010a0ac444f969322794fbe07a84a52b7d4cb6aaa818b233759fc142513d9a8e12cc1bc849101f2405465381091d7a36acb41847305ae4f0a80ac4b303de55540c5847325aa0b8c0378106913f051c042889f0561404e75f94551ead40361308f569e0b44bc86c489f9af2227c67384171e0a329c07b900d096e1f8c1ac82e1265a58b49f3807f227a1bd48788d9106d64fba806cd79194e03dc673841729e53c1637c84b91e0a1f8c996807e9e0b12e437c8d79113e339c20b8b4d1692351c130875b260e40043fc901a8eb703e425c86f909220bbc07695492d02400476f9015100a203c40587d70faa404c80790110e8e178c2e687c1201a270403888932426041c415824f2336405a0a3c0850562051c3ad80951e0a588ab29c91911c5588eb0394f32b1358cc23e956b8986104c4a390c510f153ce0848ebea0c30424b038ebe9e0b41847825459ad1a510a9add59918893c16b19847d098625244f289f12c7e4d6cac48f04a0c3227c33295f309721be4aa49681106e58cc23e84c3128e12448305309a79a1174196506183de56eca2c8dc0936717cc984487d849a4812408c0ed0ccb12e437c95bb2c4502560a382b1010a1d6c04a9607021240a475f43a5ac6611f4260894909224f3c6228c2f04c23044085c3631ed1026e06e8020812b12e437c8147056202143ad963308fa26cc04a90cf2a3e5a3405d9029097a3da44a4809b01da203c8e2963f1e0a21f204dcf690ff23e4204ac4b9056202140a3875b1366042c04a86f92ca5025625c86f92a925a0441b80ed03de40a436e90ff08fa58cc25e89471262124c88f836b06f619943cd884520c237841b4880f074a0b4404d80950042069496a80b322c10e9624984b90df207bc1d282bb048e0824b378810a0c32f0c6a9939f1a7d19961be846f06d607bc81486dd21fe11f4b1984bd128e124c88f884b0cca37841b488051016203c83087430492587a830d0290dba11f4b1984bd129227949a787b32ad61b040b2868f0d9e18bc818c82910d937868178de120020ca449d46658dba340483095b32ad6059432bc4fd2915042e36e849309721be40f787db206211cc176800f002e02e405e821f034a1b1432b8665021540c63ef87db08fa58cc81484bd128e12e40f78493223e0dac1be965f0ff221cc3f587f120563784819893b29e6587c3b5884d206153cea79874305b22c12b2fc37d09721be43ef87db205207bc937965f0f3e5a6c81a87ef2c3d597e249911f29e6597c3a195b316d15a6e124836920695a3686780b32a3d26ce25c86f903de58cc23e84912052433c10d95bb2c4601b4239954913660dac41b968cad2f0c8c402831aad1b13044a38dc19262086c7c58dc11eae05ac49d83d9065234fab11c7df0fb6124425c86f903de433ca8f96230166585624887cb049e0c8a3adc75b28ce581c084968d1d7e3af41b487a31d92217cb0a568d8eb6519c084960706f21244b468ebf0852227c6089613279e23aab47d6831d795a3624884b306f207b40ab8473077a0c1c10054678df243527ebc49d20d60b64a3389469e0b195462b90b51aa11d6e7eb875b1fae12cc1bc847d2c0e042475f8ecd2d0e582cb4183690f463b24b468849274e10ac782966717055a3642a8ed0ad0736ac177849124ce11cc735830506023b2c1de96571d721e9c3a9802f047e23e44e187c10b4618a47605669822a070a3add54910862124423883701da1be425983790eb6594c867951f2b76006400d80bb016659a4b4f85f329c2170c3d984ff1c9159a65da8c212d3610ac0678f691a4e203c8e256678da642d2b29c1ef092657f6add8472abcf254483555bba19e02e4a8f5529820e4b527ebcfd72c0e0424b0587f91da53f5e3ed84b30df21d6c867951f0032006c059940710e639247be8f911d261fbc1b4842b1fae))) (q (ReplayFast.packedGroup 6 0x252486288df260e5654a3b95db2be63da2a3bd5bd28ed576e40595f31f0e1e5cb25558da93e57cc262964b1292237c983935b0bce5634ae2c80f1ed156362078f82ab1308c41d7556b86b20b8425b87e32a86232c3c89136a93f1f8c07650e1892212d4a2190e101ae0374359895306ea0082a22c4131ed150ce437912f2b054fde4f288df0da6560c43780c10f6a4cd29d9c6b327ed02be9d38387028e0f4c3f18359096e44dc116825f06ea0b84b168491064e02bc24f849b202a327c59981ef2a9203548788791049a0df4a04831ca02b36fc87940af88fa130c0578949129a314c4f2890b02be4054608808b08521e5c15052cd85ca11ca460c1e7218a2474460893aa56b103c04584bd1deb4ec408e42df83124b32057c6d309220bbc4a48ef511be2794ac1954721b221bc057874f05bd42ee03280a2a02b12441b1824125693cbe071967887a70e1c0a383d30fa6405485d837928a250ccb4496071e5e35346448d530dda179c2898213230e176a797c3d3070e051c3e99015217650cc08496070fbe0de4a28851f2766124c0ab8f2f20d54ece75e8ec30ff61fd4b008ec51d924a7429a93b311d550ce25983790df255540c5945904be4b5407795c5093a0cd4ac6906aa1770f4c85d9444a767237c98350bbac66405423e86f90972516485d80f91a02576c61750bb89721be4a2c9015070e051cae283d309721be4a2c9633202a1f4c23e906b128e252448e88df13ca58fc19a833326b6089413282d905ba2bac61086d321b242ec437501587a61f7c3e98387028e12449d983790966514480a851f2d12581c0848ec3286635342898d52a86736ac76184732c020b5ca19929ca7670f4c9d994458212581cb19847d2ad63bec3fc8ee4a76719941e95237897226c607792ec8f53124423983bd049a47fa1e9c387028e0f4c3d494672c0e0de4a2894671362055c249968908fa4ecc6448d530dd648da9d9c9b12d1211f42618f2f928e25244a690c512de22f494e961893635a2423e84c3129226c446f94f29363251c4a490c511be3cba3d4c3d30f52581c259837902120e1cb478ecc8f5312441bc901487a70e1c0a387a9293e581c1c381470f52527cb19847d07a6055c4d88d3f1a2e327c16c81e7276623ac43c53b389262454459959106d6360c1de86df0466511410449b1ac6611f44d884c2a21b44344774fd78236229448d49b1ab12055ca4f963308fa251c4a490c513ca26c464482130dc21a8c443846920624eca4d8c49308261b7410480c12c9a26c41308fd6ab13527caf09588ac474c2428986af0ca158666568c7b0bce576408d8cb1018259e2ac4d63308fa562425e5601995a144c65955e1928e4314a4f96332c0257846445601ac6620dc4a3925102ae124ca4f84130dba082406089b1929a22f408b807b129224544a390c508fa0424b2696131df63b9416c8fd710160bdc12f823305a10f4e3d483d31a7e345cb338c4487a70e1c0a387a9293e58cc23e83d3098611f44a38949218a237c4f289c52b2a084c37086eb110e11a4230886d279e26c43488c5887a70f4cae2cd011a9a30bcadfc6d32aa3179c4e643d3ac6611f41e984c29e5f565479793ef2b3234a21e9d63308fa251c4a490c511be56540f3820d082624c441b8ebf1f1655441948f5707a624eaacacc7b2b322ffaa4fc6f909725714b19847d0986252446f84b90df251649ad949f29e73404acc8c2ea6b74d6c68b549f8df212e4aa4963308fa130ca2c8947106e4944b19847d01da130c4a688bd1292237c25c86f92a925a04209964b02be527aa5dc18327c5527e98385e7023a01eca5d949f2386493c0ef54bba04e2024169549f901e202c82e94078a7a419a984c5e70a26175a983cc532b32348a77cc5e72ab51ea61c381470f52581c23e8387028e1ea49838947218a58cc77c8878a60f58cc25e95f306c6586277cc947218a3be295ac3bd0786553441487b510d54946498891d04c2103c984506984820b32797cbff27de316277cc1091d7e3af420783632c253786348860324a10a8e04587970545271635186d304262ffa3d4c6f9097255240769681106e58cc23e84c3129227940f79459138a03e461787a92a092716b19847d098625244f289c510de1b4c32a8c45185e1f346f049c5ac6611f4261894d117a25244f288df0f6a1ea46f08ef88f5325244f288df09220bbc61790d92b06551c77a882d01860b7e3d482df138a1f0277ccd7f188a179c36990d903f2047441481310116568c66f4de188fa130c4a384911df20b5c2398de12be60d8caa64de188ba24c419493cd1bc20d8c4078ced0bce41a277cc47d0986251c48e8491065a098477a8c1102be56b277ac949128e07949e7836b12750ca622e832907ad26d69e78c4c86eb07c41bd90f085631b4c2448f0503f1035608096508163051c04282b106ea2f7c06a8d1f016226d4653837901ee1bb4a5d84b3041e4f4c0b58d9110920ff24dacd1f136a1be43f1807f1086211c2598bdf16962d3c4138d8f260e339c2168ef9219d26d668f8d4728ba363c2f981ef09660de407c89b50fa61f6c3ef8ef509261b7c23996550fd61f2495a4ef58fb6347c37c84b316962d3c62680cd2d1a501c73e8e4906d21fd43f78249106656524dacd1f0df212ccaa493a71a8e03e462686d3019a273410d968d1d1a) (q (ReplayFast.packedGroup 6 0x36ecafb8f3d07d2380414e963d9ebe202c7b343e98896351c6bc82611b7607344df8ca701ea4ad403283e9243e1f34b1e8d8eab3f1b74acf4db1874a0d946734da19b6236840878da8ada71e440378284ada342bc96a568180ca5a0404f56c380ca028cb40c0070205595eac190ab022d4e2e9c5829905263cf29c5ce01051a37fa996d32d052a0a4c707532d9ebe0a7c700475b86ca1d6a95dc489271643ba76fc2d7066526d603292ba8eb70d8c1d28491070e351c673875b194e03d476f89b52cae0de4b40950d0162362c045932cad030de45a78069050a1e441fe81852a1a1ea2b2bcd4701ea57ae6738d792bda515420b8df72683022c809c0b11b1526d61d283630eb63b7c6a38ca701ea129467390131af20de41fc816b031e061410688eb11de22f44da8379074a2d3c1c380b11b16022c6cd87a8936b0de41d2849100f6045c06094431369404e1d2836319ce351c130875b194e03d40848eba9dbf351c65380f519ce12445ef80871dbe097ca86901306f25b44996d6c31be5404e6738d79082a404a76fcbdf09223b7c1bc83f9233637cc6cd847300da0b8c081519b8922019cb40809e9dbf339c6a38d791dbe59023adc36323361d6c1bc91ab831655541fe879126591d6e1b195eb0eb53fa680d8e2d05323fa23adc3630eb52d2685895828eb70e946738d471af209845a68b49070e02c46c584170f2e40443fa875aa3370e941b18ce72cae57ac1bc91ab07fa1e448cd51ab86f25b440f78491033246ac9a09248ada3124498c9681849a5a02b2bc3a506c607bcb2b8d46acdf124412681610779595e1d28ce717be021c5a58b4f09220e1c0588d8b014e5b446bc837907f6502c966847324ce212472483012cae59bc31095330f2e1d7473256d184c21054713550daa1a36aab67c06f00e63adab66c14b0f515b2e3e98884ad9302246c556c780ce0692b62c41917bd5b0e1a184728f53124423987a902b647fab60c78706955afe9f4946311015af600481a4ad7709f41a556b9869e0d243c6806924f91f96abe87e48137441406b809aad6f003c07356b5aafa1f14ab2521780d2485a1d2c4bb07494fce0cc93f2aafb1f2cabe56b381ba0c6ab58c4b50fc658e446556af82de0f624e3c9c713815ab6882846f07795aae044868b0389458636e9160ad531b3c2d0886e874b4e9c1d256a3810e022467656a181f25a7e2f3811cad370ef441481311e0a43bab4cc49b08221302b4bc0c10f6a50caa90d0ef21b204c4a90568180760ef2a39d473084e104466f547397ae103c5d243dd810e022c5f243a5874a5a041ac8dbf06b20b8425b87e307ba1994a7494730f9a1f2c3e29105074600349025681874a02bc1ac90152cf740a47b456138df212e4b3d50dd86f6049c1de4dc18df203b4937821b219e1f4c41b816b01de43721d2c0af074a0d8c7be8dc12c1557f623e886c9b830d8c6df84910df212e48678dc1086259ecafe906186c60904237954d220a1f343fe920500720b3a6e0c4b90df236fc7b4902906f257f21d2c0af2d025a441d29061089612ccb058947218a584c4a688bd1b815a3e3fc86f523d321244434dc1ac2e2014407880b0ff20e1c084960723d10e96057849103de0e9422583792d1d0e960f780af2d0212446e083a52d1f12c4b43c4732d071be4add43a5815e40a4af583a51ead5a06262906b2d0d37064a380af06d611a41bc9633205257ac37c8f691f221fe4aa4847d106e3702b3fcea7021e3bcab3ec45309794d3e3e1934eacf3057c1e1566f8922564c1de566784820d8c18f5525886654923f3c7e700fd1f963f387e50745597e07b910cacab17aca525651aac6551ab26d1f52a8d592e8fa95e2ac8b091c1de563f848e0f0ab1cc4b70fce0d2cb15c7912a9157ae25c95db8df24fa4b409548ab97572c26255bd81ee39aa95ad639272e3aea8e7c7db2bc945661389554938b11ecaa349b185b256a243cc7d3106e5522057c9f1015d0f4e022862c828f12e437c9458815f0e1c0a380af086610fc1e98405098a252446f964b2b7a1e5c4a6890b01160a849ad826129e612dcaed89b125690fa6248921f239e0fa423941d183a2086a1e9c0af087e0f4c332c3590fc61994b15962c8ccb12d41ac82e10fc64f9caa49277226d0f4e1c38147015e10cc21f840508fa58cc25e8947129243144f286650212581c43c9613138a3b4c75e83d324a221b4405884d1d91199633280ed0df212e40f7847d080a10ccb19843f097a252446f894d09224564afe43d3ac66333469f83d31a994566248840508de0e7cb4b80c12b06304462987970116179c8ac95eaac33127caf1560188fa5a2a983c947218a578a057d3a7015d4ad62b4847d26b64c1caca80f7256951de35a86c10b8d4ad6ac683d38bce4ad2057c3d328ee02bc1bc82712ada55540c787e304e212bc1ae95f3a9320d2caf0c2e7020951160af837b297502be1e99477015e11f4a2288e311be239c48c894913de130c22c849b188a345c0af90d9019a20a417b8233078551161ae944526b556f623e8d7f260e126cab15477870e051c05783d328ee5784af995bd2d4257ccaca80f72bb557ce23e8cc31822591463555e183164b54077958d2b7a576e04585e7023a22f44a695bf88521312aded6a1260d56366618c112b7e33b2a3bc47d0fc656342b484c3128e) (ReplayFast.packedGroup 6 0x2ffaa19ccc3182231ac24382d928665662aa6c4ad2a194d3e3ed934eaa4334fc64490f729e55436245888b09b153ee359862c8b4f4d6c64f88dd094a1bb42d35473822a37daa19c8c111b94cb69968e051eae0a5c7c353f7885628ca998c6f921fd1e063c094faa56b178c8fbc0f90235425e3759096a2230b841aa831ca1ef128cb2550f1a156047a80ad2f100725ada484cd4701f258ba46ad32325e201a420147e58946556a150d4730542339a3c3c2911ead1e0e0c7940e8eb75a44673842d17bd1996248824d2d650e9625584d88543105c2168bd68137026c25b82a0856f1224aa342a1813612641d28387095a12e42598d47194e35e415b8405010a362c150843f17be570c0b791f68543026c2568387056e02141d28d470972329c07a84b31af2339c9a082610542029c70094551be50a861d2809b095a351c2598d7904c20e1c9a082b7010a362c20284b9194e03d424c879705422424862891d1262083410993ef066a0cb40b586e11b220ca441b9262856f0e9404d84ad1a8e12e465380f5096635e42348491070e0adcaf58241077a057c5ef816f2d9e45ec0848eb6856f0e9404d84ad1a8e12e465380f5096635e423484910cca09041de815f17be05bc1b1824109220b2c15b875b1d6d19961d2809b095a351c2598d7919ce09841c393410972329c07a80b11c025b0c75d43d5891243ba15bc0652c6909fe07a964081370e9415b827f169e2d2c1ea809b2662199204dc3d5056e405415b87e307aa0adc170834f04fe0e946bc87e501362d2c5a7838701624cc46c58ce71196022c3cb91110f0e105c723409b96962d3c0f792b521e209cc04d878318991f9615b83d50fc644da1eac359056d09fe9fb83d511aa0adc1ab87e50f1a09fc8d8904d21ed1f9615b835707aa10bc21d88d505c249f43f288caa7ef0adc46a83d506ae10ec95a533185c21244120831d1b7e5ad26f1c0f72cad36766f18d9ca56b07bc170963921e64d8ca89807325a9235615b83570922235426d4e378a5e396246ac8d5056e0b841ab8349226e1fac99a904d0fcb00546df87e4922312249fb48d587aa0adc1ab81ef226e124426d82e10fd657721eac857056d0c161bc83f8856f0e941c38305056e10141ea89111a8e38dc65384a5256a235271bc2b707aa38dc959c4312c2538de95995db07d65b44aa44911887610bc95993e9111622021eac2b7080a0e941c389111a8e0f5465384a51c6e4ad621f843117be35e40b795c311da02142938d8b242f022434581c2a3ef23b4044912b8d16149c0e14e3787aa0e9448882b7060a23566a38ce7194e03d4248962f1b7e3af41bc843308e62f7c8fb912a90231a8471b43d5874a244418282b71a8e20441c386f907aa362c045828b2c06086c7018d790316029a408c3a51222339c46a8810a0c3019caf848d5874a244415b843f17be0e1c1ea8d8b0d16022437c840511a9026e237837b013523565ef821b219e05ac0e188d511be27949d3824109223134830919b891254821a8c83706a1437624486d328652d260608b48a02727bc4384dbb843601b48674db18922058406e820093bf027c978803b0401244618284912435227e7aa8ebd06563dda3c1c241092212243c1969b12211e0e369848908de5534b4b91048eb74374033819e8b431e743a143e988de0c6a15bc305074a124426a8d4707d2168415b8277113e1d6c1bc8911048212441de83a509aa2d3c1c394c90f0636443108bdf0d0638340449012913f0e9418285a10482124415b8379077a0fa413b84d51a8e2d3c1c38db1113e329cb1a80f51b5611cc8ff814b016202823c1c1ef06f25b3215bc5a104820fa424884d51a8e0adc16a878722fe01bc039821713bd0ade24884d51af2168412083e91a8e2d2c5a78069056e2f7c3c18ca72c6a03d40b78eb721ba067a3c1c783042e4884aff91048f0736c4120849121ba5b1c37b8783219d36c61208491007600e4b564783a9aa47fcb1442b787d201a490b85a1056e459c24884d51af2351c04e8d8b2c26329cb1a80f51d863b447648ebf07a214e475b81cf1d8d16861f4849109aa351c5a78ce71ed236fc2d0837908e61e0c1fe8791050a01bca5c89df9d7a03d465347839ed216841bc8073050a1e1c7b9829b053e3cfc701824d2662466a2d0c25f050657bc3c3829f1ee50fa624884d51a8e2d2c5a783e904820b2c16685a11af20de41fd83f912220ef43c190dd00ce207c3ae803b00421d0c0f992cc8b43124426a85a117be10647b447a9807202822d0c49109aa351c1f48241059a0b2c048809d1b1616843adcca72c6a26aa2d0cd47297a36444ef80f90bce144c7618fa10ffe57e21f4c49109aa2d3c67396031ed236fc7aa8d7905260de41fc8e0300ce466c0c287a8860b1d6c18282ad26864acc1d28491070e0fa46a38ce70b420de421983eb17be021c6d88e171c12366c6fe864508e63644a648ca7068603d46f945a1855a339c6a3825f050251540398217194e03d4a8695f725690fa615692b3085e134c9f48880860b0e943ad83e9086210bc673843317be021c1bc849105de0e1c6dd8e011b36499cafb84731bda37fc182802f052238447078753101a1fd411f8e0b1c2623e42d087a713861f026ddc75b07d210bc2188433070e36c605880a687d30d8c6d8875b074a0d946a38d7904c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5524a2985cb032a0d74a11960720523da49fb80d52cca059cb1f50298d423644b658d8b0a263e8a150c0952dda0e1c05891a52052566c15051a5810a02543f19549106e0e1c058949f096a1be410d816b013652f40578d911a3e457c6c586e9262619fc2898c4d0c9e5664473898ea05340a4b73475b807e170a0c7d4f3007a0ef2042d35b012a46942578387031e10cc21880852dae029c7018e19101e202cb478e0b1c1e1a84706854b2a622f920c7d35b012a46942578379070e063c3f180b10b9609c4ab6835d07f60d2cb0395c31092119417481a12452007cb1f8e488b97029c3ad96a2831f4d6c04a91a5095e0de40578ca70fc6172cab6835d031e57ca2e5c0af070e02543f18b4f0136347c67385cb268231340668de2a6b702548d2835f217d485e0ab9369288546969d396ef234a101404d92171a2e35e4b7a935aa42f4694b7796f1080a026c1c380852de6485c65395952deb15a4b72d10b2acd485eb7284a32ace25244a588df0a4e56645c18c5302de485ab79cd1f176a31ec691962908fa15a40b7868b0982236c0e156f1815e5b9465356ef89160254b62c35f243559eeb668e02a34b4694b768095070e02c4150835d2d8a59ec6bc56c5812a0a841ae8f69205340a4b6256e5adca3132150c2a1014e5a8eb518e04a34b5bb40578ca7015e4694b72cd7901365b9468f56ed812a5bae25b848b2dd30d7c26a56e7a05235e2b72d0f72b3138b614a8e2cadc71a9432556e1823e174408b486b85e221aab6fc7610eba0f0ab14d629176943261a5834d05ce4322b6ec17502de32cab6ac7390e62212ab68c52711d95a4634786032d0713f48b8540f8332503ab2dc8271b1d457e413915e927324e44ee564b84a60f0ab0bc7911095582e039834cac0f08bc116834aabe709c4af955c384f6503c036834cab1b1bd44435521892645840b29368a9e70ef4b1f8258a44b09d41a651598c061a3c36d84fd0c5524260cc81950041169e1bc915887c3128caf143a18082010c1e14095813602541d0842f08620da421983872dae380c04280a687434e9c1d0890929e6026c04a838707c20da415682c505860ae414595210df212e49778dbb0436547c00b8019017606942d3880f100a5b548d392248b4f026c1c3888511061fbc3fd87db0fbe1984b6a92250b86265c2d381151f75548604a809b07420f841b482c32c962424a798387021239ac6f995c3010a5804b4845a79c1e383442c8e1487c3026c1d0964b121253cc6df8e7d1d7a4894b0586f9097236ec10d951f002e02ec0d283dd8db646721d0c4ad012a122ca79888b07ba07b410083a108e65a0cb0b43dd895a222cb2d809508765afc245921b087a026c2d381ef0df203b493796832a3e36ec10d87fb0fea11cc003809f0a420e7c1f086610b0e56341ee94339c1e38041488dfe8b4f548408485a71d7612841309432a9e7025404d94f32dbe0da415682c505860ae414596e1101e2014b6e83870212581c75d8ec91be63ae476296d11d955b86b6e9616adbf582cb6ec6f909725a32b6dc005020d5b5e04296a387ba5a8c5d254f38136025421e843b095a5b5c26993a72cb60304b6696db25de37cca9094f30b4e021c2509432adb73be491056d98df2547ab6bc48b24355b5673d8e891bda39e47428e8b2da300a43a6823d0a9e23dca87c9b92a1d48969128c21019e349ab67c007013d5b369788039001e0392484c095013602bc21f8369121148960669224a27b1b7c249913cad972f7c3418d90a73f20fc9cf56c98c161b12b22c49302c25912b63c47909855b0e47696b78a4e0702b50cb6516d200829b4d63f26d20ef2b1fc3bd0ed60f0204ad3a7012958d625883faa7e712c49f955af86f256ba8c9c6f50fa6464a478c8f108bd5536060914a85f703443df82faa9e72ed45cb8ba5090e0b6425295f9253a22dc48988ef26f3045c17b89212c6938ae9bc8116812b553404a8c4d015e2e0c617849d0136308424383870162314c04484c3129a22f4b50426582b658fa04ac6d304ca38ac85a82651c5612ec057964b012938ae25d80af01360e1c68094f3019a237447190c5117a2f0c25d8e2b01624bbc6a680ef2d6b022408b4e2bad12578c644426581360e1c715954d1a8e347c066959901f2238c45e811701625a42131c26504c65032b59c2d905ed5ab6032809e9c5738ac04d96971a8e347c2439599019a0b64471891905ee08ccb3c569b8dd245744c385d90d5e192ab4bc4ad28af222ca2b4e2baa9a38ac04d8c4d185e02bc5c1882918420b6491e8c57070e592c0588c53011210ac3458f691d7e3e447028f85100a203c032861d014200e42e15551a1ce130a715d54d2aa238acb258095105257aab48d6c917bd487e73f8ebf243e3be60029232812b026c1c38d1f176a127404a8d2301123be425c86f91b76547c00380a10856381277ccbb51a46022463d86ed1df1592e07792ef2c0d590687390d8aaa3026c1c380af1a8e347c36980b11b1603e4aa85635851e0cb2b17c6db0b7d58a60448d22ac0710b40e1523d890e505c91e9590abff1bdc0ce821eabf31294862891d04260ccc37096caabe30de4a2855ef86ce4ff2af5cf052b315796b2982f69c5720a404d8e2aa027239c80955db819a595a715cc2f1e0a53ca713d5e508e5386e7138e1b053638aaae1cc7b019a) (q (ReplayFast.packedGroup 6 0x1274aa8500788de11941e250019ede58947014e399c724004803829f1c4938e68158e39052a38ba815c297052640aabdec18d0d2e19b2bddc28d1e7d5ee607a8af4af6f0ecc31857b5892607b41d7d11f075e11cabd9c7970aad41a621f9068af631b9c49e57af9052554623e95512bf95eb63cb8866af571b9c24f97a98e0a23a410957a78d0a3282bd2c5ed18cd5e8e25294eaaf43318c20b8c96af3f328cbced45d18e55e6e2098c7099d317b467453cd89424f32a4dc6e7093e526abccc9d5130e191abcbc68910c95e5677a84c4af271b8c32355f5801e57d2a46c7bf090e5232bc8c73f0e6a212abc7d1f52b4d5e36ac2910b2d8d5b8eb71913aae9b0b64197572fa64e50d492385c2aa0b122446f89e52b065414060972ead871a0c0b896c32ab10e961d2974cae23491c9c48200acd7123cb88427984f20b4aaebd66b2bad483e247920eaea7128cba9543f895a50fabc5c1590c655e263b58834af0f207c41a87272329525e36e949686870d0c1f857858dba081a9d2c48f2749040eb9b81030e855e0e03681a0adbb5bc4239566badba59aaacad59519be335c2038ce6af030db416c88b482ab03740aa8200aee70fbc22356f187e65dca1fac49b2de10e96937848f074a12e437c821b07de4bbc07681ed2ee611cc1a2836124ce0fd410056cf80ca5b3c082577f9cfa380c0878ebcadb7001cb6d577d839a086abbdc007000a0412bbcc28f1d7547ae87f91ea820747ec00d8102aeef0e14239577584ae476abb9c12b2ee1091e21f8247012e0b2abb8c82507095dbe894976d91d60f82bb5c36d27db128c9f64de3819a021c6f1575b846a339aaf4c261082e57a49e6570383ca079c5ff56ff8dbe0554bad56d1830a5c0aa1fc43b287d0e2e0f296ff071607f2797c4951e5d06fe0df96d1041955be36e849501ba55babb4c0f52ab5461e8c39718a01b102480657678dee4982bb2d38f286a491c91c93890b955d8e11a8f52aec308d479f575f9cfe491c7a0575d88ee0e6abadc0df04055d662328208aeaf11dc23c8d0ca53f089494f8268aeab11f443746098c121b12b42c6bd2d095d4e47689352d5d5d4616c847f11655d3e367913aae9b123c8b755c78f9a571ab57c36d08165ababa5c48310e15d2622080a8ae8f129c21a84d8871f2454459838f05f15d1620e964726e55c7e301971eae87127ca6ed5072bc50f5e1b6849b2dce53741eb574182761074787564dac9a578a850c69d21415c1e85592b4addf1204b8350efadde43bab9fd12912925cf620f84c4ae77091418f56f1880e5bc22d0c7a10b415ce624096f72a8d5cde00c801302055cd600b8011020d1c8e2468722ae67102c1ec57318db61b142d78632ae5f1ed418f539d89424e72b96c1310c6559ce3419672a28345049b952639092498aaffd72d2bfe3592b96c41f081a35e2b95c38107f55ca61b68398ae4f0d5413884af226d5c962b380a0ae470e0c2395401894e5002b90c7b5105221c2b28c47b2ca15c7e348862eabe70db420395f2ae3b10749579372ae3708ac11682ccae3316342f185d8aa7b1b4ca9e525f89ca497ab8bc8bf09895c563f1834aa8970bcc49d48c3a896230ab89c0f727a547a625991e8ae2310d426b570f8f4613f434e8588abff104c6ae52ff896257fa1c5c39107164bfc17b56ff88fe5bfab86c38d05ed497e031925f26e95c2e0b5834b087211bcab6570986ce5c02b5bd6b711c15c1e89489492e0b107c26052c380824b0ab7ac4892de95c0e1bf956ca39f181c3028384868b0d148e75701886a02a2b7fc8dd11c624ec48c8388adfb03bc9c3438988ba0e2417b413f8d5e191a09bc137027e227219ac88b293d0cc619a845906615bee06085f309fa5be63da85c2ad4b17ccb5256f791ce27bc887553daa7a443ab7ac8df13ca43bc1ca90d8ade7141c3b756f1930a537425e56ef872e4362b76c9492dcf126c260512d89121b4c46f89e522595b8601d8168ab4f128cad356d7905e57aab65c727106944b6ac1912d10dd5b16a3193e9110d5af646f81f8ad47012c994568f807600440b453ed82fa1bac1ec93ed042158a61af84a909ad57ce25e91010731570e3ae8834ab2b56546ae841b1af15656204840f1ac954f64f690b126e554c60048011013d508e36993d8a0271b4c24490132b05503e00c800b01cd1e1e3c38f86a7ef13c4275862aa6d3010c02083bca6b703ac74953418226380a77bcea91c8a043c77b515f85425af407450eb88f20bf22d3c43f0b4d40a60668ea69df30d3c1a5806f20990a86007800501d102c600d800d01c9026e77c904c812b00e4a9e40858542025404284b5015e026cb7782a1080a025404284b5070e43ac37c92ef0fc602c410d80ef089655241ae91c3205213147bb8f6d1292253446f88bd2b324e9c5c18c530b9a022408e5029812a1f8c04284b52dde0a84875844b06ba581c37c821b070e02c4aa491c325de03fca4f809b169e457c81494d50c0619848d2c50902ce45c2895c0c1010e5b82875d6ef2349026e1508095010a12d404d80af8df21f8c875409b81365bbc68f80af176a11f41508405012a021425a83871a2e126c37c80b104361304b148d2302d644ac4a5522989165b122e5c6db0b8e1b0431942a1812a0a841bc8085281e5324b7684b503de0e1c37c92ef293e1f8c8d280b10436) (ReplayFast.packedGroup 6 0x1cfca67912f010a20bc41a869d03ea007c00684eb146604ec0b48f1caba713ac7ca54cf89d661847ca459f96b2574c2f4859f0bbe533ab17c7130e1a43fa2cfc59f0bd2122434c962f13da42c4aa3562f8da644ec89744db8916136aae9c6990b3d533e5b486db299d3aae37287028b3f167c2ef87211112167e2ef84eb0bd207d4396801f002a003439f801b2c5e5a842cf912f01ce033c042882f106a3aaa897c08516493ab624488df13ca5aa4ac14b5d91be2794ae94b599d5a2d745ac86d330b2267c37287050bbe58bc2f08b528b3f167c2ce90dc9d5f44bca854ead96b2369627584f10daa36943168da9905204c41584da589d613c4c134b59891207d400684eb003619dcb7c8b5316b2039c067954711be239c4cf89ef2abe542c5ae8da90e2e1c4c3868da521fd36a62758ead1b521674c328eaeb0bf1bc487f55c9905218ca5acc6772df22d4cc2f84890da62d643468b5d0e0657244cf585f8dd22d64346985eb0c71c5c6ef9864adf35be4c3186ed153207bcc32985eb0c7533c36b985f8dca2d72b7cd6f90bbe618cc32985f16b96196385871121fd618e2ef86b930c62d7438b8ddeb0c71b4c27584f10e0660744cf882911be5cb41ea56f98da613aca6786d716ba5be438158618e2e616ac2fc4eb0e0e60744cf882911be27941ea95832a1604c406087b50b95533e27784eb299e17043da985d81824372c2dc4eb1f3d58be27784eb09e21b6c315962f0b8220a43da80c1202561664f288df09d6574e86c95d307a9615e27684eb0a9a14ec83951fb89da13ac2f9858087cb47ec08343df87ca0f7a94cc069253153ee30194fb27a161562479418b0a71b6482686f30e3961462479572a3bb1d8c9184f278ea2477231fd8511f7a3ebc29a8fa28c7718ec793863f1f5518ee31e863b1e616146c288fb10a723e82c28c54b0a663e92c27c6d50e354116822829b204d613624491092a154d4e9a9929aaa47019ca91584b852e01548f858498ace407a8eec03123b945468a88700a6b3015c01381b7011d4d4e0239352879f0a4c1e7525f844a497a0d9c05303664d62c23c02b1fe961163a5854924e947762d191dca6b315249ac58438cbe4df2c20c069007a0aa4051583f8bea03ac3fd87f71d4d60f63888652b0771da48665839891e080296bc6db25ae18ca8f8c77723e160dea19829d052e3cf2c1ac49f0dce46da7f2c4af1fc95eae07b85e92f5560ce20996e6b0631bcc255821aa28b1d648a2582fb05e60c472f46678cce4ed27f4cfe905260a347115831a0f2151c845582fb05e399c2989080b05f14b429d8e5693170194050465193161942c16cf411eae0a3c702582b85ea3842c14d5632149609e36a862a9fd708d42108feab04b123cbc258238d821adc3155515b00a5452c10c6db0c5545168a284fab03f05bc25182fea19b1b5434690ccac2312441209610b03b1b4c37f914f21b15be64cf88df13ca560ca8580c12df1606e1ea91f504214f161bc8433278960664ec95fcb02f12d437c92ef0436060c06a5815898246cc3835813880e12fac08c4b71101603ebfb93b6ae0b11dcb8253bb81fa4eeac06c6e30cf61c0ac05c48103f151ee36e947aac43128cb1056d188725b42132c43f04c952ee0a694baab830ba4ae046558d961952abcc6d52af1533601994cca9af1204a6b52a580664a92a13c47f284d4ade03092b693b7138c4ed545380ea514a957c47b255d5c8e0f89722b013121c436412f830a04ba957d2af03f54cce0a59332af4703d4bd15807a25e5052aacc49f2ab1478624f91e0b00b003c00280e4b00718bc3168833008a143ac00d1810cd50bae17587b2afff5f94bf3ce532fce3992bfec6c10d6e18babfdc46908c20efabfcc7072fef46cc26257f5802e0024074487d89220c7443e8320afe71a742c357f18b0613ac27f8742a9e73b5431851fd891647f21bdc00906f6054ca79516189264582975c60725d55fbe04481c2afdb380c7b982971ea95f261be97c8ab5f07bcad757eba79e267abf4c47b03f55f96bf2907f0a624222bf3c52f1cb55f9629e854920e94cce3059332afc71a1461457e1a146318426257df83260c12674c5ef19d1562686396c68abb124cac483c1077e08ac2ae57dd88fa369abedc16b05fd5f66115822d05a1428621f815f21415f1611597c4afaf033c5f757d58a1e002c3a157d398f21efc65757d186f25f3e25983f8a5d70dec975533386f64ccabe6c49f09854da69b480e6af9720cc1df57c9906248023c3c7871e814e8e30c93a2af8f552425c91c30435255e4ab81bcac1f1244b0757c5845a0b2abe1d085211e14f473057c19e820bd47c457a1880a1302630d7a10852104c630572b8966210cb9555b582b601328b5c6e722d54d0675f8f83022239fa808d01126823a140878e0aa68304440898deca03f01ac01e80a2a0233b1473581151be53fee75e93411edd0bfe37382ff04213fc606880cd17f53f9e24f96949fcb39244434fe3875656d2714c37925ed388668794b718792e765ce8413173d386e7108fe31c520a4414e8e1a9fc7388414f82951c3538a670e82971fc538867108e29051a0a6470d4e29a0220a3c7234e219fe23f9c1498e209c3f3fec70f8291053a38a270fce1f052e3f927fdcffb1cca0a3c80f57bf8d121a145d056259d0e3ebc08a8e0ca057))) (q (ReplayFast.packedGroup 6 0x1b7c89880c126cf171c40385c0a2630b6427784eb21d61ed42df85df23ed442e23e86d32b32033446f838b1292559a599c2d901fa4f0a592c1d514da123c0428b3324362c940ea8a6d091e07b439d872d003e0054006873f00360d7c1b284d309920d9c1768aed04ba2b1c11a8473070a4dec519809f010e37fa599c085164a1cb40068b3306ca0d9c576825d22622b1a599c085164a0754536848f09aa129c885840d1665480e3f1834ea11f480c84750e7a1ce369a980c43b0151480e09884f109d61b74319872d0e7e4e9c41a51fd885e4c0283dc48b20f5456e25c94bca28b3e04702853d1f0d450e2988e0ea2170e1c396873f106a20bc7c6509b86da1034a38508f83aa29b280cc41704c24062840c4b92a3d41fe23e93f4a0fb442c0fc507b86f210bc1e050758bc2521a81cce19051e3d9a7cac7fb01d93cb6b8c915d11b93c569c5982c9e234e9451c4eafa74a291a2cfc10725dd05ce0b986dd14b105ce2cf8b4f09c205ca730c5f7244d394e160825a96a750545204adb8d7e1c7252ec3572285167e44484e10e4217d42fb8b530b3e3a4c06780d114ba42dc56d4dd181f239aa2cfc7210bee17d4006801b2406167c0734dc781ee3b4a6d2c63b1e552d7625593668e1f10f48fe44e189c2371c2998da516ba4e543874b5d89c2371c29c8da516ba13ac4048f989b8f13ac6d284ed1f253696270852d0a8a14fc27693951f492d7627084ed09d63eb42968f9e90ab1bcc36c871c8e1f13b4275870f20ee152c839470f8a7214cc83e44e189c213ac42a8da51b8e1c3c1638b5c9b8f374442a84e11b8e0b1c82a4dd19012371e6e88dc7101e41426e8cda50a5e13ac7cb4dcf896a52f26e4c6b3098d371e84d8da50a5e13ac8404da589da3e8a42ac4ed10aa3e8a5aed0430a5640e242ac5290e6a1cb43d284eb1f7a14bc7cb470f8e1e41ec297908e8e1f14d4295907e89c313ac276870f09c21c54404982e8e2b5f9429d85510a8e41da387c4e10e1e202438a885496b31bd4362471589da13ac38a8a998a5a14e472a44e196ba138243ac0372289215627684eb2fcd1c5672787138a8a3972387c4ed09d660ba386cf971f4614c470644e189da13ac2708e531cb614ac73044e189da13ac27085370a8641d2270c4ed09d641ec2989084872b1b540ea839509c2617a2cfc3950db2619400a84ef09e21c3c36298530de63b4c07b8a9889c307b452e85f70d7e49021cac4ed09d60e520eac4ed09d613840ea8395872a1c346e78dc90a56167a386c855072a13bc278870f0e2a1c3438986c48e2b13b47ca93950c7d1c3e27784f10e1e1c543624855872a13b47d68da50a5a167c7e34395aba613b42758f9f1f26371c299962f1f2d0756270852909da13ac757939510aa3e4c7cc853d0a72381c7cb81d50e0e267c4f290d9072a075c42d8f7e872b005400680a083ab44bc42a84eb09da3e4c2708eaf272a3e6429c8f970a7a381c0fa838703aa3c4409d83951466075c7bf41d5803e00340ea8168872b0e1c396873f09d60e5441a8f9a90ab138475793950a52005442a85310a5a14bc7de8e0f10ea3e1c5ac80c12b064a4c46f88e71e2a267c4f7870721b20e548974b5989c221542978eaf272a14a47d8852d1f7a14c470788751f0e3f3c00f8015001a006c74480311ba24a4c8eb80a11e2a3cb40d5812122b6267c383912f2d420e1c5ac515badea456c4f290d90eaa13ea6e8c5a310063f2243ac015001a21d242ac4e11d5e4e5429484ed002a00347d285490a8a38247d188551f0221d60eb80a090ab13842768eaf272a3e947d685451f4613ac6e884ef27f64e8c42a88751f554fee2768eaf272a3e9442d8fa8a72b4e547dd93f7901a3df29cac80910163dba7cac53f0a563e8a757c4e11d5e3694276880b1f2a14ac7b64f9589d63daa757c4ed09d63abc7c985351f313abe29585411f49369627684eb1f3e14ac7d64b5d96ba13b42758da49c6f152471b4da59b4a393c2998e509b4b14fc2968e5896bb151cc2b4b598e5a1cfc41a84ef09d613c436d86330b8e04c43da8eaf07a92b861bc849127f527e6c039584916710ccbef461b9e3a0ada113c227045222ca30cc3592669167ec318dcb2c5e3eea270cb5909c21a646d244e182e62d64270869d146654f489744e1a99e05ce2cf86d3215213840b98b5909d6267c46f89e52b06542c06087b50be6170a270c61909c2267c46f89e52b06168ca8544e18b3e1b4c85441738b3e2d64369861b0c322d6436984eb133e268446f89e50a4e0f54ac190d92a1600d479388290f6a2d744aa86770d3a1a3c89d8a2716c22c641ea81332b06030409889f909c256640618ae11122584402881732c062afa78ec0cf272918662cf84eb1f2a18642cf95d31e3a1b4cac188df133e42a230dc7050dc2572230cc0c130b6200c06780cd16b217cc2cf95d31e3a4fdc3598b590da613ac57095c9133e2d742bc869d0d1e186c5138b610dc65be430c9575157e584458c56f9810e381aae4c4ed09e21c1c38293b70d121b9c5b08a272f7a2a829fbd5c902620f5446f88e7133e27bc38390d90cee20a49fb55c989d613c4ae489ed12fe1c1c33b862cab9313ac27895c921b1574eae9985b09d61c3c38a8dc721fd3c7678e94cf8da61cb439f84eb225e021489d883513da18c4858813107a93c762cf8b590e5a) (q (ReplayFast.packedGroup 6 0x3d0e03890109e233e8474181151c113c0e03580651f423a0c778c1111d853bbe0358f8109ba4d4a776c06b25913b7615d98489ca700f47294edb9db638242968e069db7151c29d8f929daf1d1c7234eaf8e9a391a728c4670c59168600697c50b41391e195805b23e1391607b8c6c825b00ec03381c7014104a6094812d08c2131a721c5e92151379624f847b0d9a558c0fd4b618c061a343154243801a0c8418e80b304852d4e256958c968f11bc23283bc9683012c993933526512ce67218e470a6a3912594c41b09892c663228fa29623088c3ac803728192c1623d983295fb12c40c584332699287e3658a1e95ef11dc20e84c095e711f49224ad78de221fa565c4b311092afe37a93d0957312a41ab913695633d947ec832b1da12ab625593d6954f04c40fc4aa1a0723d4a549ce831e860bd47d34a8b819a3a4a542c67b296d29fe89d867b277929e6256888094e712a4b744a67891e4c0a530c2f5208d294e2549146949b14d42a78e4e94670d9490843958dda461c94e400d801a0e545194a47891645ba520c48b23f928f624e84c2947312341ab93a8944f443410944d5891e135250fc47d2369283eaac8a05a18e369a4ffc67d236927360b780f51d6d22e6366847b30691f96365847d30691cee29e8e5083ab126c8dc40b1933a1bfa00dc58d0c864bf200ac9711345003636580b103aa07b436f9331225e1bd400697ab001a006c00a81050bd22a9c8dc980f093a126c2148a7f151629cc39ac7e32931075605881ed0d96075439d873515411cee00686dd08fa07b487f86f516c260344ba899f144e2794871913b1631075636581d48e6b1b74998472d8bda60d2278c2e109db12dc90144eb883e20bc41b981883ab02c40ea81ed2662003437285e10e0a267c4f284eb09e257f489d88292f562a140b2863283ab1b740584173a3661302058c1d5016200340b98a6709c2267c4d489e512a21b2c23e913b2bfa60cc526882914a6057c9e2910b09222d4c5304173816200340b98a5309d611f436598331292279439641738dea13b427881728e5b44ecafe8a4d10521a44ace44e18d966032142c5e10e0905ce0c98de48163075400689ff08fa1b2c344842b02e61b9438189a912a2369c05881ef266105ce00686b913fe10ac34486cb08fa1b94381899f135205cc4a898330982294c24e86db148e298487985e1290e29020b9c9e503aa44ec52640b183aa28e200fc6ff275e267a006c5e90e6a1cb400a800d003602c4588810502e61f94539801f09c20a1453f80f91dd63b741308a8b217e096c76b95350522028c2bd8eee803f29cc445873b002a003400d836506be0bb453c8a7f01f21cfc00f809f140a021c6f9473f8d9a273200fc4ad003e1cfc51c8f1103da123c21e84372eed1f96372801b002a041439a872d001a287c1b2835f04b20a143f28ab1155a03dc94e91c711d623bc55f88df117a531408d954d14791f961af8365111603dc549811d0fca556c45b88b9094a431446f8acb15e653148cb8ab9141e4f4c57e4ab9886e3aba549cebb051e0a5c7a2880d1db529661478f44943f005400d81052691138644584ad0fc6550c901834d24ee11c623293fc82e72c44372801b002a041405885e915722a4c07b8a1f15ee05cc75e867715720054006835915ae11c45a084e101462ce40458df289c317cc76244718d920344a54870082e717a455c8a1f15ee03dc2708173167211c41ac8ad7160a22e445e88df298a29640f690ff0dea2d1c4d1867b0e023c0c36485f316812c162708b39023a046c03d80d123f62d02238c1730fc612dc1a7847121fe1bd4776867b168d287e07b84ed09d64a7425288ef2ab622f403d80870116046c50f8b390d3a47eca7a8581160a2d04406963b1de12c460f793310dba45fc25c86f90036222ca4f951e89df0d64a8f40b18bd2005400d80b106ce0d741b1810715ee2b5c27792ef152513be07c86e509de13ac94e91c711d623bc5a088df117a531408d8a5901821b7c9b340b18bd2005400d80b116222ce434293c315260414a568b28a78707bc99886dd22ff075452c4b118f462c4404e869d29e92c462f480b1143e1a24372917f03de4cc43638701133e27940ea913b14b24e9c588517f8bd202c450f86890dca005400d8a93020a03dc5948ec5218a17cc4ce8b410d921c02594d29d07c22bdc59487e3292102c6445970111165d2400a873527861f8c8bf801b020e486c245872d0e7e20d4247848d0162003412e801f09d605a4b1b87f3059e02842bc8630a787222c256956111021bd4bc8539581f25c62898c70112fa535a897c1ed0dbe43fa885c4eb09e21b6c319508f885e1362725c689303d2da609d81c0969f12b42394b25894a5da2582c4ed09d616043ff94f495db123c90d4ac78962062c9a64a6d900a1fbc0764a33946644bc1c38b25169e423c396873f09d613c441a8b0503aa1b1cbc58a6c94672c945a78aed158e44bc20d83870e5a0054006873f1466027c0438835089a20bc7254aed95da44ba582c41f105e11f45824aed95da2c945a7847d211e007c00a800d003620bc20f81d514da42e4b5086cf160b44ec9ec89ef08ae5752576caed160a0e1c396873f106a20bc7bc4b05964a2d3c1ae8b05093a0b648858a6d20d60b645928b4f08fa13bc2758949129a245445e959116d2) (ReplayFast.packedGroup 6 0x3b5e005801304563b5c17a8f3f1bfe3d1405082c70af2448276bc00b002638447ba8fb301420b1c2bc8fc910be3efa52dc0d10af6118452d8111021e3f44116800b002608ac7b08f3f1e7a37fc7a282c70142201c3fd8f490a523d2c76b8f4c9ec30bd47b04fd18182597caa78abc9ec308b4005801304563abc05097c52cca0b42757c22d0a521e8cb8d8eaf1ec23f247d9874d1c8e1fec7e84eaf900e1fbc7ad8fb11d5e3ed252dc4b1095e5cdc253822d0016004c1158eb91d760bd47658ebd06d2562440387ef2fb23b247628ecd01424c142e68ec10ac23b0a4edc405045a276c52d97d1019a08b41189555146a08ac0b5819314c61bac84c966d82be0ef2ac4c4af2e6e20047655099819a122c52a849f2b12084252dc57b13b6597c066822b1492426404e8a5b2cda071c0c981cf14c619fc7a383911e2559b62029647845a08c4be750998af6276cb2f822b045a101416897c504625554b2382f5213259964008e10a1330454400880d10164262b23c013045600646ff810f020a3ae2a88c22d04621b7c96d8207038e11841fc49db818252222bdc57b13b52966253848f223d276e1e489db2f162964a7f94672c8d53fe145822d0016004c118822b2d412966bc5966d019a034414580c1045a08acb238433086e0da425794ff2f1a045452c880d100e60dc7e482f51e912966116822b14b23d6aa7fc28b001608bc00982310146074cbc885f32cca11cca7f9510af23522452f5665a5b6125ab23c0d10516002c009809f2cca5ccc25384cd2c8e021c6cd911eac8f0304b23914b14455e36116822b286637fc400982aaf170a2c00580131e46495c53a966d2df2027c50480871b365ddcb329732aeef129cbb4c4cd223d5cce145844cadf310cc21b8acd15a65bd624f847729b95a86c169555013d495ea64946705161cdc116800b002608ac04f8a09010e50cc40687f522da382c70985cd1c113c8e1e489db9ed2017e1168f5504563cfc11691db0516002c009828f1c064c8c92b80a3013e4c5c98a8f231ee214a40e98f6d1ed6017c31e8f0d0eb2276a2bdc28b045a002c0098231045610149c5809f2aaa0a2c0058013045608b49c580a301820064b50828b0016004c115822d2716028c00c828d05363d7c2bd8f5b0222041475d56e9845a08acbdd8f54ad433cf414a8f490af63d14082923eacdb0a2c060822d0016004c11580190f0e60b4051857b020a4d02b32d66d0516002c009809f2cca3862b36c0c1045a08ac03d8087271660b421996471412124c10380d10dbe288ab32c22d0456380c4059432acbf2aac0668a3aac930064009800b045e44bc072822d045639fc73c8e7b086210cc04f8ded051e2aacb248a3aac8f27ec0668a08ac770db4b99562f9c9246b2b12c7e3110d583e06a92eeac0f09c484955d5823a529c3824e4f9532393aae9c34f2c0e0352ae4c00f000a039aaced507042144c637386cd0d0e44c2acbc15f2199563636880cf255d55ce24e978caacb127c91191bcaac712d488d4f2d9e5a551aa9ac6e90bce144c2ed54f9abc617a4b2f54f58bde1c1a396c6c90e5953860b8867d05fd53563df93f0a99f16342f188bd12e2228c08c85a50bae01ec27985110b0952b60b5820ca953431c94e5491a94e0472a27c67d0e054fee24786d926fe4fec263540da19e36ec81c540b908a21043a154098cfa557a2aac5130aa94feec1893312b014fc623e93f109854fd6378888d095a220a9e1c13111be0f529dec62f29f218aa46dc1c511b613029ddc0c1216d21fe37a887ea75f11dc369971ca6fb1bcc88d800d04354d9e215847d141d43d646f89e507aa43d44365353a7764a729a4c82f083e606218bc6d9289d0c26184831708e54cd604c809300414cc6059804100194cae8678461040d4ca61e193270b954c76b239494a63711347b452e980e2463a964cfb91da2044c70b525d822e42ac0fd52118b8648e47a251ff93c627b486290b123fb084c8fdc3d5015a560a8f8c50101be17023c6c78d067e0f7c14151b38e961dc42d1931ca30f38a442547ab8f56434605b8596801b0034868517f801a61427f2c00d1fc945d60069816a2df0034bea455d801a15728a3c00d2c1d0ebe00683aea25f0034bda4909801a242216fc00d05bd035600680d4874700341d1510d801a4ba2885c00d2cd9438600690e09c93003472450ff801a502a854c00d2cc940e600695729f4f0034ab24f43801a50223eec00d0fb93c4600695969e070034a6a415d801a0572778c00d29c13bbe0069174920b00348ff4743801a1d0a010c00d00410a663bb8055053200a4482826d1dde10640474eef8e9a4c6c456490580aa1d3414c80291206241447b88af047a10940474ed5862648724e9d18d0e62165a361c49d1242253425f40a59daa164c2d585af2d463c0c361927b014a382476a85af1d0616ac08a8fa08d87029476a85930b5616bcb5186c302a6467c7888ed50b5616bc7a146c3814a1af476a85ab309e16bc36186c12d464a6c1d990d71e224cac99696252f7e33b43458ba4814b003476a85930d825a8c025876d0456274c77780a500424bac99981cd26fa3bc47c04eef9dde01ac778cfa310be3e924e9ced50b5616bc02589d31f423a0c05180651de13c0e7d3925d25d63c0c8cf4fa79daa164c2d585af2d463c44c2192eb233e)))) (q (q (ReplayFast.packedGroup 6 0x8ac14c8ab70af63cfc4d289db0fd212bc886912f03fe2acc1c88f0c93b7002c1178013003212c40c5912f140e107455949a5845a08c41fc922b09621fa65579737135629ba2bdc00b0032039414c8ab706d207b42bd8493083e2aca2bdc4af223d15b611b802f0016006411c80e503da15ec52c856c8af75ba47b4456d80160064074822d002608c41158369095e48ac1fd856d1e824e2c97880a32aaa064c2f981050f1515b6005801901ca03a436f872f045a004c115856d27160a3414d92f1039e3d7c8718f5d101648c442e8fde8adb08b4115878710163e4211cc22d045639e473d828d1cfd08de017822d001608ac1e482371cf239ec11c805f05220a3c7448ded262e20343fa8e831d0a1734746423984722abc257802f080a15b42179649156d15b60178237071b2acc3978741106a20bc747423784721014017872f045a002c1178741045600640728299071a11840ff84930ada2adc5578ab30af608dc41a882f1ec63de478d84c5101e1fe4405894d1f6e0d4c7e588bd01de045c2a7984a8af72acc3978741045620d44178f4e8adb002c00c80e5071a124c0ff80e90e5e004c3a0822b0792017c2b6857b1bfe269405188352bbd15ee115822d1e7a0a5c7fe8f488adb002c00c80e505320f2402f838d092607fc074822d0af615b4147963c8af71cbc11680130e8208ac3ca8291306e26940eb8f5d106a21647b1456d889a1cdc397800b00261d0441a95df01461e94707438d80160064072829903da1cdc397874104620f242b6805f071a0da22b6c1ed04721cdc397874104622abc1c6c4af22190a660f68a58847300bc005822f04620064193823901ca07b414c84a7091e11ca14cc00b003200bc193823901ca07b416c8405045e08c41e4836900be36f455b8479093a559c4a3893b25ee08ac79f81ff09263c341c68ab28473368c73e977706d100be115857b005e034411c82992cbe3f44557848f09260da455b8ab3162e12748744299847200bc0668299018212cc2b6911f0fd2290c2478af50c4e4bbc53d849f260e559a3f4c299047200bc06680d10456189c3f480f90182099c75e82c31e991fa697784b3018208b4009801d04620fec1fc8ebf1092043c07a81a11c0a28d4a888a9c8c4f004c00c81068adb07bcb9b83419b7e370ca9782c31b3508e6257822d045e5c54257822d045e08e407787e306a508e60178299068208e4402919684730d7411c44f782e23ada1a0c4af002608ac00c97c104ce04141a0965c84cf3ae417a8eca847315ec01780d104720a6455e8ac3156e50ac56285e9301d08e61ad965f091e3f42057cfe7098900be14c857b155600bc2188435159a2b4c23b8239015e5d0c53a40af896602ba11cc2990af62aac017843515a612cc2188acd08ee0064564849d097a251c86296d915a62b2424e95e314e900be14c8267159200bc2588a752e6e03d475f402f845a0a647ab822b1e8215ec555872f04620f241fd83f9005e23d447b8901137249cc7c091c30a521e8c9b88f86805f00bc11c91d9070e1d5c200d2311f19099e11582991e8208b47ab857b155608c41e48327095e55b41fd8267120623dc11d84f71f11099e939826904ce3e043bb805123863e1c2b68e04853315ec20282991556189c20084af09ef08b4117835d2e361fa41a54401853210141168231080229d40f794c9096255541fd8a0908562b4c5118737045e1d04245918688030a64564820b01ea5cdc2008a0909ee28246d5800b003a129c88f848f091628fc0b48acd02763ac2200c299159203d410597370c4e15ec55584050182296c4ed8ebd100e1fbc76290111d9a027420085cd1d85296e116823114b5189e202822d0462189c52dc4b307f5189e14c8405045a189c2bd8aab0456296c04e8b1e94b70a64202822d0c4e276c571873700262b642928a5b0a263d6252dc4050532189c11682312aaa29d407b8405046215ec14c8aab079208b4313955500261cdc4ed852514b655b40b58ad914ea2b8c3758837041e23bc47688a3229a588a52dca7504562b24b9b80f51d963b0c75c94ed24e5276e11894508c4f0a645048405018208c411589db084a2b3424583bd077e189c0988829040e0ac451f4a23884a2b324edca0909ef10ac5694299880a15ec11682310456034406689db14b60fec1fc829914462a4c060822f046211ccb5284f6952708ac6dc80c10016004c05091c31526374c17a8e11022a3ecc4068eae9ba708ac6ff81151e8a2034bec8dd31e913abebec8fc91ba714f455d4db99eea2c5e17a8f3e944736e417a8dd289ef297c5118493091e2c5c20e8b3c853315ec4ed8eaf0532002c009809f0142101439e87370e5e1d0411580190f465c6c1ae87ef100a3b5c27b83e51d713b5e0098019020e3b2227bc5290e9a3d844dc915709ee3b5a7b0c7990ee23f6a76bc73d0e5e1f44009801909fa041c76042998af6276c14c81150bbe030480088051c310a6620280c1045a08ac76b8f61213240047ad8f4510025f6414c8fb0a1331014116822b100e1ffc1658f551e7e3dcc14cca0701120a627b0ce0b100e380a76bc00b0026028404f84050f465c6c40388051f753abe20280c10016004c11580ef0222043c76b87b51ec2028404f87a31d5e5c6c4038f449ec3380c7a6c80720213b5e005801304563b5c04f982b1bfd) (q (ReplayFast.packedGroup 6 0x55e255fc305149e104c24d847d157e05ac0c68a351d021a8cace4e8188fa0c14527849b08262afc0b5818d146a375c53481c91ccf11f4c198949219a27948184dd78dce567255fc3051bae29a455f8a491c7e456c51a4abf949e13ac414815f0d221cdc55f86311dda076a275c47d09d62daa6ebc7370e5e004c3a086ef0d2a375c3678e6714be20d40af86031cef4f44b41918c9baf0c1452784130936375cacb882920fd375e1828a4f08fa292489d84eb93de2544c1943058e5e1d042758a630326375c51a849f060a20d4524841f105e38fc534907f1ccf1a5437786c727a22d8402f946e860b08b4118822b08660c14230966c9c7f1b2c70ac47d083e439c89d4dd789d6532453144eb845a08c46eb8a352aaa4ee40c584b1086629a42018a490d9619ec2754dd79bae10cc524882f1c2a29a4202847d1b4e1a6c4a486f113ca21b43678a5f1c572224ab44e158d962dac708d14f3019375e375847d2c8e05ac24f92230421374e4448f7c9b871a4c3904db985e224ea5b5c6cb2bf92c7eb2084c0962f1a0c41f886291f707bc47d4b139cce3cec0d68f1e958712c41168231033a549a55ec9e528bd2ace24f849b150d2a4e17a8fee94b71bbc346871894b31b9c3448a3f8d961c0a511cb6b16361b2c41795fc940f04c486649db8656400a4d2c0cd03ed255e43193e1098923f6365955091f712e488f47e98026006493783ef2a511d5e33086a08e1b49c4aa4462782fa3ce2311c6e7237915ee4178a808abb3fb4804828f1c7d11666df8472880320bc59043e5845a004c00e8231034258d40d243cf93d627bc48c895121d6116425f43919db61c32165c6f300260064968821b096a041a11bc49501d1071ec1b94331ebe0a3c7a441bd845a08ac7a98f6705224fdc7e741bbaa0a5bb202fc7370026468a017c22d0016004c118822b003200bc02f8237037620a40de84b307f20b2c2ae83c301ca071c73f80a10f46216c74442cb845a08dc11884b3072206f403d805f005e002c0098acd079e55540508a11246e0b2c5778117117a25343d1971b06ce2c3423c849d085612f2165c05f046e0e442598231045a00bc0de807b079e55540058013059602821e7c22d04620fe40b583fb150203dc715820f0dd6212458d4391905e06ea165c35d0f465c6a14cc0f901ee29ea0dec237045a08c4be7822b00be08b411b82d103760a2c017801307920a6473c8e7b1cfe37b43ab8393005208f447a88fd120222bc93983cf1d063a4431191c31d0e14a40de429980be08dc0dd88290016004c00c80e50aba08ac11682d105960d74405873d0e6e1cbc3a0801907ca20bcb218aee837712cc0dd41ff80160064072931101d106ee0ff823700be0a2c017822d001608c4115801907920fec1fc829901ca39e473d8e7f0376188430e8e731d0239dc3ac933d11ea23f4480895d24e64aac7418529238506ee017800b003207fc14c80e51b4608bc02f8237046208b41fc84731cfe39ec1158e791d0e0e4473981bb0802078c42f8e89058e39f2200c9fb2bd628221c8c3b90c52490c74081c7006e1d646f6854712ae49d214cc22d046e08c41fd872f001608bc0098019225e48c20ffc019001608dc009802f1d1e03942ae82991f1a10040ff84af2e6e3b3c1c8841f2f722a3a1c8ca8101ea2bba0ffc4010032002c009855d053208ac7a78f8d1bae08b4117823107f211cc0b581ff1e2e0e445668b0d1502127cb639551128e1a8c89a44018032002c009855d053208ac7a78f8d1bae08b411782310962555423981ff1e2e0e44586842b142108de02f828b005e1cbc116800b0e8200641e48431087208dc0748401106a3d8c7bc82c505863f2c70a877700aa09b448191570c4e15ec767462786ba189a2bdc1131ef23edc16285b71f9661147cd456d83da04c40ff81c50a4e447c4a584990979100602f843108720e34414800b00320f240178435046e039407486df03da07d4202828b045e20bc58684c51296253c293897f080204c40ff96ab162613f42b6857b0d321a3c59084e1163515ee7b882c5245e44547e2456d8cee1a0c315860316351006414800b002608ac2008b1301121a2cbf780a11bfe37ec01994cd024223ec4648144880313f4a45863116361a642708b20846f1cbc3a088351d1e0e344178237010639f41618dec871b20bc5084237845a39ec1158e79051639f416282c31d1237b43a6877700aa574202fc02f045a002c009822b003208dc555838d080a017c0728e791cf63c8c14792571bda29d4b7c809e80bf00bc11b838d080a2aac005822f002600641e4829900be495c1b48a75095e5be48979732871b2aac116800b045e004c11580190472039407486df071a1e1cc168f6929fe0a64406931510020da42df84af0fea46441a9438d8016006407280e9155608b4009822b27160a649788ad32626106c5664237805e08bc118856d0802368c11b8ab7094e11cc245838c846f00bc11b84011cfe15b41168231097639f41b484af07f615ec51d95990da6237c4cf8849158660347498889158915ee005822f002600648978ab3083a522450344018ada08dc39b872f045a002c11780130e8208c4115801901ca07b42bd8f411ed20a641b484af221a0fec89781ff15663c3c1cb84008af7002c00c80e503da15b411b87370e5e08bc00987410462) (ReplayFast.packedGroup 6 0x37062508dc0871f11fc1c7438b890a0e2a131c22504c5235601c88d4918312844604eb79b76593a757d57d1f4d39de25095e89bcf1ba4b114dd788a254fa1ebc40707ad2cae24d95f2963f12048774b1babea457a1fac47707e92bee20c939e95c71064b39438988a20e2256fc6e926112b662439590865312841944ac98df25f1a561c4a72cd52afe25196ae95671bd4a058882953b05647974a8f893e5b1a540d68d2911293e17095c688a7127435186a70bb224944c084532b6128ae9d383a482e705cc3814a23845e08c45a749cd819e437247dca1b15ea004c00e84b311f62c9c0cf9737139a2a3a50bc17d1e652846203836d2eb928368898f6494131b948db48b988f6127c37388b909860444b4a41bb845a08bc0dd4a07845a08ac73c8e7b1cd63a24746832b05222aba4fbc5e923ed27ce20284c485e70bcc26247e981f21cfa2bdca4f019a2b3a1fdc4812a8d0e362648ebe844312243659829072e55420f4c4890986252446f9583129e25fc4f286cb2aa220a4c14813115c61b8caaf80ad236e19dc56c96a90c6213f456f41bb896e5c52056c6792abd017e02e8b21060a1b3423d84bb0e5e1d04115883500be0bcc58380ad09362c144a4894f305227944bf8131301a288c37c88fb092e06ec08681e914221a2437291b483d31cdc0c6869103be18c477693d0821b0d8c222405f860a0174590805f021a07a45618b1b0cf65fdcaaf41e9845a08c4202842b2aaa0e32086c30500ba2c8402f86cd0af6127c056840510ba5f6cb2340ad80ba2c84182805f0af61b9c24f86cd13ee11ec1108dd7255e60a492280af02421a2402c80ac80bf1b344fb847b04420ac45b589e313da27bc862897f12a26034c198b1b160e2b0c540849f0dce296410990a300b204848ff405d80ba1a3402f805d060a07a408687e9045a08c44f98abf07f608ac5038acf13f227ec5954a0788f6126cb738de7163d27ce4f9842b0826285a4f9c22d04622afc1fdc46107f51fa602f805d0e5e002c00e87410fd1043602f805d0e5e002c00e8741021a1fa641a8169219904360f4810d06090fee42483fa83d30c1402e87e9093207a4377888911051fa6202847b09822c7c4a4882911be281c1ea43b59052281a0f4c05f00ba12ec42489fb1112111c0f4873d0e6e1cbc3a086d516c227cc52d41e98dde55a439e87370e5e1d041da86d50c06296c4f9862c80bf017418281e9080a017c21987e92b2e20a44df49f38bee45ba4dfc47b163d1fa624c94bd1565017e3978741106a1a5437786d516c243340e493d100be613a0f4c1e900ba08c444494511f220bce20f8413160d07a6116805d0fd21184bef94bd15660c1411581798da611ec2618de72aa1017602e8305137e22241798a5f03d21b4c4f981792bc629ea0bcd29d2aa220a40bc857a93e711ec91149bf80ba0c1452f81e90da626fc8598ac8937f0c1402e888905e626fc52f888908f627cc57189f58dd655924f9c1e90da608ac83593f11292237ca329582937f297c53a8a7b2ae650ac54e42f38e6e1d049dc884b24dd07a624f849b093a29ec9dc8af082f3057c56d410d89222afa02ec3050da6017447d8179021a107c50884911412297c85a8a0c821b0c14086805c82f30c1402e842b021b12e439b8741111249bc42589bf07de3e4202ec6f11112297c0bc842b02f21b4c23d81e50e6e08b411080130e8208c411580192a7a39dc4f989f514f6127458f84c1255e6134414882b128e252446f83d5026200b409983c515b6118453a888305e60bd4063916d021a212c49d8ff900ba226c1e481e893e711ec5078da729522bea0bdd0c5253905e600e8013034211ec11089f31456280424f86eb1d5e39dc6d3959d070e251c4a4817902f6431446f91fc9d5f10142099647142d39de369847b1cee27bc436857b071a127c507971d163539de23d895111ce369c1ea8a0102762a0256dc23104564a5235cc6b915b5399e21896069bcf20a44a493c307852afe118822b14c70efc6d483bc9487126cb7295988fd308c4115966c8c4f222493743058fd2298c18281ef0c4e1bc439e80190d1a1b5430186c50b2e27ee3788e2a860b1fa453186270de20c144fd842b08fa28d434686030dda369c4a390c5093e56748df816b149e212433747e9860a27ec23e87e912ea28d23f4c6370c4e1bc418289fb08561cdc3a084b91112297c441884b1486004c00c87e9020e50b252fc6f12905189e18289fb085629a4365862714c65fdcc064a4992a21312313c30514d227ec215847d045a08c43138a4f158612cc4248a350806127c0b58dd68c4f0c144fd8a690d121b2c84f894f09d725fc755432389220c8a182c62722b6189c30186910dea2afc1828a4f08261cbc3a08a3509d620d4524882f06da38fc6f38a690daa433431586c502624f643678a5f0b5648b2275ca350c4e1a4455f8305149e08ac0af83c3105213ac53486030dea104c24d847d0e6e004c73386a30d9e567452f816b1ced189e55f8305149e104c39b8013003a1d04531884b107e3abc0d4862714693abe1828a4f08262afc39b87411096298c41f90712a921fe48194abf860a293c23e87370e5e1d0455f8a63109620fcc198947218a247449895a7146a1be425c95491d5e20d4524882f1fb93abe3e98305149e126c21f8a3b2bd258945214e819112))) (q (ReplayFast.packedGroup 6 0x604180878d06490606185825504b20e7c3938729066e0a0c17683de82831d9c187944104ae001c00283ab073e0a1c19b873105da0f7c140409580663e744668fcd1daa01048c28f18810323347e687771fbd00c60188e1700663e744668fcd0102455cc2240818062385c4668fcd1bb6240c7bd808105160a7c14b829d1f1e3d947a892651f5602ac7ec8181012a003c00293e906161ec41ef40ab9bb6174c768833d00de4ae49a2408181023f8204ac8cd1f9a0c9c19f930b1ec9018646680611f9902067bd89b900663e744668fcd0e961e643b8814080633dec0198f9d119a3f340408f6525a63f6405580951d2200c48d983a79faa06e64028fe0815723347e6828b074e3d4414d8f8f037202ac7e241b981023d944668fcd074e3d4414d8f8f1dae3c647bd81b91f561dd40198f9d09f225544b089951e62073444b43a7810261047b241b99fbe02060408f51119a3f341d382951f1e13747ee8f7b24da06e21d3c0811ea20e9c7ea83e7aa763dea1d3c0811ea20e9c7d5901f05763dea1d3c0331f3a23347e687770e961e644dc91571e4e3a444db890126ea49fc07c8ed0810323347e6877700663e7414891cb119a3f3414880331f3a00dc47b808122ae54ac1d387bf1fa90e9e7bd88cd1f9a0a443bb80331f3a1d2c3f788071fb23ee49828e471d224c3c76843258ba63f6217ac53126b108fe9698fd8806700cc4668fcc83030a2c86d8f7a806700cc3148fdd030206e642c8fc48303187c01941418ff23f62052d8431e6100ce01380331f1e23341d38fcc80673dec4668fcd006601863ba81b11f5500ce0138f7b1bb600cc7b282ad0282385c0308f5100961db49a2932500de0604748406180663d940dc88cd1f9a009c7bd82ad0282385c14e8f1900c2029446741b99ef600cc7b282ad004e050470b88cd1f9a0a7478c936f1372029647b80a4828300fc2b981d7267d018629482ad0a7a3eac958928d13ce4a04798403380c23d444668fcd052200cc3a68f1902823f7498f94cc82831874013403380c23d440138f7b0066385c1618140806714a44668fcd0522097c01380550a7a153c7d58fb90066001c00294ef037223d4480826b064e041c55841b9804e3c64052d4cd0c3a3f72019c0271bb61d947ea803305de0bd474889a70b6e1c9c15088d70c2e194c29240338eca3f544668fcd05223c64019825f1ef6020447a88f91202270c13587fb1fb22ac478f8fed0b321c9c2874061804e3dec4668fcd1bb61db415c93251d22018429486170282385c29e8fab014a194c9748181821e3b420a0c5290157075c05340619ef6009c4668fcd00c20a5c05540619ef6012c3b682b904b2376c12d95f709924c9474886591fba009c4668fcd1e320184055ce170ae649b2030c74900c222c45f14061835606b422583e71e61009e7bd88cd1f9a3f140c08f8f028223347e68f7b01563eac0c08f8f03623f140308e171e32009c6ec874d053a06e47b280550b924a9445688ab02d623dc48081db047a09b41c383c9088e134c7f041b9919a3f340308e17053a3dec0558fab03023e3c78c8fc50372154495882ad03b62e849a1855b067a4b220d8c7770ee23d947ec8077055a436a0c0c8cd064a3f32055cfc5119a3f347e888cd1f9a3c647e280611c2e3dec05581419ea2012c32c8fee8157101402b87750a2206e42a880271bb21d3414e808f115a22ac7f088f712c2134c11e94f7132a0e1c31d92a51eca0ab41f5844480c33f147bd88cd1f9a3c6401f8ff51ea21d347fc85611f561dd442f8f8f1fc20b0c7fe84d312c625944b388c711ee234448380611e620734953844b1eca0f24148927280c300cc111812100c206c431e8181256e0f240558445070e08fc0a082ef018e07d40728e909ffb23347e68775007e26549918f308ac315847e24fdfa4ca3d922b0c8cd1f9a3dec01f85611fbd3fe601f8f7b119a3f3429485391f563f7e0358fdf01453fd64668fcd1f8a3f4426e8fef90b23f727f6c55b24a923367bd880b1fc10e9e30e885b1fb9000614588cd1e3200047ee94e7271e0edc1d38f8f031e00d614f8e16800300d43b8874b09c620ac42c882f10b6260c7e28f8f044a00047b2814322aa3cc40d691771c2d23369af93891fba0ec442d8f8e899f4b4c7ec8f8f055e0a6c7a8803d2a763f5419285730af23e747dc859d10b63f749af933b076e0e9c78c818f006a0bbc7fa91531e3d0c9642f8fc481e33e742718fc505161e542948ddb10be21647f08f8f1fba13747a88223006e0a447b283251da23fb4965928d268e3cc41e484cf00b206ac0e98f192a6e04844aa895f113a23340784fed8f2a3fb2192c3250f263fb6407857e9fcf203c7f04fdf85863f4642f8f8e9f934cc478c4fa7a40e04127cdc6cf0b1a1ac27c6c1ed0dea180c2dc94969f130d6488e4f638d9620bc4ec913a9ec3143c7afc5b30b5647ca7acc009000a06927a7d6a30db651dcb964f1b88f646d274dc6f51e3529865308e9a87af11dc1eb4b2b88ee2caa7a6c4a124a11fa62f487e89e931b6cb314f398dbe47c2791c03509f52a6629d8a9883670a7c0d94f1f8e8e4a1271bc5411c6d3c6e0c992629e2f1b9c8e34a5b8daa296a776c03b2a453b6e25b962496c31b545b04ed785664a623aec75d2461394e235910a8f5716c43d547618ec2394a765c7c72ae1) (q (ReplayFast.packedGroup 6 0xb646ee86cb06da07fc22f409f95a6002c00c80ab14a9017e00e86cb036208ac23e8f53013e0d8c1ac8179060a08c4557849d2aa20884c14882900be04c456d4231836200740dec1bd03d317a47dd41799bbe11f43658495223e1264118409f803a11f436581b1005e05e41b481e9013e126c118c4c3129e07fe4bf8e42813f08ac7a9822d0016004c55a8acf046a2a845838053013d07a6017822d0016004c1158019060a039474988b92cbe15ec0668a751542126c0f484b5297a027a0bcc02f036208ac00e8f53045a3d9c005801903fe0c140728e930af6126c110805f050e10140bc41ff86ba00bc0d8822b003a3d4c1168f671bba377c23e86cb03fe08dc143840504622bbc583849d05b241ac1e591e68463002c1178013046208ac00c8493075e0efc24c97ae850f0a2c2628f91129e0b0c162897f1c323f3c01487770e9a08f447b89b926de08fe2f786850e0d08de9d38acc83ff0d7401781b1045600747a986cb038e101c1c9902b15e1071ea0884c4803b06c400e8b4b038e2ba4042802f16422cbc24d840706da559c4a481ff158a0d745808ddd2ea107fe1159762838f00745a581b106c60d64580849d010a2c8423e8ac5083612f44a489e511be08b4005801304563d4c5508b1f013e45e418241b1803a1cbc116800b00261d04115880b03622d2c23e81ff06c60d645628b01093a021426181c716422524051809f0836237c3c381d3106a577c8bc8b652a8e29a20ffc01d036220145a5847d16962ba43978741010a00bc5908401106a0bcc5978b2b06da37547e98947093636e20d8c80f0ff2202c39b822d001608bc0098741045600640ff802f03620d7425b8353020a49a4aa485211096456c330809f0c7e071c2c38aba83ff203c1ac81b18026006408392ef053217a4762405d892238a200ec1b1003a222418b805c83731bcc52f951e8303126c83f401d8d1a0072013c5271296131200ec02703021bcc009801d00320b2c0d2802f096213ba0c0c027036211f40c0968b14010606013800b0026060434c80a08303009c33b81b100ba11f40dc81ff046e127c36c847d0856236c70281312b160604797802f088d08de3468aa283ff004c00e8637034237f40ba8171150e00bc21590b9216e15b40c041b980ba1b6404481b903fe2a520dcc47d12ea1a643468b548363009c36a81b1037207fe2fb92968373286c005801301422cd4044868b1c1906c650d87370016004c34c868d01422cd45a185250112144c70440278d36489c0d8947500ba009c52a822f0456177c2fa8807167a503c2c680cf291a0c8c569402790521cdc3a0822b2cf2057cacb869b086618c45a18b27109620fc01341b1836201740dbc69b0367222418b41b18d361cbc3a08835161a20bc0d8942b02b206020d8c1b30e6e004c00c81b10bea51bc7d38fb722da3b3c2e78fa883671b5c36c81b1a81e2cf452a80cf1d1d050636a814083031b640058019098e08dc88141418de655e434d880f0e3503c6bb482388157039454540a5a5de03bcbca40959b56447a040c1ed223d01de1308ee280c307bc88f4055891e07b451140538926055c0ff9442808f1b2c9f840358c061a343374033a64e011c3184031a51a6002015c12100b22242000c0331f3a23347e680010a5214bc2a085491f563ee470b802b1ef6499476e8a0c805723347e680331f3a00042a48e170a823ee42978fab00563d4476e8f7a805700ac7c780010a5200cc7ce88cd1f9a14bc7d580810a92385c03585451f8a49947b292931e32474447a8901079a0292015c8cd1f9a00cc7ce80010a92385c2a28fc50a52075c9358f7a800300cc7ce88cd1f9a00d470b8f7b00ee3ee400088ad22ae611c1d34001919a00cc01a803100ee16242c18fb91c2e044c7688071000201547b2879300a500064668031006600d403b85830b12385c0308f8f1f3a3f340d98f310cbe00ac0008fb902263b440478115035606dc74883e51f9101864668033006a01dc7dc8f7b1f3a385c01580011f9a018405589b922ae54acc2391330b323f547488095259102ae46680331ef601847ce800125523f3203bc0331f3a00044668fcd00ee3eac3ba913f119a3f3401a8e17006661147ce40779ef600c44668fcd0ac63f1403b81b11fa101de4668fcd00663e7401a8e17308a00044668fcd006644fc7ce40699b92086a029c05322da197c79840359ef600040198f9d119a3f343a581b91faa3f9c7dc859d006a1e644dc915709e900d64668fcd0eee1dc411f8f64800300047ea8069006a385a034c0771eca0a2c4668fcd1bb60a7c14e8f7b1f1e05047a8403580023f5401880351fb223347e680331ef603c42b5857900d101de4668fcd052e0a4470b83e71ea100d64668fcd1ef600d47b282970522385ca9d8f50806b3dec14588cd1f9a376c01a814125a63d4414e8e1680033dec0188033119a3f340008f65052e0a4414a8e171ea23e3c078803d03ae15ac2bc899b1f563ee42e78ed0800300c401988cd1f9a00047a8829d1c2e03c4969856b0af23f64034cfab0b9a3ee2000c031006a0a2c0198f9d119a3f343a58ddb00d2436c7ec87a7268a010c7488f270b4625644ad895d1386232494282ef000202ac7d54035919a3f347c784cf006901a614588cd1f9a376c007800500de01a403b8ed11c2e3eac14f8f8f0616) (ReplayFast.packedGroup 6 0x30400a8a9f01b2008451f84e909ca26744d089870a4e5e4c292883714e210d41ff401589c6139c36485ed0e0600542d24301860201c427184e51f26187c7d143d99bae0f622cec7bf0b51158601384e509d21b8c324914d134228fa013c1b314d6009c55486eb02e215844c788f301ee083a013c1b30df212e4185849515d64e9c591861b169a10742ce882f004d191e110928a804f06cc934816b09c656cc013895716ce2d6c41b84fd2a921fe47b5463da0d62c0a314c7e32e4d186e24784ab0615167607687d324de20dc27484e509ce1ba4323898d114648dc2ee456d82d649a20d9c63d0c3618a42b68a57036650ac3c641b38c3618f42b681b314ad15b60f2863d0c36167459b85e711b62a44369856c91b718f42ce861b166e179c3148b450dd213a427284e724d24bbc0b580ef0bae25ec8a6867f0c91186ea1d86d50de2223438f871d0cee177c31488db14ca1b4ca15861b16bd236e2ef93f5106e46bc3e984e909ca139c37485d5297e191a42cc4e909ca2162314c68d0c5115b627484e509ce03dc376856c8c5318f42ce8793166e236c548942b11122cfc18b91970d9e17ac31448db8c7a16743c98b3709ca456c46b8a1d0d163e8a314c61b0c52294230dc4e309ce186a467c591037518a625186288f2722349cc471b89d2139438d463da85618f4467859d111213943c985e7153e235c0768f6d0ff63e8246bd2ef26d62b22468cf8d2911009e01397ee919f167431e942b16a1233643c85d4876b279446f83d5076a436201ac6ef006923260ae80210a1218b2463c17d2b4e414c32447938bce1e4a426c84d0c8d22c628f918f0e4e001428748ad8a1e2d823eec8890a3e4ed43ee463d8c7a22ae444939a8f27127c314474b8cda1e3c92a462981ee18a231ec69b0f2616743a58a210c7a27f244bc8370c8d1d2e2ce868d0de22224a4087930cee13a4272889714ca29143a58a37115637ac37495e71f35225e3468677112e1d2c444859d09ca22b44558fac915b167431e8a969157493c31348978b3a18f45ab485987d64d7231ec5eb0c791f763ef8ad68f6312e493495f503711e4e34685990f1b222436c81ed0de216743c687df0a3e1e4c30f860d291e4a2a3c9c4e309ca41e23c6c6d903da1bc456b888508c212cc26382072daa43443084787893a1d96417841f0d9e41fa3a5c6eb0ac2414caac474389720c2a3a0c4b906451cf60b782108e6f1414a45472f86f210cca2842b189fa0ac441495a130461ed4c2e91c48e370fac4c486488e3350543df86b193d625c42d4465f905221bc3da95a08cb3237c15b4653911e4f5a31fc6f30db21c7a31ec4e309ce27143688f1c8c53139427386ed2312084a30bc709037508460f384e909ce1ac447982108be3059486645cf88565f722e4c0d901be01ac010459f83ce13a427386eb0d06249c4c485608b3b1a64730457b8dae17c22b9c59302b915b69c2893e8ac313a427281710c91150637b93d08a4b021c21081c48a23122c8fc44f9a5fe4a1a183c3071fc513d606a821e89df45840b284932a420c1c1de44dd8d125fe2268c707294e532a149d06f1cd20a4c81044cf85c2118c1bf831d1f12010c01044cb8dba0884319445f81ee083c47493b688031284a1843eb89ce13a449343e7895e4b3a1f2c4fd0d3a1b6c0ac947b01e24b6430386050456036419e879b0b110ac636d82b121b204c44f68b4925b10f362c6821311d623bc4b788bd1146169408c85310bad0f2e2098419081a2f1a1dfcf7f1f0e14bc7c043af8de60eae14c821a825307b409486c4874f034416c8fd715b10e7e0428d6a873b00840b480d72f090e4e24a82068017002c559438d80164cc219fc00b2c5d0cf60059334864b002ca05432380164df2187c00b2c1d0c2e005940c860b002c9fd42438016090a006c00b00190c06005917e85e7002c7f242df801645d2165c00b2fe10b1600591ea8533002c484429580160b7a06ac00b01a90a1e00590e084ff002c7244267801643fa12cc00b207108e60058eae846f002c7a1423180161f72117c00b1e2108b60058f0282bb002c0ae422b80163bc2110c00b1ddd06f600589968377002c3a14021801600820d8c30904b105e62c68ade8207057c34e80f19e921b04b41401f8bee1c8200cc6cb0d0a1b942f2801e8017006400581bb2e6e0a6475e40198016006425c86f90376547a055c6892369027e11a839c812b099c7354081a95241aa030cfe920363fcc1478e4c80bf17b48dc40558daa17dc34c871880a71fec783402f8dce559200ec82f2aa1004e3658e428017007400984d10996020400e801309961344030801d06ca00bc005801901ca004c40787f91016134c1b3835f0e7a1cdc3978741020601545039341082e15ea009c01d06ca0d7c39e87370e5e08b400587410032004c0818055005e017c0728053012a15ec13f951a812b368c07884c90471014e017822d14ea29ec51a8053150d017e00e80130e821cbc39e835f0e6e040c02a848f053208b41158ebb1d720254146838c80ab0d941b3835f155e29bc55582d9090e03d40178ab511822374acc80551475014e06682611cf5004e0098019293e167a00ec05f003a06c402981bd156d014e0d8805f003a002c117801300320d741b18af515a600bc593809f01562c34249805311f644ba055c4a1090e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29aa1e8c3ff036628c45988419002a1a2c5ad8a6b0dba2d3427183d10cae20a44ac44e383660ffc518856115522cc420c816f002a1a2c5ad86f514d607b436e86030d8a19dc27184e502ca111c49f82210a3a3e0249fc6f5001e16548bd92611e6e140c192456187fe06cc00a8a310d162d6c37a8a6b03da1b7430186c5127e1cdc00380bb0ac125663c68180927f1bd48e648fb83660ffc042460b812e5b440488020843f1bdc116821e87ff1b2c1ff459da20228421ffc5e90b3a1b9447d801509d2139c382899d135245744a8860b0fa619ec5328e9b0dea2944ab08a5707fe60ca484c477306523ee2ce80150d1227f247ac0d901be0082468d26925de0624a4496ff061e488239bc6dd033608b411087368d634b542a0807101760354083459d802a138c27386cb0d621b749d3868914262344342867b22764a2c2638a21145a27ac06084950cae25c4505859d144923469d386cb0cee13a42738a130d0a19ec89d8a21145a278c47a8a0303ce5ec238cc82f03011ac600a86b110521c6436584e3040a522423a80c110da27ac4b889928d631c64365867b22f255fca448de101822d1457287bf0d611c66abf94890e322cfc7c68b450cf20f9459b4719840a11d40ac86cb0cee13a4273871903ce1b9c24f8211127a05ac4a397a103b91c66a4480c1040a11848bc86cb11f652f4468871891f70814230948911f65bfc06c867b154a1be414a821a91f719ec5af43e58be60f9247cc407030123d637b860302a2058c2b094d9045a008428e85408ac31bdc30186dd03da086499592a304590f4636e86030ac1009e35887bf15d500561e88027002923ce0d984050826107c2158b31164657c451846758dea180c25c822d2a92087cbb3863d8cea1a3c9b545618d1e18ba00ac1b3002a2db431e8b450ac22a94463c6f90c35216637290748c7b06cc5b6873d274e2c7222ac4190327126c0b940158c7a158437a863d09ca064c00a8a91095a222ca40888314fa042407c8f090cba3c0200ac6cb002a0c0689d81af93da06764bf8012802b067444586cb0dea07b427484e7161e180c0b2916101821b9472192fd002a267c22a8b3f13ca40c4b98419d89ca06bc93441938dea18f439e8301080a104c2158859109212cc0c9934d150643545094193833a064c5014859a74e2c22180c6e506011cf636581c7883e071a324ca4913dd18f60d986f50c922d3423e863d0d4621645548085164620bc20f88c7306641ac39e8b3091b7212476d48c7836613942738947129645744508863106e55243e987e30bba03e458148598366192431e86a3169a11f442c473d90921cf242cc49f036603dc04282131646431420f91c08c7b06cc3248b4d08fa18f4554849f010a2c8c20f910922751cf676d8b028c7b192437a84b903662d340428b23269244ec41b89ef110e25443f1863c8c931bd40d9888b290255848cb8b030fa62cc425080f90c9206cc515957f155228c4376873c8c9306cc27284e70d4617744c08a2b2afe23cc55491bf1461182e27284e70dca17522d2c60b032e053c96e43d1836629ac1e88a370ac31b9c2b043d1836629ac3728a3f004e299425c81b314d652f44fe86e507a2295c27284e7133a26a48ae89510c921f4c2ee80ef25fe1692324c6f523d2169684f8a5088b711f4c1943d1804e29942729269111606be93786610cd2422a013c1b309d21394013845b14d61b8c2d281af14ae216451b84ab24d205ac32483d1131211544f2886d105e515c525485988b606bc52b84ad03ce16940d98a6b0dc6009c27484e707a205ac0be8a51086e216449e883713c64d3489d8a4a87a3116c2d281b314d61b8c38d41af88b606cc53586e307a2231c52885a50966127c27484e505fe1c0c0d7816b133a10144c39793106e236a1e8c45b146e116c2d281b314d612e437184e909ca06bc3818405133a261cbc98649106e05ac1e88a5111b74d3420f8a4a8b4b116c0d986cb14d5116e013845b02b255fc46d86e30f1a138c27388f5167e17b437f9487133e2b544b7849528c2169247ac6e309d2139451f81af133a267c4c389e52f2621445b548dbaafe05643c681b316ce06cc5a686dd11b61ac43df917915d51ac627184e70d625d5246dc1b301820344104849515d51e360d986cb0d9e2d9a38cc4e309ce29dc38c8a9e88b7009c3c686e308b615860f388da88b755fc3c686e30ac22a4423e86cb09d2139c97e845b2369231e27484e5118d236e27384e90d964bf23c6c1b30ac22aa40d9957f153a2d3457585a9893e4c1cb634561adfe1be425c82df1501009e01381b314621b2c0d98a310dc613a42728561106e5e4c8a689a103661c0c51845618c6e158450c878d02d6068c25c85a88f1b06cc51886e309d2139446d864902fa1e322b0c1b314621b8c25985a90ada158450148db89d2139c4c4892703ce1e369348a028b5306cc51886e309d2139427386490e3626340f388a314061be4aa490cf0fa603bc2ee456189d2139c0f392fc804f15840b880270ada28da1ffc45512790c0636581af88fa0ffa013c56102e2009c37183010b52138c27484e70d9611f497e83ff1b8a37340d7861f1b6516a60b59269152114963658e1122750ffe27484e702e6116c97e4301891e482c0b1813102d605c424781750dc60c0496f8a890dba4e9c90c91491506) (q (ReplayFast.packedGroup 6 0x4141148beb0df2558446383350fa631646a980f90da612240428d7126e604ec46e88e1123a24b44528d29091a0d949fe8405105e0e6c22e8457066524de1b693cc914b1b4c0428d7126e6238c48c88dd123a122406682d92bb60cc417b807b0112021c12f82331b2e33cc3d18367059d08a608283350451096608082588763566415b8d24845304141148bc10df21b2c0f7888b2ac21f6c463926f0fa61f7c5c086e50bd252d407c84890e0a2ecc796899d133e0d945f3915d13ca541436d85d92276162c5e6824f058908a64638228860f13f435097fc84531be40f7888b2ac21f6c93787d30fbe20dc114830907620c1c69943b189120ec4a9e86e50bd203e40098f2d133a267c6b6915d11be1f3436d85d92b06162c06082c50a0e171a1d8d53d0fd2342a184cc39060f1a242128f628453222c93788370df255843ef87d3095607bc2458937131211bc4c682ef06ca4ff485f8405232a10ec425881d104608a4009899f11be541415b8309060e0ec46a796a50d424a6a114c5e9002a1a24a1e882d0e0e26744cf89a122ba237c4f288a1056e542cbcb86e501f217642ed858f0eea1f044e0889304522b044528b2c931b1be4ab0834525dd2626b069186926f122c61686e50bd203e4009899d133e268c48e915d13ca22f4b8c85d918aa162c49b8c1f06ca1f349fe90bf2bba10ec62182d70802303a49bc6cb090e21bc08e87b501123d2462848a5810e4f3408e88a5126d16d689d8d0a820b04142da8beb1b2232cc0428d71093e4c1c57b45b5820a26242da89678d965eaa488c6cb08fa127c37380aa8b6b04144b389890b6a34742f483590dce1b2c382899f13ca263489d8c4b1222358a2dacbdd0dce16d46258013131b1b2c4cf89e522764e9c6b14989972a25ec6524981893632724bdc5e909b925d61588c4a8cbf197c436496792ce1b2cbd58d4512db188c862899d0025259e6528c8712bb41ac0cec19d129d00be23e802e917322e46f245b5819a52dc4fc94b31bca19dc3438d8d0bbe0ac46c44105820a2fac65980851ae216d425487e306be222cab09811243602a4370883708ca1e341a583ed1b0916d65f585b5277e34a22dacd5305b212b465980f5111657e408488b711ba25b475e8b332bb256641b38d9918b233cc895914a820b257425487e306be4efc44595613022486cc2a80a90d761acc23284ed27ce0d2c77c810523de49dc95f83ed246a001c86082b520025b54b0d88130fa216d43194965a27630e24b1d12d133d25769df895d172a2f045d984a51e2e1fa4a7c8be72a9a2e024aec10911164efc256895d091e486c26c83671b8e321c63c8c6928ba17a407c8087195e3b146f985f324d5257608493bf12c625941b3896712ba30b46f18cca92bb1b9c31188eb11be53144ae8c0e92cf1b9c67f895d198125969df921b091625944d58c2d1a6603342f480f71cd644c476280eb0be6352a4b2cc1f19fe342c31191f529ad258e5fe8c870fd231e24aec5e912b703d425280872ab52566a2a828100e64b7a49fd1d308e523ee04e94e4875f1b649bf84c7008202ca0b0c49326fe1b64ac581610166581458d92d0816712c41d780b3223523ce6d8944301660a52427c237099d1356253843509a91e36ba991be8e471244120837914c51c6e36b85f52aad137621584dc825704ac38d463d8d9618f238dc073034919d6894899e8cdf122c1bc842f2fd5195e25b82e108e60b8425b87e306b2550c89b8ef9104a1e4411b8f8886871f8ca8084b706b244dcb169543091a1c8c1a1956a8ca3251c4ce89e3098228fc42e8b6a8c7b50548a782848b3f0424769456d84aa4e3c01944e98a12172a272c78f09c90fae1928674836723744ce89e32b065aa43824015802a06cc36681e50dca0fac4cf801289cf1e7c40d44e5a2da14841ffc07125a90846aa486030df24b5431e866e836706cc1088b4d002a0214b9f8b2287a31274b284211802a1b4c0d9821116da0ffc518859f15521ba42b683d087ff06cc1088b6d09ca0ffc59844e5836608445b694671552139c274801503ca1b4c375892711d624f446e8437036652549f78aeb10ae2c0a1e8c0150da6139c27481e5127a278c24483d10e36213c43643ff907e0ffc55486eb02fa0f421ffd26902d61ba41e8c0150da6079427484e509ce1942108c1b307a228c474d8b312af62aa42518691002a1b4c0f284e909ce1bb449e821111ba278c0b583d5227604c4591843d03b90f460d983ff105e0f421ffc0151e0a0ffa2b0c13b084a43f21ffc1b3002a1b4c9b983d1810a2c8a013c0b7004100561ff81b314d600541e88b6d0d0628c4abf8b4d0ac22d9c3c6948922f20304013456183660ffc535801507a22db43418a310cfe0f945ad43d183660ffc53586dd03da005433b86030dea1b141e88de1292e1da447d883524621ccca4e866b032246340d983ff14d60f446f0957f169a23cc74d8b311052056436e865712b10f461ff81b30dea29ac0f686dd0c061b1400a86770ac22aa41e88849293a05ac376893f169a127c479847d2b3924fe1e884e39116465a1e8c1b307fe158455481e7002a28c43458b5b0dea29ac0f686dd0c061b1433b8b31094605bc20c83d1091e12b4271813102ca2c8c1b6882f09060e6c4948931127658ec16b883708e65274335851d22f9138e1ff81b32852) (ReplayFast.packedGroup 6 0x17b46a28a25131e312a512d45d22f234724c7c0cf01f22182453c6e7114e188a2cfcc87195e517463c43d981ea167a114c17b041a20dc47790c515ae24844a387d3131d05ee24f841102de083447788ed218a248449a894707b100ae015810502f608a4a158be6944312444c44229944208a40408b949447033c43042298452288652f8bc0845356cc5d983d104522e02174c2e90f6515662798558943b17dc9204981893e2602015c02b14be0412015c105285600aa4e1c2d91283566407c925a8f8320b441586538f820ec64e18940860b0224b4f416184fe49ba015c17b020a0c1401583b111c6237c4b8894902c241ac6a7416187a2576467f402b820a05ec18281610ca62834ad9808118f1005600a802a943700548fd4a07802a2c424d6c015253d04de00a813684c700541314003802a000a44ec0151139224600a8890928300544a04983802a260a4a1c01513591c9600a8724913700544a14893802a224a44ac01511350ebe00a889482c30c140b08d4f1a4a10ac07c898d0fa6222407641618d9e56cc60f8cff093a00740b08d0a860b0c1450383af141a194a50cd64d190d281e18286d303ea11f437983af1a9e1274a9e80f9098655449f88d6d129a20a43da88bd140e33bc0438889023a01542f38d92875f271446f89492ab90c1618281090ca60ebc506c081195d194e184847d190e578c2158a04875f41ac4a3894d218a22f450983af141a12cc444865326d9284e0408bfc8ca712cc835894d117a251c0f68495075e03d4afc842b1df60b5c91743af8d9e0c24509801d018245846494305860a194c1d7822918a9194e1148c2c875f1b3c8358947129224744f281ef111212e431380ed0fa61f7c114896501f2124476f8988872b14143184309893e12746434305893a126c6168d3d092a0eba0bdc10514be05ec5ee810517820c1438d8b9501ea1294a1d8b81111e0424af188eb11be56641ca8bb2860b2f04a1d8b8117ce0c145ca84ab0ca651745d9430589121294b26417b860a0c240bd942b02090e561b28ef282f704141ca8a5f1432353c50d8caf143a560c0bd88dc943b1b4c0668d2506ca36fc24680f5095a46bc9fa93fd0fbe4a7447588ef11be24849b98d6d085e262421d8d8105ae10046774a1b911e12acac080ef27ae03ac69280cd2bb639f4043836719dd286650c82b711c622f40678489235e1f4c50980f70dda3cb250cc0cf111e12ac9eb80eb0956223c9eb91af307e178c7424a0d8dda2832509d2b5190d28368de91bf1a790e56082839514be1c6c5fe80f70bea223c0848f070bce1bc402a8c50872b041462a8a0d17fa46bc52f87d3185a03dc1ca4a0d911e12ac9eb8827183d0c2618283090209282e16c8ad886130c24625499b896a07bc3e6849105c20d64abe86192c1a03844cd4a0789220d8cad1824102ce4822184ca5f1a8a0c244fec0f91373033c2f18861a15a560a3d8d61119c90c16082943b020a297c08287b1060a32946a2810901ea17d437888891e0e179c02a8d888f63041452f8305020a32946a280f51b1a1ec408485e311123c1a3d8cd45194a129407a85df0bee362404486ed2ab515fe2bf878f25890c160828a5f020a0c146a2830504523474a2e8309a8563632114c495075e1ec2082c10504520c245f58d91010a35c44fe886118b21b4cba248619b2202146b889b91a5256cc6cc841d098a252c45086f91db620dc272882f12ae218433b95330f2a17cc27e857e93fb0c245f582291b2202146b8841d08fa354c24e84bd1292237c4fe8c5914071b4c9b949fd861208a46c881051aa603e423e8beb093a02146b8841d097a252437c84b913fa34a4ad982d9131a36641c787d30f6a552441b882f12ae2704a9949fd93fa178c2f38d991b2e28063e680e32d4927f623e849d010a35c420e84bd01f2253445e91f72f2a03040448d97003a1b3c6cc89938f9a5a921c7c9e52eaa477c354838e861308a4184899317ba004c4d48951098a107c9d38bcc932725ec4c949f786b2293a4e0d68d2d4926e624a89ab85c20d6425a81ef0df23b6c3f1963908e644dc41283f11095269e24d8d3c93270c24114899302092656250963a9327264c4ca8d1d0026267c4f286cb132e19961ac82e1092a12d40f7957d2c1a19944cdc23106ea574a4cac5e90d9607bc2438013104e267c6c689e510da20a437c87e30d1244ec6b1916102ca44f406080d92e6213443038ce500420d7487249938bd21b2c6a280f90026267c4d189e5117a264c68e811d00f602240438d8919ca1e8c1b18995132f44ec6b14995ab0e4accb0449938026268c45e899f13ca351407c85e90d96121ca2e886f13ee04746c687b501820224b528d88931f59f4199498d893a0b64ac79566914b25f4009445786ea43cc0d2445584fe5522184c22906122f745c0895d178252d40098bb3133e0d644f2912d221e12445e643098d9608a408284570df212e49348dbb061212244528edb0fc60d6489b899907ee06941ba8447131a5d046ad86e50d121152452c8a525de49a425c86f903de547c05c95f500ba004c4cf89a911be2544a6b906b1a652636a9e8d62914b4bbc93484b90df207bca8f80b92bea004c4cf88df29ae01746b143098df207bc625819d213e41ac6218c2d21e63b6c41b830888af115ca5a897b1a39115e4bd8c4a8453))) (q (ReplayFast.packedGroup 6 0x48c428e8a888e732aec1e5439d8dba1d0c1c980d7092a48649d3956f098e0e7485c81ed0dea180c36285971e421ce439482e523d20e1441a8473096e042454186770c56143c28e866d0cd6485443b8f6715823b4c7ed832b15762b32541c4470df62ad455d8f850d1e17a45414ab58bd21c1c4ce899f218a279456286cb15911d0e24a86f50e852aceaa48ab524dd0f2e1e58ab295a71fdc8cb4acf933a267c86289e50c462b22566cd37081a34b2564d13b19192b1631183e11a6d2aee1e58aba9583465c2238f9091ab1bd48f48849232e12cc87981090fee1fe47fd96371ed20de421888d4957710ac20f8bc4956f20a40c047cfa15e1f3a55ac7f906412ace5e884251aa92ac6b8c887910c52abe25c87c50f960c940058aab8fd65522554c325154b1f6c3d94aa388323362550caa1292d2a2624a815726662a2235ac6b526712a869f58de08f9f0de420147c78f9e1f1c0dd422d845a0082516d3db14590a7e14f8292953f5244383473ba92638dc39d907281bb035c06e44f5896a13d254bd6a3267618aa54ac707294e047a548d4db1d952a2e2839820845b241405f40dd81ba08b2538c19114e12a2610489a781ae269a543c06b2e492a0e2fc8f8294c70b845314a7d8142475c032821894f711ac6dd8904832f1bdc25a90cf0436065c06a4a77882e4f3253ad3e928c62d4a525c35905c21bd425b87e31db621044228a4a94e3061c0104a6f8a3a1602535c18702920772532c69714c929a6482847294cb008419e947894c70d6418d4a5786c24c0252ac2310695293e13f9542948b0b9c11040af81ee02ba50cc83712ad284eb8389c48ae75a947a480f1300a15ca506c8df138927f6b869750934f0374010498184fa424a4b2c9512e79053e0f7843104820de47148b4727e659bc171814f004122969218f0e904b12bca1247b1882656321f8c3f1104a585a36bc8a5056d01a60c1814900d1167e24081fa8687055416f402b8686297c01543098f6a51da015c02b06121b5c1a1402b8056167c184402b86860c24447957900551b5e01586d70e7b1bc4446957686130d0c52f83088b4f1424318431786b23be2184c3430056169c18b847d1d020c24a15873d07a2283239eca191a9d0c5e2d383430056222418b8c2d2af2284a18bc889062e00aa2d3c3432856169c6258d4513fa36322d3c02b036e0d0a18bc69b062d0d0e1a185a70e7a5804659473d8b4e0d0c4b2802b0e7a3164042973f1ae11cf60428d710df211f486a82df1b0a0554b7f849b080e34a46cc84bd282657622d3c5a70686259439e87b1148a127c63c94b517f91ec617083591b7e291424f898117fa0174b9f8c928e7b169c1a18965005607b45278a45093e31e4ad98caf26261cf464945a792ca0d0c01582df0df243543d88a55148a126c4d385a694ab5bfc522849b1a2a56cc6c047b185be07bc0aa87b094a338fc6b64a4f8fc612dc1708359092a44dc5228981235209f4525c2371df23e22305c7a106ba182ca7249a7a96a34522d3c19d1886131452584290b4e303a3d8c6f91db61f8c25a847d05c20d644d5834f2c72124407787b1269e067426284c31496126c4d386292e7e10a466a47b1833a131452587b10bda288a525c41f1871269e621961b2e7e0e8c6ad4965868625946a989a7010232ca4d3c965068600ac6a984b90df2269c5408c58934f12743698085003a35c24b2c3430056292c23e86f921aa259424e89a682ab12540aa4a4b88fa0c244b24a4588fa25960ce84c287630ec494247b1ae7e35b2387d6ff05bd16d647a914a86871ec414385b5010a35c41a18d2912c65b5c62c4343891a26ac44583428b6b00ac38789630bd21b2c1af833514961c144cf88df13ca448c36589652b3216d24b1c35f15d91c3e015957f0bd21234387835f148a292c365896512c61c12525c6e11493222ca404a458e1e0b84246835f09522ab489293031ede200c522951914b9291617087f71006232c18e872704b525963658bfd22d62592387c3570e1d265e44a8982850f1ec40158d91148a34741438d8d0d96390ca5a899f189627949898996948b00ac3d88d91050e363436587cd1492291430cc7e3096e0d641708ef90c312926365899b148b0c046b14287850e209c68e42878bda1b2c1708287194a1b9c382899d133e431446f89e5056e44ec6258d6303da125471483e11aed0a1e36586e5050a267c46f89e5056e44ec62582871ac528ae72188e907c1263e365870512eb453ca0a47b18056263c3d88975111604245158ed294771a741584a37891a4ffa4bad3bf12ea12ac0f7888b25de54b493780ed1efa20941a2935692eb12ac44586f925de03b4054968d2a3e1fbc3fd80bb234d1ec64c7802b1b22351436587b1194a1b9c25280f50c4643144ce94eb0e0a19dc34285df1b120f944ba47b19b2235144c7802b0f6234743f48c4b146b12e437c8a808f63364436587cd2172312c2f480f91c8621844cf89a30182237c4f288bd2d4a0f5489d90d9023a36240988d631052022c3d84a318ff63df2516d6a30b8d28ae07b80f9190d28968de91f529890a7e14f8e2c931f00ac4c78a250b3f4efc44581091b8e167a512c8c7144a02146cc8c592e7235c2512d3bf01d6289473e8a2b0bd23a12515c80f1d25289651280d1019e307a512cd25019a31524c7cd8d1b22) (q (ReplayFast.packedGroup 6 0x160a525d4cf11c528c637293c6939f1e840dd4905894e10dc26b48ff891a577426b400b895a002a15ec2bd241a0c6a427c6e70c4646fc69d445988820b4a13dc27b08b20e0413e884e8cb71acc32d48d58dea47a244fc60310fa21dc050487d807e00ec316487780ce01ac9e8478fa8be31f214fd58316e90a6e89d8c22852f147403c42938f0a0b4a10fc0871c81005e00b80092e6a087a148c293053e393414b901a851b3d14148829b051a4072148d0670522403a2d6c06f00ca0b4a1cec35705c212349ee8a5c869f1acc35e85c685cb57243d441f1a85e5d2a0f4c58d01fa55020a9c15303d216b417287cd069e18640f8434f8b5a0b944cd86f70f9a054c248828325de12e4005824f1b76484a172c15303d20d3c31081f1821221d476941538b5a0e740a9957d0dea3b6c43b835905c21244525887d09d9067e37b818d09e9054e0a985ad03d21e3c08488750bd221fc4078ebc82a716b40cf81f102a5067e2d6839d0df607a42f486f5120a042443a887f10121fdc2fc8ec923d21a3c0cf889f05ca112c8d0489f821221d4763487f82123b1443ac0f701f23202310c6f529010c760af969085cb21144208237092209041b187a3063a587c172832488db20c411b428385ca4d3a116c4912b5907a62d6849103d20a0c52585ad03d2054c36d85990c060e1c17786f503e2377c54886c50b563e7c43a8f531efa093c3fd832510fd07c637a87cd0db6180c248880f10121fdc0f8888710ee093c41996f283e311ac23690fb0641054e14185ad02121664301838705de1bd40a98ddf1f763b4c0888e931efa0c342dc8b0c82a71f3457781530d1e1a440f886610cba21cc424887725d62b6411680a728c601e20f8c6f503e202848eb806b29a507c637a849120223fec18683630ff247a4443844b08d25fec31083bc82a71bd430185af10ee156c11681f102a65a0a43bc87315e116be4198a8a8ab7180c335807524c107c636d8603045a4ccc0a981f1014245c42d79010850716b436d860303de1bdc4cd86c50b2642020f4c5ad09220d3c525839d069e17a437d86cb02120a0c34786910bf207a47628dcb0ab61ec607c87b08ab71bd41ce85ad09220de48f48e2911aa1fe4171840526d258da141c39d069e16b42ad81090bd21b2c37a88ff10822114424823710ee1ec444f8f7d1da60d8c3fd82831fb60cac7b3489f901e20243fb89cf27a2485444f47b1af5631fc6428bf109361ec24e7c56722ce5824bf6889f2f56317243bcfbb1d8a372c55a8fb310ee21cc1418fb51eb61e9c3bd805b06561f644e7890704d609bc2078f6f1f06202cafb96608ab70d3c084839d0b5a23fc2ad819f146221fa2adc5e915523eea0cfc6030dea19ac93080751006203c3fb85670ab647a4443977f08d642f412680e7002e067c0af97b721ad2aa60008faf1ede202c55448ff8dea042437d85f90bd207a476288ff108a21cc7da8aaf0ba63e82557d18d2726572480848ff9f5e180c00092610cd623fc554c8531f612a961b1977e869f16b4248839d03de0d3c2d6839d120907a637d85f903d1241637b849125de12e455797352db648146dd951f120a585419080bb15522a723c7c6910c06494c0c685410f1e4ccc24892ef155e2104b6d807124262414358824f154a06ea586cf9f161321d47a94b07a9c602749c9487990f20cc21a7c2e1096a55f41ac960d04620d3c43ecaaf10f92c06af389a895e33b2c1924ae98dca16342f085d68b5b16b433a839d15d22c022d6cae90b5a0e7461985e90dca1b34382899f11be2bdc15b8d6095d316b41ce8af115d21b3445c8b071c86267c4d488df12a2271485294d7121204c4b488b931d36326a583c6cd1172390c4cf88df138a429464881312d212ba6583841f098a251c862961915d12c1e4b38bf295e32bc43668e43135225444cf88df138a16b485281312d2244a458294c91ab119d636686751c852bc60d7839d15e216b2581c7d32e312bc623e801313522544301868f15e260cc929884918612bde8ac8da92d212bc65bb94c9213e30c2572c705159f2af44cf45ad8bd22bdc1ce85ad15e21b9c58086cd0e0a2b3c4ce899f218a2794572910f07c2355446dc6f511b52c060d78c3295ef2bc41ce85ad17ee5e9c3668707133e27945644af1873a2bc424f94af1172127c3428c3515eb578c863970495e30e742d68ae915e21c1c4cf89a913ca254488786f5160a41ac64588db18f92bc63668e43133e27948878685191d2ba65f981af835e517a4e3c7a70ee23c7c4e387d889e30d6427845ad8bd2180c1ce86fb0b5a1a443a592ee95ab11aca8f45ad8c061bdc0f78ad515d2200c2fc8aeb0fee49a436d95490d8a198442085ad277a5e2418f4aef8a1203842e14aeb901e3e523a5c18d0dee1d2c9294ae9a9921d0a572d13b1a592b6e8278ef30226390256cc3630f42205256ad4c9088e1ce47c845858a0a1612566cacd15aa14bc8a14ad59f4a15247044acd9f263e6429e8e0683e307c4b6443bfa28a00fc1df422d845a036c0104ac5a18a11f43284ac185c249e255dc49f2e0906062098180956b1e8c1b1881b10e6205254ed5490ff249ba544c32b1eb92a0e24a84c68f5f1b9cbd447438e72111c7c145038f5e02ec2cb439d8dea125436e956f073a2a74348949702b2378455085030412035c538926127a2) (ReplayFast.packedGroup 6 0x2d361738b4c9133109c262487f88de11941e040f385b603cc44c44cf8bda21fc1c4c6ad19f108de1c4975081af035c8d487cb046e08c4b5d40d786b20b84258849503da3e2406b827b08e60d2408084ce882b05d420a45a5931e31b222dc4a529c1000e22d86530b4a2f6c55a8bb108f2000c46d8bd5033a60ca5b3c9472d8d16964bd85a496cb180c5ac4b5b8936127c64d4add810e2a7a2d2c65308b6000c5ad8ab515ba236c6ba84190dee346c34481ed0d96121c76d88370bd23d8c3838d61133e169430186dd22c205944f28b59054221b405b8021105201143194b5fa8be4e9c6b04add8ca6116c651865308b61a2456e8b5d8d96607c6ba4b5b92f6194c55a845b1a3652d46244b5588f211ec60e4415810e10540e14a0997f64dcc64845cf976252cc5bf445b8bda2ad42e780031412176c372845a8b9f17b42e7800309ba2d525abc49b236d2d562ca86f71db620dc46d85db156a343c34484190e0e3d8c4cf8d0511be0adc9d38c18813f109423f809e941353242e7489b933e1d9a2e7c5cf1136194c5c78ab52b662e1a44dc0030dce173c2ed88db156a17b422dc6c90e0a226c4d48951131e116c5d5472d88f21cb23a1c35d0fc248922e7cab50006173c32985ed11b616546398c7109361d0a2e7cab50d921b9c2f6870513522544329800311b6173c5044b53a27631ba5a8c98f18b52d3625791f89697263c6384add91b6000a524c47917dd2396a438c7290af48e41674775856a20620d9c4890d9206ca069c16f0946034a329c0030bb71bd4524458f8182215a169c82f29190a1625082612e99014e0f29495090a2392001c6cb050a2ad40298cfd177e000c2718d3b0d1252d4c0f8c2b118e3212029c6cb156a0a1400180530bd22ec445387e91726231c5bf40538006014c463868900060a1402986f709562ad437280f90bd2390c4ce899f134626848ae89e5117a22842c787e9301257541828c4f105e01ec04395611462138cb09879f186e30341b3843b05a5163e3728add183a222cab08a3109c66074a8588830fa61d14689882b106e176c2ec84192f2e1dd42c7865280a7042407c85e90dea222cab080531de52d262f488a6960334c49b98c2a850b17b414246ad8d921ab22f0c68916e50a160018ab50bc22c044459197050a1a244ba8706850b1b2467b86e5050a1a24c0f899f18da237c46382b7182513561b384d4968b3a4c5a1c0d12fad2c0e07c8b028bc32d0c37b800316ba03bc37282852ac226743e985e09687000c084888b2c852cfe7d7880f1f8d17868ae85e0967b1a143448b90966b122459a49db93b63baa544cec715123f0259bc83302ce592a59ac48317e52cc6a0a8c6c965f1a243428bbc965b10945b44aa9819e034460947678dca0a120a7c491029d06c63b381b0837312e40dc42858d920a12518c88b155117862f08a308ac312042b044ef88de13ba288c4a70a212c9e55a802a964701949784b21895e399a3aac7551e45215e42b82e109520d5c6df848d2c612c7e25c8dc0879f11e41e74b1d893e567211cc35d04712c5e20c8b1696231b3438047b78d9612743db4ad98d1210ac3f2c49f02e71b2c23e81728f7711f436580aa8f6f11f40554153a82a2eb2069c13b3035000e2f480028193560ca8580d301921edc3dd899680072b643f28ad90006054c26e8b9282a72b640018153161f13745c44b0da1da08220a9cad9000613740238153170d011e24e804695b3000c56c8d4319021b9c4c7815319f12b663658003156a229cbcf4a098dce1b2c382899d218a28244cf89e5113646fca0a8d0e94132f6c8df8d74878b0f143da95928d5b263ca0a87bf0d5a4e3244dcbdb131e2eb219dc32b1eb5000e19d800311361b2c5df86e50e0a26a44a8909f299234ea44dc33b0006054c26e849d17621b2c23c8a088677054c0018ad916021b243728285133a26a48ae89510676263c44d4b018b2a2e9a56ccad90005011e3df804695b31b243728b0105092af6a0a8c129137427c67b474388fa1a24215981483d71274b63400380061b2c37287430e0a267c4f2945f03d635823a1c0030d96054c0f583778dca0a144c7899f157a34120f5c1ef0dee180c36e86c529924584790874301d903ee06892b4800707ac31b8ab515b21b940018c492966346a001c6890b1a1b943658701133a267c8ae88df13ca2c340f284892b0a07ec0fc8ad101a60324099886f25fa21b43db87bb10560ddc44d80030fae03ec5184b0da3763062577d45f18650cee37b91e925fe1f4c57741eb97b61b944c781531759048e86c80d30246050c415833b03d52bc623c91e495df03bc518404d8a0a01323a1c5e90e851ec65d68bdb28ba2eea3a1c743156a1ec4b6d921d01de1b2c721899f1346279445e811b15de03440678c1928be45846824aef9a3652d4a2f8c4922c2358243fccf901a2350a3a1c5e9156a1ec456c8743101e56da3d8c6cb1c8626a44a884c520d613742098bb88e871d0c97786cb1d8a1ec443f4ad999f216546a14743a74e1d0a2cac6e5131d0bae2ca82ea8edf120c926424b84961dbc01f82ce859b0b34169803d014109ee170827a88b3116404e87a322ce5fca22cc09d0f46116255ad3bf02a52abe253908e94d35dc45344273a9d20b84153827314c644444d39723046d2aa63ed800a95231f6c0dd4a8b8a02)))) (q (q (ReplayFast.packedGroup 6 0x2ae4c7937281071a9445440578df6000c08280bd01560cfc1d780e701f619f436583f11342149c20a89a912a2427c59d88a1133a261c498817503ea1b8c1c3883f08322b8c325864f2f2e0f6c0e186af0bfe015c3bb808322c2051406088c512022244079826a81f717a426e8d7481cf02f41d786fb0006041419f80ab0d960fc44ce899f134226a486288df13ca149c4a880fb25de49a4afa8f59001a039c2c7867d0dc6427c6248415296e542c86c8ce31a361ed441496108b1f1b2c6ba8c412eaa2dac44c95830f6a20a466e961115910ebe001833f075e1be40f7848b095a222c19a95610fbe49bc3c78988875f0cfc9d380bd01561bec00181050c36068c33e86e3067e1b2c1f8899d133e431446f83af0f6e10ec20c8f24875f310464d94b72b06213c2c78d1281f719f407d861b2146427c64d433f817a19bc1d788c7067d1ede33e981f07e2319c3db89a0875f02f405580030df6041436583f113422284293899f13ca237c4ce89310cfa1b8c4e895751ab22c540ba8419107e2b8ca8595832fde070c1ed9797026604e4061807d075e543a30dc17502e2326a07dcb5d194502ae05586cb000603ea055c0ab0d96000c30d802b07e2267c4f280bd16bd1f3e36597548cdf000c015866f0dc61b2c06447bb92fe28fa337c5251ac1186e33786f90c3602aa10fc727043d19be19f93a70155117e5288cae867f02f40bc86cb067d0dde2f4845e867f0fc44ce90c52e2609462928c90843f1f7c19f40ab817a000c10f802b0156312436583f1133a4314aac8bfb13422284293867d0dc610ac3dd849d06ee30aa055c0ab04a21b2c001821f00560fc44cf86e3019211c446f80bd2b32346a28ac5150a2e265a238c379049e12443e740ab8d96000c05e821f00560fc44cf88df26e6358423e825113422284293867d0dc610ac055849d06ee2c02128c6cb0006087c01580bd07e2267486286e32e26328c064c6890191087e36580bd000619bc33e83f1133e11c410f8379085e122c128888b066a5d1c6158c0d01f217a456e425189164f3a10fc4710d96000c05e866f07e2267c46f89d126e6237c10f95991a11087e445926f0df255843ed827f146e0d94a82843507de094466992d52d5a087a238c003017a19bc238842f06f2122c36583f1133e4f3c5fd888b2c52116c61544718d96000c05e866f07e2267c46f899d218a282422d93d3160203bc445835f0fc611c2337c6cb18aa1a24a9e86e50e0619bc6b64aef894620fc84b4ac9819a344a4e8c525186d26568638af0931f04ecb5b48e59a325614623447189da274423843eda83202a423283ed069523361308f3c81af0d64258849503de0b8406b47b78a4e10523a4c41107b50fc6371944e877f1b8c3db43778df23b6c41b84e510c65e5c97792690f2a1d2407f816b07ee0fbc14c81c31eae0efcc25429b892256ba05ec6c9000602f407dc02b0dc619f4064c70313522544aae40bd81920fc405e93a70bda0dda064c003017a00ac1f880c901f502f607d88c701f61be41f88179097207bc00180bd11160cd4ab087df0fb649bc3e9829b09162624176c34505da57d496a40bd81f60fc40bc88cd0fa619f437c81ef0bda222c19a87db24de09fc14d848b217e10bc28883792c7e2bac1769095017a184214dc6c90cfa17b43718701133e279446f899d22ba0adc9ca829a919b03ec37c95608f1f1be425c95ba8b4b0174a8f43f187e203ec00185a48bfb125418545a58b4a12545ca45a58df212e40f792ef24d236ec2d2805d08ae041a02ec2e300ba57d22d2c6c9164e19f42f686e30e02267c4f288df056e2bba2bbc175107e26521f8c48d0d922c9c33e85ed0dc61c044d08527133a457407d86f90006231c1b2888b2ac24ffc3e983f101de5c621f8c40524de4b540b583ef2bea3d640e180e72cfd03ee1f880fb0d9205e433e85ed0dc61c044ce90c52e2623921f8c0fb02f2000c364867d0bda1b8c380899f11be26748628577056e2fdc0f684950b4a0b8425b83590fc62b0489b8ef907e20e4c3598eda8b4b4e9c5644577a9c24f4c24c80ef10ea0b841ac920282f3000c01540fba77e000c01586c90cfa17b43718701133a431444585fd091e26844508527133e27944b780fb0fc6550c1af9629106e10140bc8577217e10ec5a5841516a115de3648b5301a24f543da94032f2d05e6364867d0bda1b8c380899d218a5c4a07dc6fb000600ac364867d0bda1b8c380899d218a17f44d0852722ba042407d878f0b4a03e42c68f072e322ba40bc8daf1e124bf42fc87d70aee15bc321859b02ca3c2c77e91851d691e3e364867d0bda1b8c380899d218a4fbc9e9898f1c8903ee364867d0bda1b8c38089a3117a267c4f2899d218a5c4c3c780fb16a517f607597131689166e043960281931b24371867d0e06267c4f294150d921b8c33e8703133e279446f899d130e45745688c1903ca542c1ea95831d5a166c09992fd0bfa2f7406488cd0c9d032628b851501912f760b5864325aa03bc5744bcdab4e343a5d0c13102c605440e0816b09e90dde3648376972b12e45b6c6f906151f3e4f288df2335093e12084912b5e0b8c259837903de4b34127824d04fe0a64aa487cf25a92da617083570fc6222c9fe98112a0248ba564c6e30cfa1c0c4cf89e51592116c2928d2c9523552490087df1521) (q (ReplayFast.packedGroup 6 0x5a343c7951f0f622ad402e47b1a5de02ec93481ef187257d47148475187200ac33d86fb0bd21c1c365899f13ca21bc3da8c4100ae1ec2620cf49109a1a845758f7098731be40f783dd000513ae16c86e501f217a491d892512461a9c2754c2d810e2f024b9c5e5188d0ca6498891d082e39dc19484008dff25fc4b990c30dfd303ea9a8c1a978317a407c94911d552ee62f480f92955206636d8f4909fa5a9436088190c652e664f288df0912560c1ea886f018204c43da9328958f19ec5d143eb8a12141c1f5428598620a14602497b8a26422a42ec6890cf62f02426cb9f24de55243ef87eb119e20c497c4553ad222cba238c6890cf62e021e3c67705621802171c19525d50aa617180be83ab144c56f85530d5e21320a7c95d029e1be44bd8bb722b643540ea42a58dca032213cc85b0bca303a0a7c95d04f22c9c371867b09721be4152945908fa28fc4d489512b7e60cc0a7959f00ad0a9613c8b270cf61b8c2488ab508fa28fc4cf89a913ca25445b595bf306620a42d282a5278a3092152c9e516d620a43e787b511be1b2c23890a52fd2331409880c12c2109e69d384bb08fa1b2c5cc83c7182656cc2f486e5002630ac8db899f1352126c4f28951184a057c5b595bf06f210ccaaa8ac71052300c1e096791086119412482a505524d3c13c43c7973211f437c94b50bd21b94009899f1352237c4a895472b7e33f465a815f13ca2dac41487cf0f6a1b2c46f97e90182172c28391ed0db6511425d81ef236e126c67b84c506f210ccaaa885b10ba4f3c13b83c72cf2285c9aa8f61054a41425cccb9912f62dd25ccd4b512f62e9a0a7cb99029e2ee2607c5130aa52fa6c06802a97c719ec01545a583de16925f0c03924652f76b6d921c960f180c348818d0a822c1c9294bd98df618043508fc68b4b12e437c85a524d107560158d2b0bd207525d8c1311e5d2e8e3668f1a87631e9c1d846878d0e53d24ebc88b0fc6445a4eac82f10c627544eb898713ca5b8a5cfc847108608ac467486b86da11fc4a4886b12565ca25b3c4af0fc65cac729834a92771b4c5b3984d28964aba464c6db119121ae4a38949127627944354b958eba48c43b1881296ff50d49c188128b8f491c2e34b5f88463b625aecf45286a4842467c5c3234e141c4674b53871e25225a8c46325cd2d2e004800503512d1624b8472899b49a425c81ef09a61334977926f01da0d14b6e4b3b9cc65f0c29c8e58962b01242874a5194a231ea580c82f12ad2b8e63d8a51192905a600281688b4303bc14c92d484f306ec2d08278838329c4a4e414d86fe05349f140838276070404180aa9583335c1b68cde91a719fc9d040838106234a528c23518d5171e91c94350b8d285e2e185c50a12164c0104927883e249a509c1d90cc2078a506c23519bd282625891aa932b265494e49dbac360b124e8c14b02b600824a0d3ed08a22c72493c42919ad22a644791af27ea60fc3308720912303e407b8b88903304c49d548178912121c5b947b7849a00821e9c6030d1a1b5437989532ac603fc0cb822107a6191a308ca5f0c211eae21484be87db5214a818af0851f129c44587e307da550a0f4c1e9277e0a3a1e6c88f15590cc637688a8851f07a44488a5f079a2ec45df943b01d650ec5bf8485019a0b648d787d30da6566407c88dd11c6497448e891906620bdc73e828f06ce2e8a337c88f1d25103e1f08bb8879b50ec447866e863723c494e41e99122297c44881e917b60c6c1e68b9287e73d344a382aa879b1bcc5df80f917b641ac4a3894922ba2224076861100aa1f4c5bf8be1076a54d4015431b81022efa155c49d081d07a644887b707e607a45c785e3177603e43088a2316f507a65dd80f5094a079c10586cf11121bc4084858d0bc61bb4af1935303d223ac3e988df124e540444282b70bf6118423584b316f61b6436282ab0bee2f649dd83cc85571f4c5dd894106c6205c40c89db0f560aac18d494197a22eec5cf94631281265e24490f487e722441f987b69283098477043f39282265c1f98b8917321844adf8b75141a25221f9c941132e22244e8906b07a225345b886f100aa22f41f9808b1fed2746367849d003a41ac4a688bd0c222e145c586f100aa45844e88b90932f127c4cb8b9911121bc43678e152b7e59445db894d16ea01548b088bd177a27460609654932f11f444495650dd64e64015498f8fa62b2a4a0c3631ba523069f7802a91531f4c9a9440f881e12f242ac27f24951ede4488a5f112222243db8bdb17622efc24e82d910aa2e4c07686110fa625045bf485588f20b6444480f510aa251c0f54855918257e42598bd48f6f1edc5dd95b3174d1ede3db945d17591ede3db945d10a91ede30887b701022e1a42ac26b14262dca308c88901da12e40f786f10db22154b4692ef0406140c308489191224efc454439da3623be4bbd839c915322a40428bce91532fa45da8899905e4e44a0b489197be2fa40428bcf11221b3c70a882f227656cc5cb88f913da2ed45eb90b101ae0fec5c1489197be2fa40428bcf083e11dc5e1849d097a2524427c9e52e9d1ede24e86cf29a919be135935a8c37000488a8fc310a63f2a2c7d7ff0e2a393a1f9cbd907a22df21d7c447206909ae06880cf16e505160d18a168243048450d40fb905217c2079c1ed092a2b02073c3f32151) (ReplayFast.packedGroup 6 0x3ad214fcb890d120a7c5f886e5296e0ca69df8c6c853f1a2424585e922c203042688c5d051b10ecaf741478aa6217205ec05d028e02f402b8b8911724e9c5ba414780ba051c55a82ef0b321f34146829f17b213f4b528f9f061a2c2214fc14721721f345938105156a203c2f481090df62cfc3838ec50d42267c4d488752d4a237c4a884c5018210ac14f428d80ba051c3e68b27020a2ad41468fc717b217cc40d857d02122b6a146c5e905190bb60b88376851b017437d81470f9a16645938105156a0bbc14686a11f7e3ebc3fb88091f82271c7de428d8be63dba0a3c147051a4e9c2f48707133e26a446f8951036211f4261849f161d0a3633b8b2f020a17cc01586db09fa180c8ac94a10b5e20c4142c22b0c2d06c667c9599184d053e3658af2828f02f402b8b89174e1cb45df41058c6e217202ec05d029e04140a38d2d277e053c02e8105028e34b4abd8d3319ea06c4611824d8d9a531446f899f301906c60a7805d020a051c4638d2c828f1f040a38c270362350c2f6824d164e1b8c33d8b110cb2267a126c4cf1a8506c63e09313184e1b34a5a8cf9164e19ecc06899f1346237c4f2896902be560c86c950b018220a43da91ed2c2217a46a08cc70116144cbd940bd977602f46a1410580ba1bec14688c7111649bc0828bb71846015c37285e90d9a12243448701296a0a14c0e899f19ea34cc272882911be1f3440c8d2f0d4225ea082c6f92ac21f7c445926f118e12e40f786fb091604145ba86cb091209040098ab5146e0d9452b899f131210bc8ca88df2a0a11bc4259547049a06c44118c39177d041637d88c700ae122c37c95610fbe222c93784b903de0ca4082898905da1f3451b8a57085e465442588230cfa015c37d86cb07e2267c4d085271872309420a8c0285db1be4ab087db1116290417643299116231c55a83a0851b01740a78d2d0bd21b945dd8689051a4e9c61385a5296633e2146cab519f252dc9d38c26850b017455a94b519e909065ba94b5174d075639996ca827f1be425c86db060e3ada02ec13f277e017409f81d522f22c9c0a78c3305de17a407c86cd301a267c4f288df133a457433d8b0b0dc60adcc0e83d52a163584414874f105604c4aef8d5f2a6a1f5c1d8413f83aa01740a7828d0482222ca0d805d03aa0a340a7824128ce4bbcabd802b0dc603bc37c95610fa6222c09f8c15050a19ec2f486fe851b075402e814f118e49a4682945d030623446b04243901e202c146413f92b23d9c255805d2d1a04fc7498261019a340a0eac1d500ba053c1948b270df2090c5e38b770d9a1b8cab087d301f2390c4ce915d272a194ca9a8bcb0b162f243e68f4884870754593824308da123455a888b27fe0d949378837067d11b636583f0867f101402b87cd0cfa1bec4d088a110ca1e5440d85f30d4219f482a424383aa01740a78329164e19f402b8c33281249a44cf89a102d62794293859b199e0a0c3e6836309721be46dd926925de2ad43c7968d2a3e5cd4121831f2bea118c122827f21b220a454843298dae42e419f41d580ba11b40ea8328848334143f48c3283ab11b402b86f9029e017439f81ef0df655843ed888b0fa649bc41b81d5020a090433e81610f9203e42f48add027e0d9c27386a120a90756ab087d309c6075436686890dca25dc2c583dc83ab1a240ea473f9a0a52d4619446d829e017423686d7918e2f1a236c05d029e0cfc463924d0d121b2c236802b301a267c4d189e5117a21bc3da80f917720c1406096a51abd11b646386cb0d120cfc7218bc1133e02244f28d5f0be61a3c32f432997521fa45bb424184822ea4a5a8b7684831bec08286e30cfa1b2c1f8899d03aa52dc68181750f61075660a84eb186105feb6d898a827f30143f48cb6816313940bf954880bb07549df814f00ba456c01581d509221be425c94590e7e584c33d84b90df2090405886cd0dc61c0c4ce85e901f204fc5e094ab0116030406783291aea264c6b94329907e0ca209fc6cd0dc61c0c4cf89e511be26744c3915d19b21b5cac1950b107e338c06087b52d4a3384289813f15bd02c63718c3d181217a407c883f0d960ca4058424182be10fc1b1824120d208b4b3c878108d9075602e81d50f8312e4a2b473f83de0de4219818b15fa38a4aaa92d501725b4c13b810683ab053c02e92ef24d2519c077816b22b600ac0ea85e90cf6122436686e30e021cfc4ce899f1a1e45744c389e510da20fc36b8de71052346c8f68d18874f1e9c3eb87c083ab456c37c84b928b2057c01586e3183217a433d80f90e0e0e9c3658487295626744cf89a3018245744c389e512d2602443788290f6a47b42e58c4709e607521d3cc19074e312237fc6ff1245310636d85070c65171636d88df13ca0f54ac190d92a1604c406088290f6a1714183c6c1060d144612497ca8613560ca8580c106110176288805c860f1b6c18386329873237c36d8489132e206435049778ca625dc75546538bd203e42ec45118df24bbc25c951f017649a40f7878f0a2257d41ee8652874349bc07687db064a1f243c4848b0df212e40f783ad09ae2bac1d044eb894213aa520c0ed03de144452092c715d621321d6c6db07ba180c41985072ce20eb431944e78be6139a1d0c3dd10820c942c988cf10660e8407247b18bd203e4b4d405d829e1be425c81ef24d2))) (q (ReplayFast.packedGroup 6 0x2340b28076828f569c0be90c5133a4edcc0686a50dfa2bba03bc08d095a051c00a801b00ba222c0a181092d7e06cc03b416789162aba0a3c015011a006c02e8167028e059621784a72a19051e9df888b028e1b2c1f8899f0c6e068c02b86fb1e662f640ba85f30b8a2fd20a3c143111618dc0d180570cfa1bec0b286cb07e2051c4cf848713ca21b443788290f6a0c1c7a486a1014e2c4a046c01b002a0234371867b093a287a046c01b011a01745c7801503671294365867b0459023600a801b00ba0efc04681678d96116a046c67d00ae1b2c1f8899f1346237c4f2896902ce1f34acf8bf709124364ac183d51052030409888192cce172c6508c6309e61794046855482cf19f43718c73274e01e6a5b8bf6802b00ac00a9697002a01740848ab500061bec256888b09c61bd444189e11462050c53a807880ef2e1407c80771719051e6168c5a80f3122c30186db1066141c2d7915922c619743ab80a702ce01e4a7e83ad09b1050e245828c802b0054015402d956a42cc63b4015802a00b4017801a808f11f4ab2402d828e1b2c00a801b03f2011c016801a808f011c62440c789121b9ca7582ff0e0625f402c40478dce2ad45128d1a805b17b4453401580ba006c0a381b3002a2c9c023800308fa1cbc19f8c70802b051c001805d003606cc0fc86cb093a06ac54d8bfb0e5e326c20992af002a2c9c63b401588fa60cc4a488df07aa00b424e8413137e20acc26874f128e24c448e81e505b224ec3dc80c706e6050c13188c5065a0054449883d07b507e64f88002836701740a38ca3050a006a091c48903ca1b24372858d0ece06cc49e899f11be27940fd812303f10a1655a979c828f051c015424185b250c20a3c01b028e090414284a50d960a7c33b86030db6057cbd7862e853f12943738a1e850b2c9c30186db274e1b2c142929d0cee23ac862894703d6265c2f0428581fa526a120c14700364e9c36586db0c060904348831d094a03f494e87af11d6265c4b942418c065e8c33b929d11d6265c3448b7a845b03f4a754147803601740158603045a051c0af8691253620a424e88fc828f1b6c301822d028e19dc59e85af0be6456427e883129420a120a3c49d028d08b6365822d04822fdc301869115ee1b6c4cb8ca1133e1a147554241a62608b65c793a717ee2bdc6508ab518e656644be8686836346d45d18a4882ef56ac851417391ca361a0a3c6e5143d04864cb868523c5006e013805d18fa006c0908cf5164e051c696817318461b34c06899d218a569c6958437146d05ceabf801a828f009c0908cf5164e19ec02e814f18f90486013805d18fa1b9c00d81211a5a18f4698957f184652dca5986770d0a177c1588d2e8243017401385a918f904664a3804ba18a5862013c027277e017400d802702321b9c21e848b0d9655fc0258c130912048433d8685005633ec18e8cfd0bda52c4aa341218912057c37386cb0e0626744cf90c511be27949e7954710da0de467e8829028e1b6cb8f404b82321b9c09081730cee19ec015860302be10f424594b32bd6177c41493c52cf218c494d876d00964c9c287836708b105ce37394b6824355fc08c86e70d9618f46158121301a1c0c015831d2fc50486abf848b0d9626744cf90c513ca602441493c507c2309208cc3290dca55fc5f894b72bd627e43428829190a47b4641402780ba006c0138119024219dc33d868513e2006c36586e708fa127c32890c52146084c0af816b03562c9c01581dd2a4a10fc14f836902ee03ac5548e7c824311f4373849f0ca24314851816b04261b2c0f3801b03561c0c0b9899f080a104c21488df13ca089c02c8b6b0f9e20a43da89f1184a300c0af967906f212cc9fc822d04920ff42328abd04fe4d3c61541198036048433d86850232350418e8d430362309c4fc8b2719f106c68b08b27018217b41c4412180ba006c01386e70d961c0c4ce899f218a237c4f289f1184e436441481b109224f141204027990211f40138bf1024219ec3428c8719061cbc57b8c7f190a0cfec19894f05db25fc3b34121824209e63728a3e8243009c5f8815f0d9611f44cf89a31352048446f89e512d2254424881fb16d61f3c5989833018220a43da8c8518fe577c2e5872f098a320c2798279190d009e365849302ae1b748b08121301a321c34886031f1a009cc01412188fa267c4d489e512a22dacc198829278a31fa02cc059024207e20bbc05908fa30ac69d8af9306605dc4a488df14350a7e301815f063a4a6c69c88290301090659395a7184a22e469b417993a2078a0a3c6e7296e33fcad38cf6804f1bd4301831d266607b436e916128f62ad415086c50a0a009a08cc67b1a89041633e81048037006c5db805d18fa1b9c08c82ed1a65046600d8bb700ba31f408c86890d96607c2718d2a8233006c5db805d18fa24446964105820a5c4a05ec4fd2d4a5c8496b401b80ba006c05e410591d23aaa00dc29f03ce1b9c08c805702f22efc08286c90e062674862915d1122083c00d8ae8823304640a393bf0481051e08c829f028e567c5d3414782ca051c36586e70e0626744cf90c513ca6024414907b081d046614f8119277e1a24365981f0dce122c256888b02121364769842f1c8a52dc6124119853e29644d188bd133a43148b0816501821b9c44581090bd203dc1078119035a) (q (ReplayFast.packedGroup 6 0x12dc006872f28a61b94b4b816b159a1b2c381899d218a067c924932d1b3a09f48c08edb2f921aec3598633076e1dac88641cf8c3a0ac20cfcc65214633820c0c00d02be07620bcc9a912a2267c4f29809054900ce977837b001a00cc02690610df212d4bbe80ff13a205e40c6819f05fe00fc9c994fa82f300cc00680ff009a05e404b835282f308e4015803320c2003407f89d101de0dec37c84b52efa01ec0bc961b03f64ddc1e18b471052207c4258231288a58e4076833d0d9606042f48242830306042f48679153d05e6a33800c809b073c9344033801a27c4977800d02f210fc11c837b03f2099425a80ff020253444e8944501aa00cc1ca833f0c0603ac026874a872b101437c961b09ca0ea43c092e3232a0e521d4c02b0752161437d86cb0bd20e8433c828d2f8614242fc4033876600ca1d4c67b1c3d0e866708cbd263a302a0bcc00d03f205e4977437786ba13b20c0ccdb030233820bcc0ff020205e2132c379031610cc3c192d503c603fc4e841f9801a27c4006946706f61be425a800d03a20ddc58382df04ca207c425878103f10dde00692ef020203fc4e880ef0df212d40e8867706ee0f0ca22861d01aa56d42f480c129550dde1bd800d25de040407f89d10df212d40e883a906ee1e04941919510fe5ac21bbc239075200ac371800d25de040405893272cb219dca4f869d06ee203c40285c304f226a44a883a10bd21cec66d8c0b160a33821bbc00d25de07ec11c837b106e040407f89d10df212d40e886772d6238e443f86cb10521c0c4cf89a11352237c450895106ed0ea6348800c874305cc2f4873a82e726a44a8899f11be56fc0b9437b8df23b6a1bbc2a510c65314603841318110dce1dc83a8833f4ccc0cf4353a88a0a54010809129c50cfea228691011a067a17fc6970132077a152ccbb19722c146004239801a054e245843d14e501660678ac8801b0e1c03b80592d26016455a8b2709220e1c03b82e1001a068c25b83590fc64f9c30c84ed1b7e17a489b87c504d608e432b93630f22200c000807f9e5219147d0405980b2015c152805900ae1b2c372800d0e0601fc4cf816513ca0dcc0a7815317b50a9633d80030dca2f9c31e8bb280ff1b94381899d133e43144f2837306ee569c0018be710b22eca02cc059274e01fc30085f3078e11c203fc0590cee0e1c03b86030b5e1f8c37a807f108221141928e53269d01661d886e70df60a941bd93a70d961c0c4cf838700ee1f8c19f88db00b2127c5d683a116f5016640b86e70e0626a44a8899f11be079c17f94eb044e03bc02c949916f61eac5b8433f8dce0a949d386cb0e0626a44a8899f11be2674862838700ee0d4c1df95a707b604c41f5833f1452031a1f5c7e30db61bd403f8841108a08acae083251066141c8b143db902e0f54c198b7a877f28540638b7887631bec152800d070e01dc5c386cb090e1b94381899f135227944a8886f0f6a0ec45c793a730662dbc5c688db07410ec63f185db028655840b2888b0d7a550c26f8f49075b586c97142a58d120a943738ad9274e0a9452c899f133a4314365981f0dce0dec1c380770df6388446d83ad07425c4c68e43adae26312a1d0c9e5090e21bc3da98091052237c2e288190bbe1a841c8cb3f1ee10a969d3837b0d960a94006838998e62fdc37294b686f70e1c914807686ef2f54a0a8baa86e72e4ca0a8b8686a7127c2518bd0867f569cc0f8b8086530b2c32e8588825712dc439884102550b8e8f79782859b12a426d42b1a64e187c1e1429fad7a267a146d7ff0b1e1c5454c871284d7460c95042018a6e42220d9c217043648cc9d941a5a766011432d412b9ca6232a006c38700ee527c0d986e3070e01dc0958057001a0d6440785e9274e0692006c12b036607bc1c38077001a43cc9d380570bd21b8c07585cf04d639f20d2c0eb0b9e09ac742400d825606cc31b838700ee0694332849325de49a407f8f59001a2c6c10041a58df60a341c380770256015c0d986e30c6e12d40f783270bd21be43f18edb09ca4bbc93489532daa586c7ac84570fa248742e7826b1d0a3a347418e8b034a20242fc87792a720a2c744852913961d1c4dd412b870e01dc14f880f10161fe440295c10df204ac171884d05e60c3c02280432c3904ae37d838700ee0a7c1af86f9100a1fe41ae899b036618dc225812b25de49a407f8f5901ca5a9430086a10bd22cfa095c4b5092644f4a9084ef06f6035427a812b06a50a7e1c38077053e0b8c37c8edb108e49a418783f707de2cdc5b3429f8db60e1c03b899b036618dc25a86fb051a1be476d92ef24d2254c75b8f59034a03fc00686c1060e46543c08275053e5a0c05082cd07660b3a14fc8290dc618dc37d86770d4217ccae687b5147e21a44cf41a5ad6211940d2429188de1444729428d870e0cd403b42858be60b32030c291265e01820d2c44b06f60692129c46f06fa2952116c60303de1b6c5ac859107d507ee1a3962b2a2507e613a90ca80eb01d405840bf85ce02fa0d9c38700ee00ac0018197036619dc04641b3870e01dc00181970dee12d486780ff0436254c01180090b320c9c1c387e31db6211442086610cd208ac7df8fc11f4657040d98779064a54e4285825313923e5c7a3915711ee4d4411e852907220a2c05341b38ea21d4c7cb919f1e8d023630191a480ef) (ReplayFast.packedGroup 6 0x6c2095c0c700b200ac371802d001202fc006803317de1b2c23e814f0cf65e6c0c98c7080b304ac0068033017e031c016800900b2052c0af83eb02a5052e5f7979b18e21b2c55b8de0805b00b4015824d00120d74063802d00561b8c006803321421b3421f80bf02be31d433d980d0bde26a4c0e84b70fc625444148b0510fe5094638402d801a002401980c703ea4284366843f017e057c348860300b2056c4fc814b0059056ebcd8c750d0a3e12063c0bf0066031c11c8123a74e2fda063c0c700561b8c54280c700561b340068009087e02fc0198c730912603424584a906b6267c46f89e5279e0adc436886f06fa31dc41481ce818f003405f815f00661a4430180c70246056c0a5c14b2535056e0068033017e048c0a9957f02af1b940ab415397f600c40ad412397de55fc63940c7801a057c1f58387001a18dc05f80330356054c0918ca2817f05cc01584e1018e127c05f800d02be0024249843f0dce2674862821301de1d0c0c08376818f02fc0b9802b001a057c004814f22c255fc1ae843f006619ec0638829096e1f8c43f8ef882e702fc095d161001a00241ae843f0d22525c095804501d248740b940bf8d96002405f818f218a2674373954a831f003424f835d087e1b9c0af90a3042605ac07792eb03b2025c048802102e70b9c27640bf831e02fc37382390d9605cc381418f80120d74373800d133a43140c7802b2b4e064411c867b1c41064621f81de831f26748628009001a1b9c9998691087e057c0ee90d702d6064404b820f004203bc1738376817f1b2c373954b00120d74006843f0dce2674862818f017e077e1bc84af04e25b443c183f9048e00840b582e72dfa083a05fc153017d063e4cf88df001a057c1f58153031d073e3da96792b8209240dd827504a5063e60c82b71a350606148883110fd055e31e8ca2829f10fc24983792da2067c3c19645004104ae9998157092644f436f820901b223d4538809103bd01662578058817f2f3468e40738dea3b6c31087e32b9a20543cf812a80b309c44594009a74e00340af80bf0cee01cc0048059029e05ce006815f0cee2f8ca9286cb039d0166004800d02be02fc33b8073006601640a7c43d2d3a052e414812f8d9660240ff89ec80b352d45fb4009801a057c05f8073025e052c21e80090d96060472184a300b2267a0a5c677001a1b2c33d802b2a4a052a097c073006600343658c7317de10f409780a3933e390a004c00d0146002205fd3a7017d031e37386cb0e06267c4f29809029501664f288df182e560c86c80c700b102fe0198009001a01cc0a980be825f237c4f2958300f200c4063c829173102fe006815f00f61b2c1c486e70e06267c4d189e512d202fc243863d296e60244378c49181220a43da95df2a2a311c2e587970bde156205fc6e70e06267c4f288df070e00340d58ad11832031c15b90d90946346c4148e2108662e62051c43d09160de4030818e80f34364c048bee80e74e9c23e968b00e619dc25d8033001a2f8c0af952518c20674262402d97f62d6c0164073829e01e401584bb0012003403986e1017e1a4430188770db60c7443e80a2817f00cc004807b001a03ac0188e87152a1a5c2f797a502e609e203cc6e3029e01ce25d800900661b2c381899f135227944a884c5080a31843e78b6b0f6a20a42f4800d06f21e0c03d8033152a575406080ef006202fc4e883c3007a4c9c0109477025d00c65a18ff118ed00269d380310cee00340048433087a101403986e702be076c0b580790d96052c0e7ca2b296a30f20a5ca2b1a1d01e623e8b1c80e700c403c800d001210f4019868500e631cc5fb8ca113f20c746514073806219dc0068033001210f40af81db02d610cc039801280634e9c03c800d001210cc019815f0d22180c70681db032212dc37a87e307d63b6c01880eb108a3a1c0a58115167d056e2f686ac80f30034004843d086610140198be300561b8c0ad93a700f2073c3658703133a4314ad38e20839f1b8c3f240798d961c0c4d489512b7e01e463941818bd203dc3d74179808a4faa0a5c14b1195056e365802b0dca1c0c4ce89a9218a25442628cd92b4e318a0a5d5e1069901ce4d48951133a4314bf0406186f21e0c0cf89d080135bac0e7800d0302078c0ab815b0296078425b8033048600243108a71101607cc1738373135d002601581a900e605e4004880b00c105e6365980d03f220a40bc42438fc6052c25b824313a206a417386f511960d2c3c88eda848701b4b0541cf801a06040f184b706f21e0c39789d1005607cc1738373039e07e64d7867b10163f1a0e7c181001a1cbc015867b1ee1067e0f98b4c830300cc006818103965a5c13281f9033e090c34e81cf308609f4b6f880b25c6550a121d44326265fd415081a8833f07e401984b7001a06040e582650dca5a5c0b5867706f2090c34e81cf28a62b343658703133a43140cf9249265a460476d86bb0d661afc31983b7066d090e3f196df10162004a408a4f0d7a0ba20fcc00d0302072c13296970fc612dc01981f904862d2c34e81cf308609f4b6f932f0f4a2d1cb60427d80122b343658cdb19c2104c1d042658dea284c76d42438926510c90b846f1df10026924932d00e606a493e8009266d07e60068181039612dc33b80330d3a073c0fc96df25c626043d241f986f2))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc11a814c808b011436497ab00950116025849f008a004c0048af51a11012e02280130086002463b8c6f28be0bb44f64019801200646374045ab66012c0098045008600240c2849f1bc220a447e41858d9632446f088291d3623e464d41778b3a05da025c013008a010c0ac818503264a2c06081b10dce012a0d8d7d3282a27ac4b893d48327061436489753019012e24f9415009627b433b87ba830b004c021800908be004c021800904a211e4365867b248905de24d9812809750543df89e329be43142028176802701140048013032200aa009c013009600242928d048027004c0228009030a064637a81ed0d223784a4b83dd0a12119c2c981c0830b00ac4ce90c5030a012c4cf89e5008a1b8c8de898722ba0f945f1852500122c2c9268d5f01ee1b2c437886d0a2654d456f87bd0f7220ac35797931076250c4e487d8830b012c02180090a4a32320b9c4230545012e0228173030a012c1f28e3f0321012e025899c830b01140b9804303260f940c2419380122b3c6374191801208fc6834185847e31d20b9c04502e6127c547894f12fe1b2c47e88291bc22fa20b9c6cb0012010c0228479038e1b942f486cb00260f948db899d133e26a46478499093a126c4c389e512a2006c645886d098a56fc3f18e9b10a2317c01588d304e20d74b85414d88125ca20a3cd63028e3552022c0450dca05343668059221e27b44bf954a829b01140218bf70dce002461980b98bd21b2c57240a38d3a0782022c045117206440224079830a0532022c04501de01e4373849f158a084a03cc043001202e2022c04302e601142f486e500f21b34382899f11be525402c83fb1a3501e60758c1917ee312406895bc808b05cc021804511721b3401897e911be028a022c96700862fbc03c8479008905ce021800902e6064c33a8059801201620c9cc3317ee17a407b8ec50be60064623417382e622e40c941a5893e5bba0c9c1730323010c33a818f801252d4637417392ce11f402186cb008b17a4372800917e6390c8db89a9093a126c4a88bf117ea1cd4022414f91be226a0a5c009182a18f461b40b98d962fcc417852511f202e2063c1f3029502e65fe8e9b17e901e636686c917f5013641b825f07ad01165948bec808717a4021804d2af6011402e404d866a010e25c86f9009a2a04026804309721be40f7800900f24bbc0c68e9b0c0619b400b821100e25dc408380b9168901e62f48009092e013402192ef2e6a5b6ca3384b90df207bcb09817324de552454e87f70fe20d1423983850e560974832977d059e1112026c5e922b61be476d92ef020203fc0ae80090086013403c8101016203fc0ae81e3018e531c2c385050f460a54010814d0889031ea4f86f91db6203c4048585052a0084a5d814d070611bcb1c884a80f3519c16f961b007e48c4318404d8df6031c2fc802b008619ec7d740438bd2010c02e8691008b01e401540438d2200ac37186f90972074434e92ef009a19dc06381ef00120dec07f8101106e053ca4486dd21aa49a416f90a70086586c0b580450b2e48c416284cb0f021e442fd82d11c36192c67486cb22a1053e0638009092e03ac37d837b0d3a17e4977804d097207bc93496f108e60ce480040c7818e49a40c186f9097236ec0f7814f02961814445952c829f031c93486db09721be40f781cb029e5a14b4686c52746181430692d72a5a200ca3b414f866a031e37c84b902be053c06392ee82bf5224387968c829f17a40a74153955649ba0a7d2690012125c0a7815302be12e40f7818b030605cc977415f89721be493795490fee1f6c3f5818f24d1054e0a78009092e12e437c867725de074438397352db626a4919895102be1b6c25c81ef24de552454e87f70fbe1fac3f88345119e285c9088473070216b453090450549053e004849709721be40a7837b09ca054c96a80ff020205740ad875d103e119c918978923ba586c305812b0302545491981e3080a48d41d4414f801200ac371867725de03fc080837b02ba1c1c0a7899c831f1b6c0f7818b0312060c0a58a17239e24fa0c0d47722e1057e0af926882e75b54bb88e2682bf12e40f796f12d0d056e36d862f0c62181c28484f482a707bc0c581892de2586c239923105ce05742d38294829f261c93488370db605ac0c582950c96586c28485fb246218ca0a5c6db0d8a164c46440c7818e1a4430186f7031a19b436d874b00e2041c27e85f32ce9031e34886030dee063433684b523921d2c03880ff018d01e6365807882571a742b940c782ba5a0a05fc58d05a501e63718a7e80b352d4682402d9ca61eca013c21b034a06ca00ac9d93011002602c8079070e002402e802d0d960054013980d133e26a446f895103d600ccacc8bf680f30e1c004805d005a1b2c00a86e3004e19ecc06899f13ca01e441480bf18e612740d840bf805a0e1c004805d002a6034013899d126200340af848b087a41ec1e08c7106d620fc53b814318b501664f8800c80675a5c006402d870e1b2c0048015005a18dc5f1402d870e0024bd18026801302fc0068033001210fc01680590056031c1bc814f164255b48508bf923860d742898f6c818f04ac063805900561b8c016800d001210fc05f815f006619ec1ae814b22c21b2c33d84790dc61c0c4cf89e5096e1f8c77c903110fd052e5fa86cb0936) (q (ReplayFast.packedGroup 6 0x1b2cc0689a912a2015cadf8003133e27943e787b516d620a44d188bd0dc619ec31b8019019200bc37c81af00ba1f8cae082f3001612e45d48b9b0bd21b6ca5b835d293209c487287a116ee03fc1a5824b0442094cbac40198006002c0d7802f00ba1f8c37c8edb09721bec1708359226e58e493483f71332465409f40038d96002c02b81af005e017400c8003179600acad986e3175206c44d5849516ed002e02b81af005e01743f1800b156a0b841ac962d13561b2c9f3846308ea01643e6800b164e0174365980d133e27940228b6a80b3002c59386e300ba0d0cc0689a912a260cc02c8d59036230c202cc00b164e60344d489510dc601741a197272b7e334c0d88c0480af06bc019802f00ba1be402b8bc70d121b2c00c86e50e062684293899f13ca3b6c02f802b164e236c4228841249a016439c822b10da30ccae08829064a180c5d08c4080bf00cc0d7802f00ba1be402b8bc70d121b2c00c86e50e06267c4f28edb106e1f8c31b805f249a01644378c330f6a056cae08405079610b41798ccf0f420d74138881521ca0a1202fc033035e01745e380190fc61be476d84b90df60d644fb9137186649a486c83f7133220a409f4057835e00cc017805d0d961f8c0058343164e2ad417083592c5a26ac61986e30cf64f9c23181b10bd23584c0e87cd008b20a4123402f835e011401780570bd2097202bc967005f00bc02281af006632345e386cb020a358c46d8e4b1aa900be0d780330036067c017924d033a28f2017c1af0036067c24e8045164e1b8c02f86cb005e2cd44ff8056808b06bc0058b270dc6099425b87e305c20d64b1693e701de01140a386cb039e2fcc23e81b1301a32444cf89a90db654144a88ef92ef64644c198a2d0c52322a0a3c04504ca002c59386e3092a09347c487b50d9619ec38181dd133d0116132800b06b21f8cb1680ef05c24f9c59386e3156a06bc01986cb191a051c33d980d0c5253ac4cf844f13ca21bc43687b5105201e41398c330362541489680451ac20c547a74273892a269c88e405f835e017a132c1af0036002c593819f093a1b8c132802f158e2fca132c1af0036002c593819f00bf42e424e802f00be32420cfc1af00661b2c5a48c8c80c31244219819f00c20de497d87830f6d097626e8b8a84a7030406c85a10235000e0018ab5001509462f48b5682b71b8c34480190dbe07b40d586fb133a26844c3852711422e844318829060e1b142fd86070c9605ac0ad84f50d4217cc79c424d85c212dc3f18316848f03fca5d815d01aa0384274424382a62aca120c0ef09e104be36d8e5081730b841ab839c80674efc05c848f1116506412080b9111600cc1d28109035e006c1218019025e465ca2487d30d962d246378c8b0d1213aa097c5e901f23c1c2f9812e848725b45c5412f8df61a843008f08817300cc44580b9293e06bc02e40b98172222c1af8f7c817304bc00d888b02124efc76980f5017104be445810904823b4c9df889101ee54f4417812f17dd09069df800a847f0b64af24209a48e4e241044239b00a1ea2034c1ef092a36ec0aa806914d1087e856859e8343019c0d041ff886e4e920fdc359226d07e623b841b097907cea9a8ca083d7102449b41e3a48e4e2410141e186da0b6411a84091185077e81f89e7200907764f287ce839f1b2c33d949a80af015c02e8b8a839711dca0240c7818e23220b9c23502e501862198060838f1ba446941c18dda4d4a0a7c1fb28a90536250824082431f2427340db86be0a3a056c731043d01de00d8d3480af0e1c03b404381b60aa200cc1ab00ad004e24a82728017002c00980432afe00640568121029e1b9c0a681b18bda52c415b414f801231bc5f7814f07f5048600580132afe0064056800906023422056c6cd0d92307200cc121005602b400c814d0d9a002c74d8af714563442090c0ad0dce053436686db024206c20a5c69d09fa602c2cf81310182052caef8763030106c600c800b00120702090ca3b09fa1a742ef8705133e237c4f281ca815b00640a68043001631d42f98a3a8033053436686db0086002c056802b0c061a4400c86e7024102b60a680ad133e279446f899d218a19e436680130086002c00481cf2b4e1224ac183d510de21b406081310f6a20a42e58507111644ec00481b1038e340a0ecc6af112d073e2928c6e83831494683414d8016004cabf8009035e3052005c00b029a1b9c2f494b282971a74aef96830c0a20d2005c14d0dce004cabf86cb001617a4572814a8017121c36581c10d3a004cabf812b0be6197c3e487c313da25fc445800b17d1072e1848996838352d40e041c7ab82293a0e0c0132afe00240e081af18690706365814d0dce004cabf8009038e11040e0899d133e43144f285ef114e44ec00d89d704e20f8461841c78d96053437381c1133e279489d86cb029a0024009957f0dce07044cf89e50bde229c243886f134622f4602801b11161f8ca52835f16fe2a4a0e0c5ef0e0905360a6882f025d0536009957f008605320d9c69103c506c6bd1801a8327108cbd6418f8dbe4f2a0abc35f14cd053600480b9831e2fca022c6e7053e1c0a009c0430012004c02280b91a3631cc68286c90dce17b457240b9829a055c37380450026002405c8d6082af0114009804302ad06162118235284d05362f485948097) (ReplayFast.packedGroup 6 0x7a21cfc003073d0ede00195d68767000caca43b180065c0a1d4c0032bfd0e9e0018568874b000cb1943a380062e5a1d0c00315cd0e760018bb48733000c6804395800632221c4c00317850e160018afe8707000c5b1437f800634fa1bec00318890dd60018d5c86e7000c6c1436b800635fa1adc0031af10d5e0018d9686a7000c62c4345800632b21a1c00317fd0cfe0018cb0867b000c64a43398006329a19bc00317bd0c8e0018d8e863b000c6c543178006343218ac0031add0c260018bce8603000c6b842ff80063592179c003145d0bb60018bea85d3000c5eb42e780062e0a169c00317c90ac60018d168553000c63d42a58006349a151c0031a3d0a860018ba4853f000c67942958006335a148c00319990a3e0018cc2850b000c635427d8006337a13dc00319cd09e60018c2084e7000c62642658006314a12fc00318ad09760018c3a84a7000c6084251800633c2126c00319d909260018d50848f000c61742438006354a11bc0031a8d08a60018d94844f000c6b542218006353210ac0031a45081624289a483e710440b7849f01ea08a20eec0ff0531076e2f185e7189d073e3e5973a83671bc436a871e836320cc1bc8431049214441e18475154d06be42287e683531a4c377857a833f1bcc88d94d906450676bc782b68327064c60080d11819064e06680cf197d06460019505187505e6a4f96da82bf1b64ac540018c762c6400041598c86190431c89d480af021401594c100ae52f205bc0850056057c05b8159039a075c0e986dd1bc2180c1029489292e21f4231876908ce143ca2d85c90ce1056605b8085005605646f094890d22525c0bc96ff03b64b6c06c8a70816f45e4042802b03da1bd46f09489292e0f942828613016e03a20c1c0032cb6347a0bec0031a3e363ca2e8d4682bf021401586f502fa060c36e86030d22057a0c1c085005607b434b809914d629946f09489292e02dc309417d810a00ac0ac81b282ef3dcc429800082bf21f40c88aa082b7000c68f975b1ac9055e0018ae282ab000cbab41478006249c6b2842319cd04fe0019689192a1d946584137800601dc6a88d3f0d9e1c62091c47702ed0216001800b28ea021200fc69f003d002e00a8a5f001503ce24d813680bf1b3c70a400b80be002c00a80f312c6000c6ae8c9502fa1bac41f8d652bfe2502005c00300be00540ab8d650006017c00a80f3192a002c2d48d0c81e7000c1a1870f1a1a209c6b7405f802a258c02f40afabb225ac17d408f800631ec4138cb080bf000c02f8483002a023caff80af0e1e27dc2b48123097e251c86280f3105e04de24184bf026e41fa079c0032c32327a057c82f0006017c04795ff002a02bc079800324d20dec0b58837027e03241fa8d82827f000c2418d171a4e261436793df126503ce00184830ad203cc064907f097e360c09bc6a910d503ce0018d1718f620fcbb540af8006023caff805f002a0d0c24a848301e60dac1268a631f1208cc3da83992272477a047c82f002a023c02f8061083e1c3c4fb8123000602bc635807f07ca32b2091c00318f6041620f810382325f72047c82f00be002c047841f0192000c02f9467196202be37580ae81931efc06883cf2829023e00184831a4e107c367864910d9017e0018015011e57fc6bc836d22f2347c44c8d8f0e1e017a047c003105e00540058d1f00c2339c211823500d2363c00183e51b16144c33f879702e6022c2f38557128a243203fc67f02e6064c48789dc80d3120c36787bf247a11740f840618fc612dc1ae827108720f9cb95834b108e0b9c3058e52801700543f1849505c20d0c079862906b2002c126837f27ce09cc00393db14c5017e0018d7928e2329a022c0031af2426c6534015836e0054022805d80b201da022c05d25de49a40229313288623cc5ee40458006017425c86f9002a519c0228d0d28ba057c6b7405d802a55fc001808500063594001847d13ea325202cc0030109015e2309604808b49a40c1818909721be424a815500d229ec4d38242802b28d400a40338a52023a00dc1e709060db44789620802b06dc001801509065a2400d8c89083e00748f286a70d9e251c658915d07ca32b407c8ade8037000c00a968915e900560db957f00290066001801a802b000c4178d47194e129407a81e722f2347c16c923d1b1e05641f28d8b040a522423080c10212005448a892b2ea20064019818506da3acc67384391af10056001867f1a8e347c16c923d1b1e129407a86eb11d6247c4bc9621042a0cb456f8d7902d6097c353801480670b64241891513f9005636f84c708c62d441fc8837080a0052017c49d2a0e4fba00dca0d1a2d006648a8236801b021c70e400b86b212bc13d81fa8013237c240980b044e04da001c1af000600242488ab5001626ac02e400b800600240068b27156a124400584b70fc60dd430c957d05c20d640fd80610f8a4f9c6df9169074606a432b8791100600042f4807e801706bc00d895d0006002c0198009001a42e436587cd0b3206bc00d8b2705de60344ce899f218a45744f28623151a2fdc08190d92a1621d41d381f280171b2c0d7801b000600240198b270dc619ecbd18ca30362048a001c00b035e00bc02e80030056236c02b86e508fa1b2c06482511789000e02b86cb001600ccc0689a912a2000c39c84c48007))) (q (ReplayFast.packedGroup 6 0x222c27180f704861bb42888389277e07fc21b89050732091c23180cd2b32404c46e87b50f7e43148ae89870492083c095816b04420ff433f851303b22b7a288c4e30486222c02e839500965c4c0b8868311d623b446f85271406166c1238ac3052101764639467048e01741c44475867a11d41a1450d80b2011c18b976f0561142e12e837d21360d0a284c02325dd141625c86f90fc6547a278c04b015113be07b8156803f223c00f44eb86fa098412344e9a4d201b4977448189020bfc23d825c890311dc240827289cf0c5417d831689c300641ba42f785ee4e7448944df8212134475f44ddac320a12268c0f701f20e52267c37f081a01da24bc0eb05f239fa1fbc5f3013a5c3a026c4b905c20dec3f1804c869720dc1bd404d809a0d2a1f4c0f9046d0f060758e7d05f310fc23882a4851304c4183426fa28215820eec2a9118e011a0aec33d118e09720acc47101a2231c19f40e7835607d409d88a48133026416f40c98f7a0be203fd0c5128e2aea03cce0307823c32031c13b019a3c349618e7c80470cd408094c9016201e493481dd004606ac9348059299200ac1e484b5064e07bc010837b0fc65dcc1fb8f8b1eae3e040fd877b00c6125c13780e712061d1428691571efe144c955407980b25324015810101fe00841bd8837108e210c03f827305fe0cdc0ac807902ba20bc11580d52bd650f428482a30cee03840c0407f86f60164a64802b00fe519c184407f9086211c3f180210df2040425a807f0c5207ec1f4828880ff133c06484c51292237cacc825f05ce08ac030882f0256094c03f8264899f5cfc02343fb80b20fec17f44cb86b245ca0acc3230bc6163437486d303ca12d4010910f0306278c1ac82e122ba24f40ac85d52316175a1e9c6dd04e61b6c191838d89120164aa396f705fd0bf602c80b684030bf41c6820107a6396a261c775069512fe18b94150629126624c842508460a8224cc295085a0c22248c1d524b111d6a9e83a285f7008405b82fb05fe11d412e42fb905e02dc01082fb08ea094c11a806888eb1b4498e42fb816e09cc36882fb08ea246a17dc2ef02b60bea23ad0b1292911c606880cd04bd11be177843f019a313a236c3632471012602488ac88bf1dec956404996c20124866445b8f3a273a208c411083a0dd2204c40906291146045845088b30b4c113841d0639115e417822688a30224150443f819e0344023443b88f641f451e440f84a6033c1284409893a0b645a98af087f310c457043f5adde0c221f4d181215e221a1e2c4912aa24fc441483c487a70e3429a8e64871b0bf4100854b0a663972100c54f0a9a080217ecb3b2f86154429d9086853710ac55142798a6e501a127c24f0e7638dc526424f8e76093c2a1852b1cb9093e72a853720ed07de1d38237094a0ce20e3c345063a020411040ab8c061bbc25c83d3223636eca6c81068107020c35180aa8323093c803829a82bf11f4bee8b1d03222522082c49326fe057c977838d24d1015622e84510d860cca023c279008e2fbc3798105111a015413c810527ea011c5f79831183656040778837235e1f4c0b5888d038e0fa2082cc1904f2297c609804717de22240828b730de603e421584c5129a22f41828055183504160238bef1d0209e2023c047111209e2023c047182a0bf40828c18808f0bf460c849f03ee2dcc13c80470dde1a54ab48c1d2b2e20a4367955087e314dc2a1906324f6416a023cc1f0dd60bf460c827914be011c60941f784f222240d5827916e607dc1f4d399183d07de105863703ed0bf610582fd07d207dc5b943e984f20f9e36a873c85fb1e4c13c41f7983e2fbc13c81f7183210ac52f8c1308fa00ba0fbcbef183e5c4c47788a301ee09e444786f1235e01543e98c0e80970d7c02541f184a6231c1424091890a507c17e404b809655fc02588c7072a0d941cc848f06ce0a441c4808700b201dcb8882351bfe00ecb5680f71d71012e1b2839906ce0a441238485019a012c1c4805900ee04ec0fb88e1125a0242025c05906ca0e6412380cd06ce0a4403b823508465d7c21b804b06fd05ce9bd843708c62822025c36d08460e6411a8247090a1b4c417804b03e201a449787b50492242c095817304410f8678a8de924910f6e12382910712021c02c8077027610847878e05078354c4b70405daa7a0172122caa9019a30aa0d6cdb51b3606b46db41918d464f7a0a3d47d157d00ee01d80393071025e07c8290812320bc04f402187b600841f48336804301641f58021078202dc03083e107ce11ec24e83d1012e28f44a4967701220a0c20f83c106c60f840c886d32aa20914414885110b609fc97c90570f3a06ea04bc41f0629024620f831680430faca33802080875b5c151402187d63a6c1f58059016e0ce41398147050e1bac0108061046e46f447588df2b32560c15180c102122a92010c3eb00b202dc139807906721bac0a38091012e008419c805905fe12040308237237a1b4c47588df2a8e525419182a30212010a1f5c05907510fa620f805906110f9e20f807687c3107c12e43db8856109402c82fe87af08dc130835a879f118c1f442938a3e279c14943cba53a08da1e3c28b05de0e1c11a844d28d9071e0e394bf2a690f0e07a84a5292a1eb491d400380065a221e0c003124d0efe0018ac08773000c52841e98006) (q (ReplayFast.packedGroup 6 0x51c46383450322088407a84a5010106460a388c7073e0d140c881d92136176c1ab4191828e135407dc1472afe03ec12682d3010e029c02c839f0dbe42e40f18dff046a08520afd42b0639051e00b831d285603ee07d8017028e361c0af8d410bc6163437895451112184444283311941057e52f80fa828f50ec07dc017063a08a407d80fda77e085207dc0590f7e034436784570abe505a040c39f002e0c740b7909b041a0d5c47686f52a8a222c49a814680bf5dcc7b44017802e50ac00b8081006a06dc0f4805f038e18446418ca9093a1b3caae801d129a323c8b088bd01824ad202fc017010200d40db81e900be4d9c015405f83d2017c21580171112465c0ec816f01f6057a02fc1e9038e005c44482431a92017c697408181fa07640e38081138a238c46f88e712e225244f783d1221e56fc6978cc90336576467d408181fa076400b86f10966222444287d3038e352407c849d2e7e1b4c43d9551087602046b38d21105204c40c88ca881fb11ec24d841303be03f425e894911be2714b9f86d31486560c1ea89bf1ace34840608131105253cc1e241df8826126c0e3958d1a9103f600b80fd0d3607a207ec47b0936104c25e894911be271400b8889128e24c448e81f319521a34076802b0fa603f457d41c794be005a0cdc4310e4503764a381f8802f083c1cf81c703b2126c25d8059016e116416984772d32251c4a589311142077c00b834b06da2bec1ab86f5035e58ec0b592d524aa150433b845710c5005e1cf81c703b20db424d84bb00b2083c05b82d308ee5a644a3893115f60d5c0ef84b90dba07b437a86030d8a252c293891d08b2088400b80f901ba20dcb1d816b25aa5b6c358867708ae255a06ec6dd0c061bd4aa482110fa605ac0cd923b25820854335849501ba19dc58641dfa18a58641a241c78976077c46d94c9038d077e10784bb00b202dc0ef845905a61a84a998f84841f083c24d849d093e076411085090689083e01a96ef073d077e02c840503be0d14b7a822683bf12ec02c80b705a6111ca6492690d4254ccbb98a9d1ee106766c3819d1941076e35e871c83830704213842105fd070613d841d052905ee23794f081fb1174ad4406d81d611bc749403582f600d4623826501fa2fe4c18958100da070461a848b03b606ac44691af2752059cafa930c83b700d4623820f04c9070601a8c4704ca03f45fc983102d61bcc0bd8c51111a4fd441b81df16fa1b5438e8677084a1ba44ea40fd84ca03f401a8c4704ca082c0bd8c51038207644468144838305ec6288035188e09949fa8837038230d40ed820f87ce2df20edc6eb02e21a0c21289d4838300d46238265111a059a0bdc2650d1a05ec01a8c4704ca46bc3e98bf904ca297c4fd8c29189e076c0e0417b84ca1bbc01a8c4730624fd43308e2b189e4efc21f88a8806b083c132817b18521a3401a4243a32e07cc0ec417b94be099201ac20f08fa099424e906b128e252486289e504862fe4ab280f50d460834afe8e1502d620a461a80352b2e20dc4248b7d02f60762121c20f0c06099436a86ef03de12e436280f9111227ec4f08a5b0a062bac779420f98a2083c023826514be30a424e888903be2df49b3906b17f2251c076891d0fa626c2107c26514be30a424e888918a2077c5be868308564d9c8358bf9128e252c0f784b90c4e03b448e88a1106e1f4c3ef886301f20ccc41782d7144230d20efc26501fb222407e957917f103f60ef81d914be03f461441df94be30a444486f1232e2b2c62887d30dd64a7447788a30d36297c61489fb272a313a07ec4a50dda03f410990c5128e23bc45188bd11d625bc44486f10d3627ec62797192bb21f4c60d91af110a311c235847d0556302c95a890906c603048828c3483b307646b9836b03be50ec61f41c18b1a07020efc48903b235cc1b581df1af6551c46e88e311ce431448c89ef111e083c69c84a906be36fc8879415139a355c68887b505c223fa107c1d91ae60dac5058d11079a4a7464c41df83be07646b9836b111a083c69c83d91931077e0ec8d73041e32641b591af0fa6077c51c8d1083bf1b4c1b583c303bd083e0ec8d730e360daa0ecc1d928560daa0eccd7b0d9e11f41b58a5f1a72437c1e88a3d2aa230fc00e8947105207646ab90c517a618442f88cab193256946be41df94be34e20ecc1b706d506f6c1d850e82db1da40de86130b22143a09ac7d1102504960b6836f026a17fc092413780ba08dc09b839500062bd209bc1df00ba08dc1d2837f03b20e24a9e8247083e20bc24183872d3223e409b89490d5224ac4358a1117620e620efd4c900ba08dc0ec83892a7a091c20f882f04861a0c107826f13de2774afe91df10c6219c36787b5106e20ec41c824924de552454e87f70fbe077c24a80e329464be446741df8e8e0174417823703b20e24121820f07921a0c20f838507320f1c3dc8893135a26dc3cc85290a261a840ef426f80ba259411b420f86fe0e941b68b1712722bea0ecc05d046e0e1c05b973f048d01764178387009612b402e837f03b20e249df83991116459412386d3041e1be4b09926f2a5a13c4ba481d12efa207c148856d0ab9083e123839521ee52520ecc38700ba133c1bf84ad105e222c0ec88c7072a134437694690f1a0d4412141d9848e1b4c137405d80ba0e54256804b105e) (ReplayFast.packedGroup 6 0x1640fa848105fe023419e80212e85023602c82ff011a005c02c86d32aba252446f89e5138a560cbaa96fb06290236934816b25de03bc01080890d16070c46c88bd060901ce00b808905de01640fa81ab027601cc6fd92c31bd901ce11c8e732d1e4a42036c02700da005c0398335004201642238f6914da5a92039c06d002e1be407080990d3a17cc27e94c6804f1be403980270b7616c42de87c90f8601b400b85f303de02341628eda811b1e6c3f081ef293e201476d808d0d8a1e440a2834d0072181c06a4073804e16c42de806d002e07bc37b80730f36146c0b340738c1208aa013c027011a009c093806d002e146c28e86f70be607bc76d95cd2b822104039866325e24a0c2dc8328824f373c046802681c30044002818909e9023637c84e51db5009e0b2808d004e038452f8059096a1be43f192ef1db6053c187926903f648ccb0d9231024e1b7c183812881c30b7c013c16500da005c2f984b5000a140406f803901c2531c013869d1eb1059603680170be612d437b816502ce065c10d85010b021984386416780da005c0b285f31516065a0b2c039032d023603680170be65732036ca5f02ce4bbc0808529096a1be419a8059088e074403681af031a46349e8406d8df212d40b3833500b2111cbbe870f088a3b6c3f1949f00da4bbc07f81010a5207bc8c7961b2daa48c40b28809056a116c0fd8823011a40020b2c4b503a25df40f78165051a16ac2d982c529d209d442b416782ce297c19a83ea82db42acb5a41679ed201b60b3852925de495403686f7035d059e1ae835f02ce112c0af8529014e05b42fa880f08a23932036c35d06be059c225815f0a52029c9778101231e2bac941806c82db01b44058e4d07e241b20b3ca5f02cd01b60368b3882cf1c3c977835d06be0d6408084b5297a0fac294918f0df229b4575928302ca01b459c90bb17c21d6a036c27900da41720b2d77d03a208020afc15f085a10a420b8bd082bf0a6c5ce4111822604446f8415985d2101c184414783d20c54341882f14320dea0a2c583049e005a097c4b101be0eaa07ec64f0d56193207dc2d9105e1a0c2bb886710c61dcc41b88390e4a552448387d3065e48ec02d826c813f145444a85dd0fae260a034c16509aa01a406d839480d30aa419e828502ae11fc253848f01f65acc48b892d111613649bd8405074620bc034809f031e0cfa07dc0c122960562040c0651d7d01b62a7853720bd00d63458017802e01b407d8d89063a00d46c3868d13f500d60368017063a297c6a080f9010226e401a40fb80da005c18e86f101fa22244c780fb010200d403680170912551c46e915d063a297cafd8d4081fb076407d8081006a01b400b8489063a03f4650954711ba45744448a5f01da35043748b0281fb005c0368081006a03ec2cc820b033903ee00b806d02be361a046d5172e6101b607d806d0e3603ec03680fd010200d4ac183cd02f501b60a380fd010200d450180fb111a051407d806d0cee1a346b48147011a05c43758145010200d407e9583019a341c24680fb01ee5c4c47788ed1146149c9fa84ad235e166c41b87d319a2449c1b086af09ae1764202966880db0514040803501fa0adc6b383d5026201b40a3808d01f603dc9fa81670c0604bc86641679ad205c43418f0905c63cea0a3c06d01f602340a28bc9010200d407e9583018256645d793f5111a01b40f48a5f0bea28dc4488a5b173e1014015946903b105160a28167111a03ea0a2c0fb111a0764046806d27320514015408d81f601b45c880fd010200d45018c8f07aa04c49fa91af0f1212b4245958301821224aa380cd195231d40468379085e0fe4421963f228e3194053842d010e367a046d3f5235e1e2444686f100da2e4436a808d1062210441181b3034618cc317943f014e06b47af408d80da1b5433987c7219a1a34046889f14ba06040b681091b4103f607d888d030a051c07d80fd191e46bc25686f10daa064438f414781f6297c0a388dd218a1bb48df81d9253a03f40b38d2e83231fec26d4185828e237407d983101021c6c0c283cd02f622a20c2d3f5106e46bc44681b32b02177c3e980ef306205ac01586832d35051e07d806d03d21c6c0368b9111ba431407d806d14be4a745de40fd91ce27bc040910f006903ee02c806d05a6020401a953d044d01b6036814701f6222c0408035146631d434d87210bbe17d407b8a231a4101b607e835f06ce03ec445806d030a55e40c84185810200d40668185084608d444580fb01fa01b41c3836705de0204baf843727ea50acb0d80eb04ae39e20c8c081006a33246328ceb019a129407a86eb144e177ca26418581fa0d7c1b380fb1116051c036818528d63342036c2ef01021bbc34a956900d9061607d946b010200d42428d2f191e35a406693ef094a0b6407a88eb11de245445e9378828f03ec445957881fb020401a848505de03ec88c8441086e10f40ec80fd19a2051c07d888b010200d437786952af655a46478d670946593207ec0fb223210dc21e844105de222c07e9399028f1bc49fa84ad14be5b14b0d92e32ee903f621b81d9088203ec44595792732319484d8cea81f7222c040803501fa01641cf80cd2b32238c4708919125a115c0c2941b049902060a3943b028e0204abf82d28103051c07d8367091e0204a0081d88103)))) (q (q (ReplayFast.packedGroup 6 0xd9c0d3972f1e8a076c6ff9531014e5b84b4889b50f15075e06681d683b704540ed825303ae0a3a0edc087073a0b9c0ebd6b32ca656620d3c141070e007c1b283670be6029c0c997651bfd0696129813b0541064e04580890541050602c81930096007c1b28367052a0c5c1848087028203d416c84ad111657e4376929d166622dc59288ef0fa6045c2ef8921018210040d28374832755fc025836500b2097418b959911ba431494e833d02e7007c575835f09565a1437c8a6d2d1a469a0aed0d5298605ccb4296db0d6648cc40796a6828302340ae401f8282007c1b2888b087e4d6a0a6c0d1051d0506a1d80590096123c463801f06ca0d7c1b397110bc603e40a08109094a1bb475c8ec5164a289c40680d11d920a74147414183ea51740ee401f86be0504463810903b603e400f81e906ca0d9c0c98087034e0a940a6833e834f069c9c0414d803e07a41b3836503b605044638193010e03e4376929d1666256c47788ed0fa6173445e8921229a045c0a680c127020dcc256888b09c62204015883702e21a0c07e4193997e08146334141803e07a40ed836506ce03ac0a08cbf032609441028c670de628740eb420584a250e4599414186ce0d940ed801f01f207a40438141111e08141af8109045200c4376895b0bbe08040f48df31b8654c401581a109ed08a6102835f02120d940758dd103b508161b3801f06be0d940ed81e9028256044da80870de608145758e0a840b28741004141854a0be412f8485011a04ec11a823f0409007e1b2801f054a016418a836704a208d40ed835f01f20504463848f2e22042475c414183b603e41b2801f054a016418a847f06ce094411a82d905f25acc48990c5123a10041b9946709c6230419f401f82820d940ed888f045203ac00f835f021208e401880f90402090c7374239911e007c11c86950e42090e3fd91ae8473076c01580f5040203848d787dd0ff63bfa114c6d9002a08a20edc35f0096076ca1d8c2a84534f2401541a7834e37ca0edc1f506ca0d7c0bd80eb0cde012a0ebc1ab014e02246f641d38912121c02341cd853e283c14241a5815a2b2c8d693b3108608aa078cf15272e4922049c0931f4a3ef40ce8f9881bb00040eb88aa8127024c0e1820f1f25024e7d1819f1f2d01fe378947e80770384761400b8d6e076a000c1cd24d210140058433086e02dc240800105fe5d0c19e4001801610cc21b803b016e075c0e6809303a601fc13983391d3600ac37580f700f6000442180dd0aea570c31840dd8da6576c151826701e20c8c0678a4b03210006000928f22da075430d407f801610cc21b80b7039a01fcb9f80b5868603a424f90c501b901fe14a827b24d20a1403f84dc8077002c74d800b086e00ac21980b7039a075c0e9803b04f6065c17f81d91e263ef43b08f47072e12447e1403b83b249a401d829504a60694142403b8966065c7de8f7109221fd440586310efa2202005c03b087a4efc99082291e7e10f49df9321045202d4005835f009657b44664229aafe10f49df800b00f608e411a825d045213bcaed4239887a4efc0e692690a1a055a05ac0b506b64efc21e84e126424bd479f4229839a49a2074d619068502d625d803a8017002c01dc0590889002e21e82950016094c9df96d7051d002e21e8295277e07340eb81d303da123cc1c803b00164b8401586df0d6a5fd40749771016a2d3a113c5290f31088629492aa842b14a428c40178a8e005a108c549002d083e2a280168117022c00b420d8bd6005a100c5e7002d07e62a1801683e7153400b41df8d02005a0ecc67f002d073e29e8016838f14ec00b41c38a72005a0d7c533002d06b62988016833f14bc00b419d8a5a005a0cdc551002d065e3cb8016818f1a440634127a306049a0c8c9c507f5006e251801a831f058c0cf405b80b6117a005c387001500561938014831b0d8c0e7414b870e052a05ec5f3017904ae1f2812a82d3222456b4011802205a20c4c53f002d061e19e83a3275e0d0a069c33905fe0d6c19b82730dda034a0acc41102b104de09b8076830b383c7d881131d91031e301855b24c2061c063400180023692044c089002d0606a9a801682f7091421f8cfc82db0ce4ac18167a3ea0f2a0b2c1e9243a45e490241119dee0444a398e6c829f1a0c21581c282534af41494127a2d24a841a440e18a26005a04cc6831659023602c808d01c21234093809916d201da04cc059011a049c0708365091a026422781ab064e129419e86f909c6222cab08a3706025d1c93787d30fb61ba434180f9052a0fbc796808725aa0c544da81291021049e046809900b2049a070c099011a0164070812786ea128c250833d066a01da070c059062e03340468127052a021cb2b80f900960382093c1272e120232093c88b0119026602c812700ee026419e808d0df2053c0b283172ac21f4c4e1416586ca02320a7c059024e01dc07c814f13720c520a7c08d00b2026419e812700ee1be4ab087d301f221ec18b8059024e01dc0468099067a03e437c95610fb61f4c44581ab091a28dc3e68129002e053c060832105ae059445b830482cb03e4a0e414f82da560a094c7cd0be649bc40d87a30f3e09fc224412780b2026419e83350119038602c8317019a07d40d58295010e59ec73e4099811a578c47588df00b24efcacc8316811b) (q (ReplayFast.packedGroup 6 0x53cb6d961302ca1e8c1458f7d1ee6380c7aa8e7d1006009402887771eea00cc3a3951c829f0d8c3d1828b064e527c3f188031ee63ddc0878f748147027403d84390316028a0a4c4b509950506977807b86c617dc08882e106ee17dc02c8363022217cc03d81411efa1fdcb93407baef60d8c3d1828b0be606ac04e81651c0639f47be8f73004a01443fb880300663ddc7ba88af0ee21d1c03d414183d2441c09cc15906b6102c17f41338fb60582088c1090173134475e4013918e12a405c848f118e12a455c82e11df2004c52e880314a5043e3b887472a72466411341038112386207ec0e11cb502ae02c850b0bb60d4a042c085005500a601480aa808b011417f40f183aa147a05ec7e3021102ae7038e0f033e382201ec039007a0f3a02ec05d00ed010e021827280b70b8427680232d6100a60148f99035a3e92014c1cf04223e4a00bc01700b60b24014405b805203740534029805207cc0e3903d10124102014ce33035e016a00bc785005249ec29180ab03e6005c81b8809207502ae718818900b702ac71a40299e7e0a2c16482b50052389402d8e31031238d416480ab9012390202dc05b1c6a4d2c6fa85d11c7a1fc4720405b8ae215943f987ff1bde37d471e8e3b0476434c02d4029856a07cc05580291012400a014c28b0156005c0f98029101240da014cf3f0052088c3af87f110121ff482490470ef61e9c3a9934b1dd6016c48188f7128608f440e882b070e20d482540ab802e07cc81d904f0ae21594b3f4081920226dc113407b937a089a039c03700e60dcc02c8413093611f418a882f09825bbc47c894904be1b1c495849527962842039c037009e125425d802102060cfc2598b6c80d3040c19f404f84be5cfc02c8314806f013c1528037129201a463b80731a260204015883f0d0601ea040c0ab076a011a03dc0731a26126c152803712922794027842b1296228429388df128e261c498891d10c620b4415882f1a124e9c02383d52b06542c1da81390266030c0158afb02ea105422e814f0e9203f4087925f06661e9c1314073854a00dc4a4806918ee013c215894b1142237ca64802b0d06222415280ed24de20dc4318865105e34249d380470da63f1c34c8197197e1f6c0d8885480d3013c2158102809f07a4152804b8daa1a6c03f4037854a1314215841303d2344c0db93b916aa5f3463b401b9c0a3e140da8f24803337fc0898eb8802b007ca15800d86ce0d7c1b2801f02820e1c00c800d003601a401b8437002a04242688b5e803700640068141070e007c1b2835f06ce05ccabf801b006f5cbc9908255101e17ccb6d808b09a237e200dc36706ca007c0258141001a005400d801906be0e1c01b95ed050201bcc02923f16ba203c2f9808b1c4500de027882f006d013e46682b0806f120c01b81d706f900de25081e0803755fc1d84019802a00340a084830096007c1b28367051e0b6400c820b00d207c413e81e5019a0bda00cc367001a0d941478285009603d425281e705b200540a0848306be20bc00c8437009d00661c3827d077e10344614015801a0504241838700960d941b38015051e0b6401b83b903ce129407a807309a610dc00c83bf003622d48c9829e80e70d9c006801506ca0a3c0a080370772012c07a84a505b20d7c027d57f051e094c36980cd0716487a01bc04b06ce0d9400a828f05b200340a08483003e082c03481f10032079436980cd273a23744f181fd072e602200ac00d0282012c00f836506be0d9c00a957b005600dc034882f009d01a625588c706ca0d7c1b3815c809f0e1c21189590032098441f90172f0e406201bc38709990056119814100960d941af8367002a129c264801901e257b4806401586ce0d940a083b9046a00340a0804b003e0d941af83671116042437691bd11d6237c4f28011006e04c41ea8047002a4e940ff81490b6a00ac06e81c92d7e0a5a01bc0370182560c7ff8046806f120cc1c80470da602f2008c08b04022c92006c01f00221b7c97083650022050400f836702620034150839d046a012c241914b01825acc48b882f288d003609883650022123c0a08387003e1b7c1b38209118e012c1af816302a201cc2f98499006e013c00684a500d25b0c015406989fa1a3c2c081090a3a23d4088400d850a055c006404f826200440b1815100e600dc1b38141070e007c24c8365091e1b7c10488c706be5a04027815709a23b62027c367002218d4098816302a201cc01b8141070e126402580f5010100de1b38141070e004400f849909fa0d9424786df0412231c0258449304a16d4034804f094a03d40d2807b16464c6403581bf1d823ae475d8ec302e21d6401b82210efe25544b08214834b13f42f996c300561a3c537407386ce064c05383650022123c0a08387003e1b7c10488c700960d7c24c8073089201a407a8091821237ca039ce1d077203d40848df68023222c0a083870096007c1b283670022094c14782a1034a1b4c16c80cd01221ed403981a706ce094c1b2828f019a0504acc807311ce27bc3698483003e0d7c05e98052442025c75841a7a5865a92008c1a702820e1c1b28367046a0e7404381db002218d470c41db86ca011c0a0839d010e04ec6fd814106ca011c1ce8a0311ce27bc00f86d306ce120cb6680bd014d069e0a08483070e012c00f836506be) (ReplayFast.packedGroup 6 0xba424382ed03d20e1c1b6882f081a50dc1d181ef118e1be493780ed05ce586c91887df03ca212c9ce882312521b6c3628289073502d684d8308815f4efc06d8389073a005407c888b1de604240bc88c7246640a4173405d88c24a2202dc0130bf1007e00f83c0809f004c019804f019e178c7b78e8506c603aa019c03300ba004c02c80af009e016c13d82730282033c09a813e80b70164019805d015e013c17d80210026025c129825d008e016c05a413586b23dba02dc25d00b60456123849d021d025e0a480cf204e3aa404b80eb2b920c44189830d06b2484c97740af8bc6013e0278322812f125c02fcf6906b2137a02ec033002607a402c81c100ba11347c1849706b2137c0f480590382113425c86f925de5a344da8e7f022a381202ec03303d2016401ec1c1263500ce00a8032802717dc2f9803d002a004c019d3bf0781004e2fb8059007a0054019805d00be004a02ec03d118e17dc00a8110806700f446385f700b200cc04b85f303d2177c09a84d100ba02bc25286ed12b6289c0a68250826b258c01e40af85520cfc0ab80ae81af4c847204097807a17dc9df80150be655fc1e0405f8fee615201ec0330bee01642f98073016e07a40e0931b00be00cc2fb80590be601cc05b81e9038200f41ac880f100e0554310949f290200ac3598a0f03c60cfc15481570f7e3d2a02fc0330bee01642f98073016e07a40e0805f09a204242268ebe80bf2bac02f408188fa12f202fc5f300e617dc02c80b703d200cc01e85df00be09441248135010e03e477a405f806617dc02c85f300e602dc0f4803d00be021c14a87870521017e01985f700b217cc03980b703d2070402f844d1c5d017e01985f700b217cc03980b703d207042b389b500be020481285d3205e1fdc81a405f80b207042268ee4807b177c13d832300b202dc17f81e90842021c01e83e9046e047445b90c512620f2c19c809d15d620dc0f5835b1086211c226805f09f226d4717403d84f6021c02c80b7012e00f419c80f71c065b3c75e403d828e00f204bc359012d00f625a827b010e0bfc21080b703da38bc0a7849501ae0b84b5c8473007a5ab20a7c2ff04f60a8c9908fea828f02dc22640978546056c057408f80b6011a039c0330be617dc0478097080a051c26285f70be600cc0478097029e01cc12f8147128e252486288df2c320cfcac182f900b70d6402d407384be09440a385df027e11c4039414f8bee00cc02c85f3011e025c0a3814904ba1954a0889f28293016420284812b95051e02c85df04f60c8c17f827302821b44067813f043e0b841ac80ef01ee0ce425a814906921f849b08216812f17dc2f98097028e0c8c0678272828f17dc2f9809708e201cc2fb85f30066025c20780590902033c12e841b028e0d0c50280e8828f17dc2f98033012e0164067825d028e0df432a849b0039051e20780cf04ba106c17c80c115d60274133902d063e168cb519022821f195400e4097811e17dc02c80330be6025c0a0810f04a20bec147414185460bec191410f8bee01642f98033011e025c273841b092d025e2fb8059006617cc2ef8097021e04fc139825f04ba091c95a93b1039504fe02c813f06460bfc1f486d1043d04fe02c813f117a046c07792ef09a104fe471894d032204d618a81cb0491043e2fb80330bbe090408d88b7218a21841ac827300b603a2051c0730645025e02c84810bbe094414a827b04a6551c36888dd043e431407792ef09b9023e2fb8059006617cc0f481c1011e125c7b48359014639fc80a95c9061a48841f080971d7d028e1ed81e9081e021c70289b501f23afa047c0330bee020602c844c806717dc02c803280f702041364033806617dc2f9807b014605f401085df011e203c09a408f806617dc2f9807b014605f4010808f0ede0be407587a30516177c74f8ea70fee200c7518ea1021e47944a688bd23ed028e01985f30bee023c17c80eb0f460a2c193835d1d3e3a9c3fb88031d46043c750408f80f600cc2fb85f30bbe023c17e802100b2028c09a835d075e177c2fb85f3006601ec047802100b21e8c051813506ba0c9c14583c904e2131409f8949054a213c18b413f898a416480595b312921ddc134831513ca24048ea89b70f7a089a09ac0bf026a56cc124413595e225244f28155097e20bc578894913ca0b6424e95b310da1a9c351899501f22494adc833e817f0a9418b87870731028e2ef82a306460bfc06880be811f203c03d85f70042023c02c80b7220d023e407807b00661e8c2f985f7014623ec02c81e90042060c46d847d098a00ac4a48a0f13ca023c25f974f028d028e2fb807b006617cc0518431087207a401087f7051623540c1802b08fa283c262813f128e25244a5891d1262279445084bf2e9e47541c182a504921ef43dc849d01f5028e03d85f70042571203dc07b09aa01ec21a801500661e8c14585f70be603ac17c8e9f1d2a028c3fb88031d463a843b8874710be216c1138e9d1d4a26f42bc856f0ac622bc16a8def1d2e3a641dd82f51ce9028e00a970100f7005401985f70be6222c03d80eb05f23a9a03dc88b0bee005401987a30be6231c03d85db0fc6550cb0d96d5026901ee08484d11de500ce9df85f700b217dc010803300f60d8c04e805f24d1027693787f72a9100ce03d83630be606ac04e81410146))) (q (q (ReplayFast.packedGroup 6 0x9ec1289269032a06644d395b3051d026659194b925e1025e463844c807b184401e86dd072500f6463803d06d212d402d809701fe04043234097a19e085c35982031dda404201ec8c7007a07a2047c615031d01de2e185c10ffa5a140a2880504d5019e03b80671dda4bc488140778de64b4410d806508c2277a011c023003901ce0e381c3033a380c7b992e51ed501a604286a080c300d44484047883e369c70a89470d46573a007cb150c4a1c9c023800f231901367028f8303f23dfa023c7290a0e165a017cad311a900a67c08f7f033e3e1a001c02900060084023801d00b6013c100802f05de025c05140298042000c023801d0a1213144a488df138a01a2001c01d008e0164010802900065cfc18b807715e259dc4a4402f803a011c02c8021005e0c5c03b80cd01f222fc578402f803a5cfc0234003805200bca33802f00420074023847b0006042426884bd1b563afc75e8947087203748628df309ba022c0398ec520220c44186830307be5de400c4029805e008402c80470966007446d87e30a120184026835905c258b43e691371ed23be4093977b063e4d9406e8b41136600a2026d73f01c9011e023805905fe00bc010801d221e0e34369882f13d227b474d8323114242c4143814b03b2219c0cb80e104f610e40949024808f016417f8021005e0074023880f0ff2443c1c6882f008623544f4832300560d8c4508a3b04f607640cb8866808f01343fd87ef0fa612cc02383e9232e0a1c3748059090200bc00e8f2d0646023c441926f276603040b6408f973e0304a33816c809b12cc02383e9046e465c14386e900b212040178021003a03b48d69501067204242528ebf2c9a10e41f1832304f60da493387cd2d4a0042023c05905fe00bc03087e32902550c28486b30d7a20bc023835902460502023cb951ef100be01785090067016400e803308ea008408c91e0806700cc19b402f804200bc00e8059008e000c24081372a12061a023c33706720bfc0b38a02806754f417f402f813a0074017808d24d25324470816b0056149c04c402f87aa0274011c13b011900760558273003a0d0c02c825d01d22aea00ec023003a00cc026837d00b209740178047015609cc3148114804702ac010401d815601341be92ef01de09cc0118247011e5c5c060804d06fa02ac139849d00664bbc077805904ba00bc0238283031a115400e87d308a5023e026837d0df212cc01780470f9a27041004033815609cc02c825d04a601341be92ef005e011c2848247093a00cc0878283011e11543f887f9215e5b6c12d91da811f01341be805904ba02ac1398509048e1274129841b29920d4c87487b5021e1be4259872b0e4e03c4b4688ce806701341be80ab04e6016412e8253083613144a3915d25de03bc37c84b3232e02b4565888302f20d4c95087d302660604039803309fe1e7c2bf81450d3a5ab2026c0f3048e00bc02380ab04e6016412e810b011e0d54026408f821603cc123802f011d042e055827300b2097448480e9928e431407440f3815609cc02c825d1212251c48e90c5080e0f24017804701f203a408d825301e6111c085411b815609cc19383c900b212041f984eb10f103ce055827300b2097448480f9129a22f4017804706c602ac139849b00b20974874810f105e1ed41fb8b2b040208cc9d6811a805f00bc02c825c805f03cc1be80ab04e600bc1238509027100be055827302560b9c20e8af1128e2474079837d005e0d0c97794c901de0d4c341898d0fa6552441b8b00825702ac139813901e60df40558273093a0b6423c82ef25de008407784c1131a25244a587d311422354aa48353106e0e3c087882f0f6a218c09581d8805f02ac139849f01e60df423c802f01ea04d491d41398b520d0a079c0ab04e6016412e8407105e03ca097c1e7063502ae09f8139025e02aa09fc335027304e41a1813f11162ab209fc1390686091c02c825d008e0054097837d09420db46de9751123e24cc206888b163d04e6097837d048e128402c825d06da079c9df80472ea25db2097c0d7025d04d63e988d506a5035e9df8135008e094ca3382e7010e005444590bf01ae5d8412e41359116519c1738435002a050c12e8425206904be06d834301ee222c00a93c082470ce407b82a304e6033402c815b0b8e3ae404d8e7881d7056409c833681cb0cf417f85a9062d038e1ce85a9066d02c6046825c80eb01d41ff80b0813b1be425c81ef03d203941ee809d066a5a1204ec1e901ca016418494c905d210340f786f907ba164c116882f066e03ac04e85c301c603cc1ce409d83de1be41ee8593045a027400981230eae49a2091c60322e204c409140e5816a0bb4010833700b20c2407280f1905e1ba404e8013106e03840ec934910c61a94bcc40e580b20c2441782ed01ca1a8410080e103b24244078908481cb07a436d80b501d613f438485bf2d4a07a42c984b901ca0decb4240e5816a016418480e309ca0392071c33703d2038cb9f82e681cb1be419b8059061220bc01081e9073a03cc174884304fe211c3cf82cb007204bc07240eb866e0164184882f004207a43e687c30f92054c1ce827f01e60ba205ac1e9285602be00a888b015e0ba417681e901d60e2403683a3059a02d2075c13501d60c2209aca47015e068c1db8f3481d74efc1ce82d9015e) (ReplayFast.packedGroup 6 0xbbc05b801d138a560c05180c107ee1f3418f88d70336071c15f8fa4807b00ec05b8481003a008400183a7097a252446f89c52b3201a4ac180a306c60304aa987cd1ed20c7c15381110fc607ea01dc0b7003a00ec01e973f052900f601d803d016e007403382ef004213144a488df13ca27141ea90d9014604c441495df01160804052403d80ce02dc010805700bd00ee03380b7003a008413d82ff00761114369803d221e27b4858814b0116016a01ec01d04f60c8c06780750116083401e4075809e0072033c0b700ae019a034d59900d1019e05b801d0042019c369931d00d35cfc18b40678042056c0a097651e81016e13d8f691c0a0d64af683d71ead01460d081711e49011e023809d0745011e02c8309090603dc0288047066d014602893bf073901460f3848701ee16a419b80af1116138c2ed805928920ba41c483090fa6128cbc0403da1e2560a01dc0b70005007e246888f057a4462008d2910f523c3c94580228013002452f84b70bbe004401d835f1116459426d94190bb64efc00e8465003e00aa01dc00914be00ec008805b0db6082c2ef803d01ee014417e82a321f20072028ca5f0fc612dc1ac82e1099601646df93e7232201145b2802a807b002452f8011093e11f402c83a929b900ee0048a5f0022016c1058025007627dc071800914be082c008802500b203ac0098075088e5714310403b8012297c1058011004a016400e80d3093e019c1fa402594be1f8c25b801306be222c26d98550bb629e405480af003a0edc0158837080a02c40ef8082803f297c27680ef21f20c5c84d82b08023002452f805b0026297c46d802b01b6000c0348011101e07647b840118026297c06d8003274e236c03486db2a865204056866710861aec11595c1149e141c315875d012500260048889273203dc004820b0212004c3ee803b0055002602c80110976127c004848100425372004c059001203d409b40098416016405b80090026177c02d810921723b0475e808f2472201c2db80948023016400985df002200f411b80b7011a0cda008c0090026082c2ef801d004a4efc00f801501ee042404b86db1dce36b487c85ab07321bb45b2801100560a3c070844102523ba2012c01d00b2082c2ef8003046e03d487c82a300ee042475e810d1d7d0026009820b0bbe13cc0048025277e0214001801d00b2014411b80f51446218419180c1008a1f34141802b0dda00441a780c7064a063413d40518416002401293bf09e60214001805900ee007424481f700a212f203bc3b306c60442028c4f3004a021400493bf0006082c0fb9306804b00241058013004a00749df8059000607dc075805107ea0cda028c0590112008c03b92bb02de0d6a012c0092172016a004c0130bbe016c2cc80f70012023c02c81370bbe026437682f3094a0b642438059164a084c0978b33144e0c24028802511d60dc41b787d70faa031448a8a07113a032439240998026177c046c6ed0119025e07b90f9011f0e64376808d0739002607b84f303ce021400e81d30da643e402c886107320c5c37680cb0186129494e8b2511d6014446f89e500120f544af875509f61d444384085a92e0212046c08916490206820819f207501d60d183b70d4254cc79540558df25324a338055118e035c05a8023002a222cab093bf0266007c09080892a66023450188e10a4e025a02ac0550006009c3f1835d29322094232825880ab4bbc00193a70042519c04e94c9005603bc02a82ff0d0620bc03a83230d9e44ec4f189e922ba22843748ab080eb519c04e94c900561a0c03a808100261a84044817f01f9020600196db2e6a532403a86dd004e1be425881ef01021c340a995490fbe1f6c04792f90702208405d8107053209dc201408f919e06ec47a850720c20512040c6f909625a345cf405580060084a33809d274e04dc24e8081129a22f44a3891d01de009c14594c90056023c04c8055131a0b643e987a7065a5524112809f05de04dc24e8081129622844a489e5128e24c448e87bd01f612fa04fc0ef004e53245cf80752e6a030447a811720c202243d1909c80ab02640018021274e04dc0779467013a1274040894b114225244f2892b128e457448e94c9005602ac23b8125016642e41d0913b105e1ba434186a712ae219c41b88390e8e55243e9833300aa177416e82db0736145c09e809e8167000c37c93a7096217f405f40ab80061be49d384b10bfa0c5a04cc00300424e9c09b80ef28ce0274047849d010225244f294c90056009c04c975523aa1b3c18b80a30d060d8c50086a10402410a04cd3a7131a0fb43e980c101a255245cf8408812f10940e2408f8bbe004c044979480ef0074033d3af0161015e0018444807b222c00a920e804f009c02c803c809b029c0c98e04807b00f485c88c7004e02dc010844d1ed20da49348aeb06f61f8c2909626804f00f40139313016d009e01e86df004e131c4c8937f01b21d02013c03d0de6118410e8dbb009a037c47a80b3004e5cd2026c03d0bea124c01e92db08c2023c10e846500ce1b7c463863f00ee53240d4844302be013201ec03d012e45e436c8056812f0bf401ec03d00b2041401ec611118e00f40f481c1012e110c04c80871c0a2c8c9774099812e0a5412888c704f609f424d8764812f07a446381c1007a025c04c8e05010e)) (q (ReplayFast.packedGroup 6 0x6094a14804100460054054801301124154024861f014e2a1c164808120b10016009804b004207a401a8009000a21d404480010022177c08e88b7117645742938007192e10640e281311506010a002c0090026012c01081e9011200042ef8005007603e40228061098a00444a6894b117a149c08f81c50182034409892f318d9001e013800d002600bc565802b0fa60602002c0210026012c0f480890bbe047445e894d2ab900060028009002a008c01080130096001c05382e5000200c474940078026012c01081e9000a008c08140058026012c01081e901120014084802d000e00e400c8e19000a012c0108109002600b4003803900320b947498005009600840f48109002600b40038039008a006443a8f7d0096004c0538021100e49ac15d83632f8210fc01b40398026012c01081e90112383405382e51d0e00f43fd82af06c62a240bd40078026001401685df000e0e42016c04b00c1001e002804b002600840f48089021200640228e190042004c02580a705ca2a1c95e806b0682001c01f40058212012c01081e9002600e40448dab1be6001454392bd00d64a3c003802d007f274c027403980ae030401c804b0042004c02980a7007e143c0c6804c80af0424025802103d2004c0448e6b05ca37ca01cc1090026014c01c80671d8100e60258013014e0084172810900721ffc40482c1063e39c4010804c80a7004c025802103d20224048404d801200c2024c0191c31011621588748087328c639945d190100f67b680731ee100ee07c8c8480730b1c053401d807e29f2005c67700460074005805b0026077c031802a801f003c01d8039014e01140218039007a014a022c00d007a00e40198027009a1fcc02c8acb0759010e0328144801f009c01d8039014e00f4015800f03d2022445880e11c11003e02a80431bbe3d7a002c8b1008a003c02b8007000a46344e987270c260122033cec3033e3b22032c01900bd018e02280332339017e02f908d20f2084472f405f80be067c0e78e5680bf39a40d69082805b3b04763820f1d91007e0dd82310059000600f80008097012c000405d80fe0002005c00b0001016e35c800080b305a40004057837a0002024c049000101560d9800080a71f74000405183720002027d83d0001013694b8000808f087400040458dde0002021c70b000100f6346800080771a6c00040398d320002019c6d50001009e4448000804b1bcc0004023911a0002010c5f500010076390800080371c7400040198e2e000200bc7110001004636c8000801b1bc4000400394be000600193bf0006003400084ab00aa07bc00883c10032005cabd806d0df2222c3c786db2d0a5584441934f0fbe276a00cc011000600341e08001095601540f786db066a1be4934888b2d0a547cba48b652be90006001800d277e000400b8111111602a421a921b08ca12b43f180250985005e008804700460164058801d000600340318079010e0a3a000c003001a222c0548011277e016422083c100025d9479f815709de002475e809b20010046001800d15d9000e00180590022006400d8021088e0acc1618017095e1f8c86440178032005c032801b00420b0c00880b8802f006c00c802105860acc0018059088e005c0088027209a02e436e805d270e29142634027800600640088017004e0284009801b00420b0c15986dd040e58dc23084652e2a0422013c007000a00e432340218036004401080271d7e566c08440278022008400d959b09a1006e00c80170dba000c0088059008e0084226804d00363da401386030d1e21f454b96ad1e823afc0ab835909a1009e00880210006011c00b86dd00320164226804d00360ce419e9531005606843418f251f0a15ac7c086451601006ea98801b00a200aa00dc6030d1e21f4b5680f71d7d0066001801100b2011c0108019089a01347028013010e3e0c14a827b050a044c23b849f1b4e07344a3868f218a52b400d40198006011c00c8089004e380a00cc0270032000c02c80130f4640040198319102a004405e403385aa0b3c223827104ee4882013c01900220d740844019804e000c02c8047004201f404480130f4606147fd835d026e00cc00c81131f063ed4156833a80333fec1458ebf1d8a3b3422382ad057200643b883c91d761d3403d40338ff23b4c00884d0804f01640108e051be6380c156835d1c0204dc1958e130ff2386200bc011000600ca008c00300b2011c0108055088e005c9348f590022007407380b08023004402a8003002e49a4afa85052a924bbc25c86f906161254001805900aa005c22380270076041c02a961b2daa004cae6806d0fa100ee3d1801320c201c403785ad05a211b40a2401780224bbc9348017003a2bdc02740178dee180ca6c87368023000c023808900aa016422380211c0a13a4008400380b2008405b801d007600f417f804300060d8c7b4843906b60114417836d00560f4c7bc94230c061a44098862d1ee2119c0bb82bf0f46005a001c03d00860ce405b82ff0546007406680210da620bcacc901311c623840018919125a0d6ca13836d09460bc40294043807a0bfc02a882f06b600ec05b8481003a0e3486c8043064627a44f683630f9a24b4858942127ca560a01ec0b7003a0084262894911be01a401d8363007a1be425c80211ed25df470181d11ee2) (ReplayFast.packedGroup 3 0x1380550026012c01081e90112004c0258005101a00544078007014e49ac15d835d02fe0024001800080130004012804b0026007410c92ed008e610c096846909620ef439c8028800f00144078e18800b0014019805c800b000497780050fda000400c80ec800b005c000802503de0014362800f000e181430380191026002411780d5068e183c125400980260064002800710264dac0258017000200940f786c502fe183402f4007802e000401281ef0d8a1fcc3ff800f0c0a00943ce87a1000e116c3d982eb15a9001e302801e800b000497780bb00a1000e0128033003500060018001000a012c01081e90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43560 : (runProg 6 (evenMask 217) (s43560,get4 s43560 0) p43560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h62 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s43560 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2879 120),(R Z7567 u24 24),(R u1 Z15 1)⟩,⟨(R Z718 u80 80),Z4054,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1411,Z5073,Z1411,Z1411⟩,⟨(R Z2107 u42 42),(R (R Z6780 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩⟩,⟨⟨(R u8 Z148 8),(R u127 (R Z3259 u125 125) 127),(R Z7753 u64 64),(R u8 Z148 8)⟩,⟨Z983,Z4202,Z983,Z983⟩,⟨(R u29 Z1506 29),Z5224,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2251,(R (R Z6936 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z343,Z3498,Z343,Z343⟩,⟨Z1122,Z4402,Z1122,Z1122⟩,⟨Z1751,Z5426,Z1751,Z1751⟩,⟨(R Z2457 u16 16),(R Z7144 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z536,Z3688,Z536,Z536⟩,⟨(R u93 Z1293 93),Z4915,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1866,Z5674,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2927 113),(R Z7622 u64 64),(R u65 Z34 65)⟩,⟨Z830,Z4083,Z830,Z830⟩,⟨Z1427,Z5097,Z1427,Z1427⟩,⟨(R u106 Z2178 106),Z6800,(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨(R Z189 u72 72),Z3333,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1014 u24 24),Z4220,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u29 Z1564 29),Z5258,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2293 u124 124),(R Z6977 u24 24),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3540,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1145,Z4450,Z1145,Z1145⟩,⟨(R Z1813 u103 103),Z5464,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2486 u80 80),(R (R Z7294 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨Z1336,Z4942,Z1336,Z1336⟩,⟨Z1940,(R Z6026 u64 64),Z1940,Z1940⟩,⟨(R u120 Z2667 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3037 127),(R (R Z7659 u24 24) u64 64),(R u65 Z66 65)⟩,⟨Z920,Z4132,Z920,Z920⟩,⟨Z1456,Z5129,Z1456,Z1456⟩,⟨Z2203,(R (R Z6828 u24 24) u64 64),Z2203,Z2203⟩⟩,⟨⟨Z247,Z3399,Z247,Z247⟩,⟨Z1031,Z4289,Z1031,Z1031⟩,⟨(R (R Z1629 u16 16) u64 64),Z5321,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z480,Z3594,Z480,Z480⟩,⟨Z1184,Z4520,Z1184,Z1184⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3810,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1356,Z4973,Z1356,Z1356⟩,⟨Z1972,(R (R Z6305 u16 16) u80 80),Z1972,Z1972⟩,⟨(R Z2757 u56 56),(R (R Z7470 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u60 Z3074 60) u64 64),Z7701,(R u1 Z103 1)⟩,⟨Z941,Z4156,Z941,Z941⟩,⟨(R u93 Z1484 93),Z5196,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,Z6856,Z2225,Z2225⟩⟩,⟨⟨Z292,Z3454,Z292,Z292⟩,⟨(R u93 Z1070 93),Z4336,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨Z2382,Z7099,Z2382,Z2382⟩⟩,⟨⟨Z502,Z3642,Z502,Z502⟩,⟨Z1238,Z4600,Z1238,Z1238⟩,⟨Z1848,Z5599,Z1848,Z1848⟩,⟨(R u113 Z2552 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3868,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1389,Z5012,Z1389,Z1389⟩,⟨(R u39 Z2032 39),(R Z6449 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2820 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2883 120),(R Z7575 u24 24),(R u65 Z21 65)⟩,⟨Z722,Z4062,Z722,Z722⟩,⟨Z1415,Z5077,Z1415,Z1415⟩,⟨(R u109 Z2121 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u8 Z159 8),(R u127 (R u120 Z3298 120) 127),Z7776,(R u8 Z159 8)⟩,⟨Z988,Z4207,Z988,Z988⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5230,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u60 Z2261 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3508,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1128,Z4423,Z1128,Z1128⟩,⟨(R u106 Z1756 106),Z5434,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7157 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z543,Z3718,Z543,Z543⟩,⟨Z1309,Z4923,Z1309,Z1309⟩,⟨Z1870,Z5711,Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2946,(R Z7636 u24 24),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4097,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u60 Z1431 60),Z5105,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2182 106),Z6811,(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨(R Z193 u72 72),Z3341,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1018,Z4235,Z1018,Z1018⟩,⟨(R u93 Z1581 93),Z5268,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2301 45),Z6984,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3563,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1161,Z4472,Z1161,Z1161⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z564,Z3764,Z564,Z564⟩,⟨Z1343,Z4953,Z1343,Z1343⟩,⟨Z1949,(R Z6098 u64 64),Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3044 127),(R Z7663 u24 24),(R u65 Z70 65)⟩,⟨Z924,Z4138,Z924,Z924⟩,⟨(R Z1463 u124 124),Z5139,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2211,Z6835,Z2211,Z2211⟩⟩,⟨⟨Z256,Z3417,Z256,Z256⟩,⟨Z1035,Z4314,Z1035,Z1035⟩,⟨Z1637,Z5330,Z1637,Z1637⟩,⟨(R u45 Z2331 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z486,Z3615,Z486,Z486⟩,⟨Z1195,Z4533,Z1195,Z1195⟩,⟨Z1834,Z5542,Z1834,Z1834⟩,⟨(R u49 Z2524 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z594,Z3820,Z594,Z594⟩,⟨Z1360,Z4981,Z1360,Z1360⟩,⟨Z1976,(R (R Z6314 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2772 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7708,(R u65 Z117 65)⟩,⟨Z958,Z4170,Z958,Z958⟩,⟨(R u93 Z1489 93),Z5202,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R Z6873 u64 64),Z2235,Z2235⟩⟩,⟨⟨(R Z296 u72 72),Z3460,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1083 93),Z4350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5373,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7109 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z506,Z3656,Z506,Z506⟩,⟨(R Z1248 u72 72),Z4604,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1852,Z5611,Z1852,Z1852⟩,⟨(R u113 Z2556 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3876,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1393,Z5024,Z1393,Z1393⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6538,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2867 120),(R Z7500 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2887 120),Z7582,(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4070,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1419,Z5083,Z1419,Z1419⟩,⟨(R u106 Z2166 106),(R (R Z6788 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z175,Z3317,Z7800,Z175⟩,⟨Z993,Z4211,Z993,Z993⟩,⟨(R u93 Z1531 93),Z5238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u106 Z2272 106),(R (R Z6944 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u8 Z357 8),Z3525,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1135,Z4428,Z1135,Z1135⟩,⟨Z1765,Z5444,Z1765,Z1765⟩,⟨Z2472,(R (R Z7192 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z547,Z3733,Z547,Z547⟩,⟨Z1321,Z4927,Z1321,Z1321⟩,⟨(R u109 Z1905 109),Z5738,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u106 Z2982 106),(R Z7640 u24 24),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4103,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1441,Z5115,Z1441,Z1441⟩,⟨(R u106 Z2186 106),(R Z6819 u24 24),(R u106 Z2186 106),(R u106 Z2186 106)⟩⟩,⟨⟨Z218,Z3359,Z218,Z218⟩,⟨Z1022,Z4260,Z1022,Z1022⟩,⟨(R u93 Z1591 93),Z5280,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7038 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,⟨(R Z1171 u24 24),Z4495,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1822,Z5512,Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z569,Z3771,Z569,Z569⟩,⟨Z1347,Z4957,Z1347,Z1347⟩,⟨Z1960,(R Z6166 u64 64),Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3056 60),(R Z7667 u24 24),(R u1 Z89 1)⟩,⟨Z928,Z4143,Z928,Z928⟩,⟨(R u29 Z1469 29),Z5151,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2215,Z6840,Z2215,Z2215⟩⟩,⟨⟨(R u8 Z263 8),Z3427,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1039,Z4325,Z1039,Z1039⟩,⟨Z1647,Z5342,Z1647,Z1647⟩,⟨(R u45 Z2338 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u106 Z492 106),Z3619,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1199,Z4555,Z1199,Z1199⟩,⟨Z1838,Z5554,Z1838,Z1838⟩,⟨(R u49 Z2528 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z601,Z3830,Z601,Z601⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨(R u39 Z1987 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2785 u126 126),(R (R Z7479 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u62 (R Z3183 u61 61) 62),(R Z7732 u64 64),(R u65 Z127 65)⟩,⟨Z967,Z4191,Z967,Z967⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2239,(R Z6900 u64 64),Z2239,Z2239⟩⟩,⟨⟨(R u8 Z302 8),Z3465,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1102,Z4374,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5385,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7113 u24 24),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z519,Z3675,Z519,Z519⟩,⟨(R u29 Z1261 29),Z4905,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1856,Z5638,Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3881,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1401,Z5059,Z1401,Z1401⟩,⟨Z2067,Z6720,Z2067,Z2067⟩,⟨(R u120 Z2871 120),Z7516,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u120 Z2891 120),Z7586,(R u65 Z29 65)⟩,⟨(R Z772 u80 80),Z4075,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u60 Z1423 60),Z5091,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2174 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩⟩,⟨⟨Z182,Z3323,(R Z7811 u64 64),Z182⟩,⟨Z1003,Z4216,Z1003,Z1003⟩,⟨Z1553,Z5248,Z1553,Z1553⟩,⟨(R u106 Z2279 106),(R Z6973 u24 24),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3531,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1140,Z4436,Z1140,Z1140⟩,⟨Z1789,Z5454,Z1789,Z1789⟩,⟨Z2482,(R (R Z7200 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z555,Z3741,Z555,Z555⟩,⟨Z1329,Z4938,Z1329,Z1329⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨(R Z2651 u56 56),(R (R Z7447 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3002 60),(R Z7645 u24 24),(R u65 Z62 65)⟩,⟨Z904,Z4124,Z904,Z904⟩,⟨Z1447,Z5121,Z1447,Z1447⟩,⟨Z2191,(R Z6823 u24 24),Z2191,Z2191⟩⟩,⟨⟨(R u65 Z232 65),Z3393,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1026,Z4272,Z1026,Z1026⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5315,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2317 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z470,Z3579,Z470,Z470⟩,⟨Z1177,Z4516,Z1177,Z1177⟩,⟨Z1826,Z5522,Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z7351,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z580,Z3794,Z580,Z580⟩,⟨Z1352,Z4967,Z1352,Z1352⟩,⟨Z1968,(R (R Z6294 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u62 Z2743 62),(R (R Z7466 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z3066 60),(R (R Z7677 u24 24) u64 64),(R u1 Z99 1)⟩,⟨Z932,Z4148,Z932,Z932⟩,⟨(R u29 Z1474 29),Z5178,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2220,Z6848,Z2220,Z2220⟩⟩,⟨⟨Z282,Z3436,Z282,Z282⟩,⟨(R u29 Z1044 29),Z4330,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1655 u80 80),Z5352,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2359 109),Z7084,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u106 Z498 106),Z3635,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u120 Z1231 120),Z4568,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1844,Z5589,Z1844,Z1844⟩,⟨(R u49 Z2532 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3860,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1383,Z5002,Z1383,Z1383⟩,⟨(R u39 Z2001 39),(R (R Z6341 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7484 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3245 127),(R Z7740 u64 64),Z139⟩,⟨Z971,Z4196,Z971,Z971⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2247,(R (R Z6932 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3491,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z1117 u24 24),Z4385,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1736 u42 42),Z5420,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7124,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z525,Z3682,Z525,Z525⟩,⟨(R u93 Z1281 93),Z4909,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1862,Z5658,Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z694 u16 16),Z3938,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1407,Z5063,Z1407,Z1407⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6747 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2875 120),(R Z7538 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2880 120),(R Z7570 u24 24),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4055,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1412,Z5074,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨(R u8 Z152 8),(R u127 (R Z3260 u125 125) 127),(R Z7758 u64 64),(R u8 Z152 8)⟩,⟨Z984,Z4203,Z984,Z984⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5225,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u60 Z2252 60),(R (R Z6937 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3500,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1124,Z4403,Z1124,Z1124⟩,⟨(R u106 Z1752 106),Z5431,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7145,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z539,Z3703,Z539,Z539⟩,⟨(R u93 Z1299 93),Z4916,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1867,Z5675,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2933 113),(R Z7633 u24 24),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4086,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1428 60),Z5102,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2179 106),(R Z6805 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩⟩,⟨⟨(R Z190 u72 72),Z3335,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1015 u24 24),Z4230,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u29 Z1565 29),Z5259,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2297 45),(R Z6978 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3542,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1146,Z4451,Z1146,Z1146⟩,⟨(R Z1814 u103 103),Z5468,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2487 u80 80),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z561,Z3761,Z561,Z561⟩,⟨Z1337,Z4943,Z1337,Z1337⟩,⟨Z1943,(R (R Z6042 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2673 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3038 127),(R Z7660 u24 24),(R u65 Z67 65)⟩,⟨Z921,Z4134,Z921,Z921⟩,⟨Z1460,Z5132,Z1460,Z1460⟩,⟨Z2204,Z6830,Z2204,Z2204⟩⟩,⟨⟨(R u8 Z249 8),Z3403,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1032,Z4290,Z1032,Z1032⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5322,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2326 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z483 u42 42),Z3595,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1186,Z4530,Z1186,Z1186⟩,⟨Z1831,Z5533,Z1831,Z1831⟩,⟨(R u113 Z2521 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3813,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1357,Z4974,Z1357,Z1357⟩,⟨Z1973,(R (R Z6306 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2763 120),(R (R Z7471 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u60 Z3075 60) u64 64),(R Z7704 u64 64),(R u1 Z104 1)⟩,⟨Z953,Z4166,Z953,Z953⟩,⟨(R u93 Z1485 93),Z5197,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z6857,Z2229,Z2229⟩⟩,⟨⟨Z293,Z3455,Z293,Z293⟩,⟨(R u93 Z1076 93),Z4346,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5364,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R Z7106 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u106 Z503 106),Z3644,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u120 Z1240 120),Z4601,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1849,Z5602,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3873,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1390,Z5015,Z1390,Z1390⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z6450 u24 24),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7490,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2884 120),(R (R Z7577 u24 24) u64 64),(R u65 Z22 65)⟩,⟨Z724,Z4063,Z724,Z724⟩,⟨Z1416,Z5078,Z1416,Z1416⟩,⟨(R u109 Z2122 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R u8 Z160 8),(R u127 (R u120 Z3299 120) 127),(R Z7781 u64 64),(R u8 Z160 8)⟩,⟨Z989,Z4208,Z989,Z989⟩,⟨(R u93 Z1527 93),Z5235,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2262 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3512,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1132,Z4425,Z1132,Z1132⟩,⟨Z1757,Z5437,Z1757,Z1757⟩,⟨Z2466,(R Z7162 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z544,Z3719,Z544,Z544⟩,⟨Z1310,Z4924,Z1310,Z1310⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u60 Z2947 60) 62),(R Z7637 u24 24),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4098,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1432 60),Z5106,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2183 106),Z6812,(R u106 Z2183 106),(R u106 Z2183 106)⟩⟩,⟨⟨Z194,Z3351,Z194,Z194⟩,⟨Z1019,Z4254,Z1019,Z1019⟩,⟨(R u93 Z1582 93),Z5271,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2302 45),Z6998,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3564,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1167,Z4478,Z1167,Z1167⟩,⟨Z1819,Z5509,Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z565,Z3765,Z565,Z565⟩,⟨Z1344,Z4954,Z1344,Z1344⟩,⟨Z1951,(R (R Z6110 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3049 u124 124),(R Z7664 u24 24),(R u65 Z71 65)⟩,⟨Z925,Z4139,Z925,Z925⟩,⟨(R Z1464 u124 124),Z5142,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2212,Z6836,Z2212,Z2212⟩⟩,⟨⟨(R u8 Z258 8),Z3420,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1036,Z4316,Z1036,Z1036⟩,⟨Z1641,Z5334,Z1641,Z1641⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7077 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z488,Z3616,Z488,Z488⟩,⟨Z1196,Z4534,Z1196,Z1196⟩,⟨Z1835,Z5545,Z1835,Z1835⟩,⟨(R u49 Z2525 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z595,Z3821,Z595,Z595⟩,⟨Z1362,Z4982,Z1362,Z1362⟩,⟨(R u39 Z1980 39),(R (R Z6318 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2773 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7710,(R u65 Z118 65)⟩,⟨Z959,Z4171,Z959,Z959⟩,⟨(R u93 Z1490 93),Z5203,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,(R (R Z6886 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨(R Z297 u72 72),Z3462,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1088 93),Z4351,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5376,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),(R Z7110 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z512,Z3658,Z512,Z512⟩,⟨Z1254,Z4674,Z1254,Z1254⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3877,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1394,Z5042,Z1394,Z1394⟩,⟨(R u8 Z2043 8),(R Z6597 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2868 120),(R Z7501 u24 24),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2888 120),Z7583,(R u65 Z26 65)⟩,⟨(R Z748 u16 16),Z4071,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1420 60),Z5088,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2170 106),(R (R Z6789 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩⟩,⟨⟨Z176,Z3318,Z7801,Z176⟩,⟨Z997,Z4212,Z997,Z997⟩,⟨(R u93 Z1532 93),Z5241,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2273,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R u8 Z360 8),Z3527,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1137,Z4430,Z1137,Z1137⟩,⟨(R u39 Z1770 39),Z5445,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2473,(R (R Z7195 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z548,Z3735,Z548,Z548⟩,⟨Z1322,Z4928,Z1322,Z1322⟩,⟨(R u109 Z1906 109),Z5755,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u106 Z2992 106),(R Z7641 u24 24),(R u1 Z43 1)⟩,⟨Z883,Z4104,Z883,Z883⟩,⟨Z1442,Z5116,Z1442,Z1442⟩,⟨(R u106 Z2187 106),(R Z6820 u24 24),(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3361,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z4262,Z1023,Z1023⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5298,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2313 109),Z7042,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,⟨(R Z1172 u24 24),Z4496,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1823,Z5515,Z1823,Z1823⟩,⟨(R u113 Z2512 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z573,Z3773,Z573,Z573⟩,⟨Z1348,Z4960,Z1348,Z1348⟩,⟨Z1961,(R (R Z6173 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2731 u125 125),(R (R Z7463 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u60 Z3060 60),(R Z7671 u24 24),(R u1 Z90 1)⟩,⟨Z929,Z4144,Z929,Z929⟩,⟨(R u29 Z1470 29),Z5152,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,Z6841,Z2217,Z2217⟩⟩,⟨⟨Z265,Z3432,Z265,Z265⟩,⟨Z1040,Z4326,Z1040,Z1040⟩,⟨Z1650,Z5343,Z1650,Z1650⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u106 Z495 106),Z3620,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1200,Z4556,Z1200,Z1200⟩,⟨Z1839,Z5572,Z1839,Z1839⟩,⟨(R u49 Z2529 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,⟨Z1374,Z4992,Z1374,Z1374⟩,⟨(R u39 Z1996 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,(R (R Z7480 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3242 127),Z7733,(R u65 Z128 65)⟩,⟨Z968,Z4192,Z968,Z968⟩,⟨(R (R u93 Z1499 93) u125 125),Z5211,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2240,(R (R Z6902 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R u8 Z303 8),Z3467,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1105,Z4376,Z1105,Z1105⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨(R u109 Z2412 109),(R (R Z7117 u24 24) u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z521,Z3677,Z521,Z521⟩,⟨(R u29 Z1266 29),Z4906,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1859,Z5653,Z1859,Z1859⟩,⟨(R u49 Z2577 49),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3899,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1402,Z5060,Z1402,Z1402⟩,⟨(R u120 Z2068 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2872 120),(R Z7521 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u120 Z2892 120),(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),Z4078,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1424,Z5092,Z1424,Z1424⟩,⟨(R u106 Z2175 106),Z6793,(R u106 Z2175 106),(R u106 Z2175 106)⟩⟩,⟨⟨Z183,Z3325,(R Z7822 u64 64),Z183⟩,⟨Z1004,Z4217,Z1004,Z1004⟩,⟨(R u29 Z1554 29),Z5249,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u106 Z2281 106),(R Z6974 u24 24),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3533,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1142,Z4446,Z1142,Z1142⟩,⟨Z1799,Z5455,Z1799,Z1799⟩,⟨(R Z2483 u80 80),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,⟨Z1330,Z4939,Z1330,Z1330⟩,⟨Z1934,(R (R Z5970 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u120 Z2660 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z3007 60),(R (R Z7651 u24 24) u64 64),(R u65 Z63 65)⟩,⟨Z906,Z4126,Z906,Z906⟩,⟨Z1450,Z5122,Z1450,Z1450⟩,⟨Z2197,(R Z6824 u24 24),Z2197,Z2197⟩⟩,⟨⟨(R u65 Z233 65),Z3394,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1027,Z4274,Z1027,Z1027⟩,⟨Z1606,Z5316,Z1606,Z1606⟩,⟨(R u109 Z2318 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z471,Z3589,Z471,Z471⟩,⟨Z1179,Z4517,Z1179,Z1179⟩,⟨Z1827,Z5523,Z1827,Z1827⟩,⟨(R u113 Z2516 113),(R Z7382 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z581,Z3795,Z581,Z581⟩,⟨Z1353,Z4968,Z1353,Z1353⟩,⟨Z1969,(R (R Z6298 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u62 Z2751 62),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z3067 60),(R Z7696 u64 64),(R u1 Z100 1)⟩,⟨Z933,Z4150,Z933,Z933⟩,⟨(R u29 Z1475 29),Z5193,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2222,Z6849,Z2222,Z2222⟩⟩,⟨⟨Z283,Z3437,Z283,Z283⟩,⟨(R u29 Z1056 29),Z4332,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1656 u80 80),Z5353,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7089,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z499,Z3637,Z499,Z499⟩,⟨Z1232,Z4571,Z1232,Z1232⟩,⟨Z1845,Z5592,Z1845,Z1845⟩,⟨(R u113 Z2549 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3861,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1384,Z5003,Z1384,Z1384⟩,⟨(R u39 Z2002 39),(R (R Z6342 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3246 127),Z7741,Z141⟩,⟨Z979,Z4198,Z979,Z979⟩,⟨(R u29 Z1503 29),Z5217,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2248 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u39 Z319 39),Z3493,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R Z1118 u24 24),Z4398,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1737 u42 42),Z5421,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2435,(R Z7127 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z530,Z3683,Z530,Z530⟩,⟨(R u93 Z1286 93),Z4910,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1863,Z5663,Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4050,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1408,Z5064,Z1408,Z1408⟩,⟨Z2083,(R (R Z6749 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 Z2876 120),Z7546,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2881 120),(R Z7571 u24 24),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4056,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1413,Z5075,Z1413,Z1413⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨(R u8 Z153 8),(R u127 (R Z3261 u125 125) 127),Z7769,(R u8 Z153 8)⟩,⟨Z985,Z4204,Z985,Z985⟩,⟨(R u29 Z1508 29),Z5226,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2259 60),(R (R Z6938 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3505,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1125,Z4404,Z1125,Z1125⟩,⟨(R u106 Z1753 106),Z5432,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7146,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z541,Z3706,Z541,Z541⟩,⟨Z1304,Z4921,Z1304,Z1304⟩,⟨Z1868,Z5693,Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2934 113),(R Z7634 u24 24),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4087,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1429 60),Z5103,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2180 106),(R Z6806 u24 24),(R u106 Z2180 106),(R u106 Z2180 106)⟩⟩,⟨⟨Z191,Z3337,Z191,Z191⟩,⟨Z1016,Z4231,Z1016,Z1016⟩,⟨(R u29 Z1567 29),Z5262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2298 45),(R Z6979 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z429,Z3543,Z429,Z429⟩,⟨Z1147,Z4452,Z1147,Z1147⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u49 Z2505 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z562,Z3762,Z562,Z562⟩,⟨Z1341,Z4947,Z1341,Z1341⟩,⟨Z1946,Z6062,Z1946,Z1946⟩,⟨(R Z2678 u124 124),(R (R Z7455 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3042 127),(R Z7661 u24 24),(R u65 Z68 65)⟩,⟨Z922,Z4135,Z922,Z922⟩,⟨(R Z1461 u124 124),Z5133,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2209,Z6831,Z2209,Z2209⟩⟩,⟨⟨(R u8 Z250 8),Z3412,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1033,Z4294,Z1033,Z1033⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5328,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7074 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z484 u42 42),Z3613,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1190,Z4531,Z1190,Z1190⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨Z2522,(R (R Z7403 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z591 u16 16),Z3817,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1358,Z4979,Z1358,Z1358⟩,⟨Z1974,(R (R Z6309 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2764 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u60 Z3077 60) u64 64),Z7705,(R u65 Z115 65)⟩,⟨Z954,Z4167,Z954,Z954⟩,⟨(R u93 Z1486 93),Z5198,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z6863,Z2231,Z2231⟩⟩,⟨⟨(R Z294 u72 72),Z3456,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1077 93),Z4347,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5367,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7107 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u106 Z504 106),Z3647,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u120 Z1242 120),Z4602,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1850,Z5603,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3874,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1391,Z5016,Z1391,Z1391⟩,⟨(R u39 Z2035 39),(R Z6470 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u127 Z2828 127),Z7494,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2885 120),Z7579,(R u65 Z23 65)⟩,⟨(R Z745 u16 16),Z4066,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1417 60),Z5079,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2164 106),(R (R Z6786 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨Z161,(R u127 Z3300 127),(R Z7786 u64 64),Z161⟩,⟨Z991,Z4209,Z991,Z991⟩,⟨(R u93 Z1528 93),Z5236,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u106 Z2269 106),(R (R Z6942 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R Z352 u103 103),Z3514,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1133,Z4426,Z1133,Z1133⟩,⟨(R u106 Z1758 106),Z5438,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2467,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z545,Z3721,Z545,Z545⟩,⟨Z1315,Z4925,Z1315,Z1315⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5719,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2614 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 (R u60 Z2957 60) 62),(R Z7638 u24 24),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4099,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1433 60),Z5109,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2184 106),(R Z6817 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1020,Z4256,Z1020,Z1020⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5272,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2303 45),(R Z7000 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3566,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1169 u24 24),Z4489,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1820,Z5510,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z567,Z3767,Z567,Z567⟩,⟨Z1345,Z4955,Z1345,Z1345⟩,⟨Z1954,(R Z6122 u24 24),Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z87,(R u60 Z3054 60),(R Z7665 u24 24),Z87⟩,⟨Z926,Z4140,Z926,Z926⟩,⟨(R Z1465 u124 124),Z5143,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2213,(R Z6838 u64 64),Z2213,Z2213⟩⟩,⟨⟨(R u8 Z261 8),Z3422,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1037,Z4318,Z1037,Z1037⟩,⟨Z1643,Z5335,Z1643,Z1643⟩,⟨(R u45 Z2333 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u106 Z489 106),Z3617,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1197,Z4535,Z1197,Z1197⟩,⟨Z1836,Z5546,Z1836,Z1836⟩,⟨(R u49 Z2526 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,⟨Z1368,Z4985,Z1368,Z1368⟩,⟨(R u39 Z1983 39),(R (R Z6321 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2776 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7711 u64 64),(R u65 Z125 65)⟩,⟨Z960,Z4172,Z960,Z960⟩,⟨(R u93 Z1491 93),Z5208,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2237,Z6890,Z2237,Z2237⟩⟩,⟨⟨(R Z299 u72 72),Z3463,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1091,Z4352,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5377,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7111 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z516,Z3671,Z516,Z516⟩,⟨(R u29 Z1255 29),Z4675,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1854,Z5619,Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3878,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1395,Z5057,Z1395,Z1395⟩,⟨(R u8 Z2045 8),(R (R Z6716 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2869 120),(R Z7509 u24 24),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2889 120),Z7584,(R u65 Z27 65)⟩,⟨Z750,Z4073,Z750,Z750⟩,⟨Z1421,Z5089,Z1421,Z1421⟩,⟨(R u106 Z2171 106),(R (R Z6790 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨Z177,Z3319,(R Z7802 u64 64),Z177⟩,⟨Z998,Z4214,Z998,Z998⟩,⟨(R u93 Z1534 93),Z5242,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2275,(R Z6971 u24 24),Z2275,Z2275⟩⟩,⟨⟨(R u8 Z366 8),Z3528,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1138,Z4433,Z1138,Z1138⟩,⟨(R u39 Z1782 39),Z5448,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2475,(R (R Z7196 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z550,Z3737,Z550,Z550⟩,⟨Z1323,Z4931,Z1323,Z1323⟩,⟨(R u109 Z1917 109),Z5756,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R (R Z7445 u16 16) u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2994 u124 124) u126 126),(R (R Z7642 u24 24) u64 64),(R u1 Z44 1)⟩,⟨Z894,Z4122,Z894,Z894⟩,⟨Z1444,Z5117,Z1444,Z1444⟩,⟨(R u106 Z2188 106),(R Z6821 u24 24),(R u106 Z2188 106),(R u106 Z2188 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3370,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1024,Z4266,Z1024,Z1024⟩,⟨(R u93 Z1593 93),Z5313,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2314 109),(R Z7052 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z462,Z3575,Z462,Z462⟩,⟨(R Z1173 u24 24),Z4514,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨(R u113 Z2513 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z574,Z3774,Z574,Z574⟩,⟨Z1349,Z4961,Z1349,Z1349⟩,⟨Z1962,(R (R Z6174 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2734,(R (R Z7464 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 Z3061 60),(R (R Z7672 u24 24) u64 64),(R u1 Z91 1)⟩,⟨Z930,Z4146,Z930,Z930⟩,⟨(R u29 Z1471 29),Z5159,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2218,Z6842,Z2218,Z2218⟩⟩,⟨⟨Z267,Z3433,Z267,Z267⟩,⟨Z1041,Z4327,Z1041,Z1041⟩,⟨(R Z1653 u80 80),Z5346,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7082,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z496,Z3632,Z496,Z496⟩,⟨Z1228,Z4566,Z1228,Z1228⟩,⟨Z1840,Z5587,Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z606,Z3858,Z606,Z606⟩,⟨Z1381,Z4993,Z1381,Z1381⟩,⟨(R u39 Z1998 39),(R (R Z6337 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2803 39),(R (R Z7481 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3243 127),Z7734,(R u65 Z129 65)⟩,⟨Z969,Z4194,Z969,Z969⟩,⟨Z1500,Z5212,Z1500,Z1500⟩,⟨Z2241,(R Z6905 u24 24),Z2241,Z2241⟩⟩,⟨⟨(R u8 Z308 8),Z3488,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1114,Z4378,Z1114,Z1114⟩,⟨(R Z1733 u42 42),Z5418,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7119,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z522,Z3679,Z522,Z522⟩,⟨(R u29 Z1267 29),Z4907,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1860,Z5654,Z1860,Z1860⟩,⟨(R u49 Z2578 49),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z671,Z3907,Z671,Z671⟩,⟨Z1404,Z5061,Z1404,Z1404⟩,⟨(R u120 Z2070 120),(R Z6736 u24 24),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2873 120),Z7525,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2893,Z7606,(R u65 Z31 65)⟩,⟨(R Z774 u80 80),Z4079,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1425,Z5093,Z1425,Z1425⟩,⟨(R u106 Z2176 106),Z6795,(R u106 Z2176 106),(R u106 Z2176 106)⟩⟩,⟨⟨Z187,Z3327,Z187,Z187⟩,⟨Z1005,Z4218,Z1005,Z1005⟩,⟨(R u29 Z1555 29),Z5252,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u106 Z2283 106),(R Z6975 u24 24),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3536,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1143,Z4447,Z1143,Z1143⟩,⟨Z1800,Z5458,Z1800,Z1800⟩,⟨(R Z2484 u80 80),Z7254,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z557,Z3758,Z557,Z557⟩,⟨Z1333,Z4940,Z1333,Z1333⟩,⟨Z1936,(R Z5982 u24 24),Z1936,Z1936⟩,⟨(R u120 Z2661 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z3008 60),(R Z7652 u24 24),(R u65 Z64 65)⟩,⟨Z907,Z4128,Z907,Z907⟩,⟨Z1451,Z5127,Z1451,Z1451⟩,⟨Z2198,(R Z6825 u24 24),Z2198,Z2198⟩⟩,⟨⟨(R u65 Z239 65),Z3395,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1029,Z4278,Z1029,Z1029⟩,⟨(R (R Z1627 u16 16) u24 24),Z5317,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2319 109),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z473,Z3591,Z473,Z473⟩,⟨Z1180,Z4518,Z1180,Z1180⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R u113 Z2517 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z585,Z3799,Z585,Z585⟩,⟨Z1354,Z4969,Z1354,Z1354⟩,⟨Z1970,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1970,Z1970⟩,⟨(R u62 Z2752 62),(R (R Z7468 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u60 Z3068 60),Z7697,(R u1 Z101 1)⟩,⟨Z934,Z4152,Z934,Z934⟩,⟨(R u29 Z1477 29),Z5194,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z6850,Z2223,Z2223⟩⟩,⟨⟨Z290,Z3451,Z290,Z290⟩,⟨(R u29 Z1057 29),Z4333,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1657 u80 80),Z5354,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7095 u24 24),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u106 Z500 106),Z3639,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u120 Z1234 120),Z4572,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1846,Z5593,Z1846,Z1846⟩,⟨(R u113 Z2550 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3864,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1385,Z5006,Z1385,Z1385⟩,⟨(R u39 Z2003 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2817 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u127 Z3247 127),Z7742,(R u8 Z146 8)⟩,⟨Z980,Z4199,Z980,Z980⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5222,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2249,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u39 Z320 39),Z3495,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1119 u24 24),Z4400,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 Z1749 106),Z5422,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2446,(R Z7136 u64 64),Z2446,Z2446⟩⟩,⟨⟨Z531,Z3684,Z531,Z531⟩,⟨(R u93 Z1287 93),Z4911,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1864,Z5666,Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z696,Z4051,Z696,Z696⟩,⟨Z1409,Z5067,Z1409,Z1409⟩,⟨(R u45 Z2095 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2877 120),Z7553,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z2882 120),(R Z7572 u24 24),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4058,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1414,Z5076,Z1414,Z1414⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨(R u8 Z158 8),(R u127 (R Z3263 u125 125) 127),Z7770,(R u8 Z158 8)⟩,⟨Z986,Z4206,Z986,Z986⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5229,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2260,(R (R Z6939 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3506,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1127,Z4422,Z1127,Z1127⟩,⟨(R u106 Z1755 106),Z5433,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7151 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z542,Z3716,Z542,Z542⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨Z1869,Z5708,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2942 u125 125),(R Z7635 u24 24),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4088,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1430,Z5104,Z1430,Z1430⟩,⟨(R u106 Z2181 106),Z6807,(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨(R Z192 u72 72),Z3339,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1017,Z4232,Z1017,Z1017⟩,⟨(R u93 Z1580 93),Z5263,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),(R (R Z6981 u24 24) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3560,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1148,Z4470,Z1148,Z1148⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z563,Z3763,Z563,Z563⟩,⟨Z1342,Z4952,Z1342,Z1342⟩,⟨Z1948,Z6070,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3043 127),(R Z7662 u24 24),(R u65 Z69 65)⟩,⟨Z923,Z4136,Z923,Z923⟩,⟨(R Z1462 u124 124),Z5138,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2210,Z6833,Z2210,Z2210⟩⟩,⟨⟨Z255,Z3413,Z255,Z255⟩,⟨Z1034,Z4296,Z1034,Z1034⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5329,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2329,(R (R Z7075 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z485 u42 42),Z3614,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1193,Z4532,Z1193,Z1193⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z593,Z3818,Z593,Z593⟩,⟨Z1359,Z4980,Z1359,Z1359⟩,⟨Z1975,(R (R Z6310 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2770,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u60 Z3078 60) u64 64),Z7706,(R u65 Z116 65)⟩,⟨Z957,Z4168,Z957,Z957⟩,⟨(R u93 Z1487 93),Z5199,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,(R Z6868 u64 64),Z2232,Z2232⟩⟩,⟨⟨(R Z295 u72 72),Z3458,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1082 93),Z4349,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5368,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),(R Z7108 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u106 Z505 106),Z3651,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u120 Z1245 120),Z4603,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1851,Z5608,Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3875,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1392,Z5023,Z1392,Z1392⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6522,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u127 Z2831 127),Z7495,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z2886 120),Z7580,(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z4068,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1418,Z5082,Z1418,Z1418⟩,⟨(R u106 Z2165 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩⟩,⟨⟨Z165,(R u120 Z3310 120),Z7797,Z165⟩,⟨Z992,Z4210,Z992,Z992⟩,⟨(R u93 Z1529 93),Z5237,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u106 Z2270 106),(R (R Z6943 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u8 Z354 8),Z3515,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1134,Z4427,Z1134,Z1134⟩,⟨Z1761,Z5443,Z1761,Z1761⟩,⟨Z2469,(R (R Z7191 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z546,Z3724,Z546,Z546⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5720,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2615 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 (R u60 Z2959 60) 62),(R Z7639 u24 24),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4101,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1440,Z5110,Z1440,Z1440⟩,⟨(R u106 Z2185 106),(R Z6818 u24 24),(R u106 Z2185 106),(R u106 Z2185 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3357,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1021,Z4258,Z1021,Z1021⟩,⟨(R u93 Z1590 93),Z5279,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2306 45),(R Z7015 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z455,Z3568,Z455,Z455⟩,⟨(R Z1170 u24 24),Z4494,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z568,Z3769,Z568,Z568⟩,⟨Z1346,Z4956,Z1346,Z1346⟩,⟨Z1957,(R Z6165 u64 64),Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z3055 60),(R (R Z7666 u24 24) u64 64),Z88⟩,⟨Z927,Z4142,Z927,Z927⟩,⟨(R u29 Z1468 29),Z5148,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2214,Z6839,Z2214,Z2214⟩⟩,⟨⟨(R u8 Z262 8),Z3424,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1038,Z4322,Z1038,Z1038⟩,⟨Z1645,Z5341,Z1645,Z1645⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7079 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z491,Z3618,Z491,Z491⟩,⟨Z1198,Z4536,Z1198,Z1198⟩,⟨Z1837,Z5553,Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z600,Z3825,Z600,Z600⟩,⟨Z1369,Z4986,Z1369,Z1369⟩,⟨(R u39 Z1984 39),(R (R Z6322 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2779,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7722 u64 64),(R u65 Z126 65)⟩,⟨Z962,Z4190,Z962,Z962⟩,⟨(R u93 Z1493 93),Z5209,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,Z6893,Z2238,Z2238⟩⟩,⟨⟨Z300,Z3464,Z300,Z300⟩,⟨Z1095,Z4370,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5384,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),(R Z7112 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z518,Z3672,Z518,Z518⟩,⟨(R u29 Z1260 29),Z4904,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1855,Z5620,Z1855,Z1855⟩,⟨Z2574,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3879,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1396,Z5058,Z1396,Z1396⟩,⟨(R u8 Z2048 8),(R Z6719 u24 24),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2870 120),(R (R Z7511 u24 24) u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z2890 120),Z7585,(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z4074,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1422 60),Z5090,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2173 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩⟩,⟨⟨Z181,Z3320,Z7806,Z181⟩,⟨Z999,Z4215,Z999,Z999⟩,⟨(R Z1552 u126 126),Z5247,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2277,(R Z6972 u24 24),Z2277,Z2277⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3530,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1139,Z4434,Z1139,Z1139⟩,⟨(R u39 Z1783 39),Z5449,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2478,(R (R Z7199 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z551,Z3738,Z551,Z551⟩,⟨Z1327,Z4932,Z1327,Z1327⟩,⟨(R Z1920 u103 103),Z5774,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2648 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,(R Z7644 u24 24),(R u1 Z45 1)⟩,⟨Z901,Z4123,Z901,Z901⟩,⟨Z1445,Z5118,Z1445,Z1445⟩,⟨Z2189,(R Z6822 u24 24),Z2189,Z2189⟩⟩,⟨⟨(R u65 Z227 65),Z3392,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z4270,Z1025,Z1025⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5314,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2315 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z465,Z3578,Z465,Z465⟩,⟨Z1175,Z4515,Z1175,Z1175⟩,⟨Z1825,Z5521,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z7343,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z579,Z3793,Z579,Z579⟩,⟨Z1351,Z4966,Z1351,Z1351⟩,⟨Z1963,(R (R Z6234 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u62 Z2742 62),(R (R Z7465 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z3062 60),(R Z7676 u24 24),(R u1 Z92 1)⟩,⟨Z931,Z4147,Z931,Z931⟩,⟨(R u29 Z1473 29),Z5160,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2219,(R Z6847 u64 64),Z2219,Z2219⟩⟩,⟨⟨Z281,Z3434,Z281,Z281⟩,⟨Z1042,Z4328,Z1042,Z1042⟩,⟨Z1654,Z5347,Z1654,Z1654⟩,⟨(R u109 Z2357 109),(R Z7083 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z497,Z3633,Z497,Z497⟩,⟨Z1229,Z4567,Z1229,Z1229⟩,⟨Z1843,Z5588,Z1843,Z1843⟩,⟨(R u49 Z2531 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z611,Z3859,Z611,Z611⟩,⟨Z1382,Z4997,Z1382,Z1382⟩,⟨(R u39 Z1999 39),(R (R Z6338 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2806 39),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3244 127),Z7735,(R u65 Z130 65)⟩,⟨Z970,Z4195,Z970,Z970⟩,⟨(R u29 Z1501 29),Z5213,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2242,Z6907,Z2242,Z2242⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3489,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R Z1116 u24 24),Z4380,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1735,Z5419,Z1735,Z1735⟩,⟨(R u109 Z2421 109),Z7120,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z524,Z3680,Z524,Z524⟩,⟨Z1278,Z4908,Z1278,Z1278⟩,⟨Z1861,Z5657,Z1861,Z1861⟩,⟨(R u49 Z2579 49),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z692 u16 16),Z3923,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1406,Z5062,Z1406,Z1406⟩,⟨(R u120 Z2073 120),Z6737,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2874 120),Z7529,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u113 Z2921 113),Z7612,(R u65 Z32 65)⟩,⟨Z776,Z4080,Z776,Z776⟩,⟨(R u60 Z1426 60),Z5096,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2177 106),Z6799,(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨(R Z188 u72 72),Z3328,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1009,Z4219,Z1009,Z1009⟩,⟨(R u29 Z1556 29),Z5253,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2286,(R Z6976 u24 24),Z2286,Z2286⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3538,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1144,Z4449,Z1144,Z1144⟩,⟨(R Z1812 u103 103),Z5459,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2485 u80 80),(R Z7277 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z559,Z3759,Z559,Z559⟩,⟨Z1335,Z4941,Z1335,Z1335⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R u120 Z2666 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z3009 60),(R Z7653 u24 24),(R u65 Z65 65)⟩,⟨Z908,Z4130,Z908,Z908⟩,⟨Z1453,Z5128,Z1453,Z1453⟩,⟨Z2199,(R Z6826 u24 24),Z2199,Z2199⟩⟩,⟨⟨Z244,Z3397,Z244,Z244⟩,⟨Z1030,Z4280,Z1030,Z1030⟩,⟨(R (R Z1628 u24 24) u64 64),Z5318,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z476,Z3593,Z476,Z476⟩,⟨Z1181,Z4519,Z1181,Z1181⟩,⟨Z1829,Z5527,Z1829,Z1829⟩,⟨(R u113 Z2518 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3800,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1355,Z4970,Z1355,Z1355⟩,⟨Z1971,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1971,Z1971⟩,⟨(R u62 Z2754 62),(R (R Z7469 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z3072 60),Z7699,(R u1 Z102 1)⟩,⟨Z936,Z4154,Z936,Z936⟩,⟨(R (R u29 Z1483 29) u61 61),Z5195,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2224,(R Z6855 u64 64),Z2224,Z2224⟩⟩,⟨⟨Z291,Z3452,Z291,Z291⟩,⟨Z1065,Z4334,Z1065,Z1065⟩,⟨(R Z1658 u80 80),Z5358,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2364 109),Z7096,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u106 Z501 106),Z3641,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u120 Z1236 120),Z4599,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1847,Z5598,Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z615,Z3866,Z615,Z615⟩,⟨Z1388,Z5007,Z1388,Z1388⟩,⟨Z2030,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2030,Z2030⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R u127 (R Z3258 u125 125) 127),Z7748,(R u8 Z147 8)⟩,⟨Z981,Z4200,Z981,Z981⟩,⟨(R u29 Z1505 29),Z5223,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2250 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z340,Z3496,Z340,Z340⟩,⟨(R Z1121 u24 24),Z4401,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1750,Z5425,Z1750,Z1750⟩,⟨(R Z2456 u64 64),Z7137,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z533,Z3686,Z533,Z533⟩,⟨(R u93 Z1292 93),Z4912,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1865,Z5667,Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z714,Z4052,Z714,Z714⟩,⟨Z1410,Z5068,Z1410,Z1410⟩,⟨(R u45 Z2096 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2878 120),Z7562,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43560 ok43560)
