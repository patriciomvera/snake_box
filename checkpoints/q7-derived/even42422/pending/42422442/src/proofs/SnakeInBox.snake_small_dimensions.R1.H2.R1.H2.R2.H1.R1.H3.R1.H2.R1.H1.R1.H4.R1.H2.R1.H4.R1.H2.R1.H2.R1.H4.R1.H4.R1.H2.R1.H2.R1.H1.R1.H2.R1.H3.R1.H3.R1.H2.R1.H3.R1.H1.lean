import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s26341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 8707800041680603316260) (lf 57349)) (node (lf 57727112241189) (lf 1080962874132037656) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 918829989951537198) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 747672307484590088) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 89620666875928) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 7527055294175667142684) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 105561572622400) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 96760244731916) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087519248530) (lf 810742501865848876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447589) (lf 810734799580200990) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 91269867290636) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 963886874261880867) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288719541) (lf 105561572507688) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 882796796832153638) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 936839987327189024) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3391821) (lf 7305739412282139934768) (lf 1597587)) (node (lf 57728185999369) (lf 1080976068271767576) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940561512599404548) (lf 7822284277342989189172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 8781388844198808289288) (lf 7449927751) (lf 7449927751))) (node (node (lf 86871016292486) (lf 734173611149213724) (lf 86871016292486) (lf 86871016292486)) (node (lf 1450033) (lf 7822284264148849655836) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 8855392030659290234956) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 936845484885409804) (lf 1974385) (lf 1974385))) (node (node (lf 963857191810515078) (lf 810743601377476654) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 972862741193359374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974937) (lf 936830091722489876) (lf 974937) (lf 974937))) (node (node (lf 2214846489) (lf 85767141687320) (lf 2214846489) (lf 2214846489)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 8523604047) (lf 1107993270875504708) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 972878680487821344) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 9076861034940148318264) (lf 13221666949)) (node (lf 59926672416781) (lf 131949851967512) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564335815) (lf 963869284760207412) (lf 14564335815) (lf 14564335815)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841))) (node (node (lf 3288440841) (lf 1008913529384468508) (lf 3288440841) (lf 3288440841)) (node (lf 132504104607919) (lf 8855392004271011168284) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948557) (lf 963886876946251860) (lf 16174948557) (lf 16174948557)) (node (lf 7584161841) (lf 1108015258624950284) (lf 7584161841) (lf 7584161841))) (node (node (lf 31338296188949) (lf 98966986276916) (lf 31338296188949) (lf 31338296188949)) (node (lf 135802505339063) (lf 1008893186406088734) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272279) (lf 882790749182656534) (lf 15101272279) (lf 15101272279)) (node (lf 16376496348) (lf 792716001010778134) (lf 16376496348) (lf 16376496348))) (node (node (lf 417827) (lf 94560953106456) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 792708304429219848) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211559) (lf 1071975465952673824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 1062952877965025450) (lf 918820090991149084) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1044953874766020804) (lf 8855392018564662329398) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 13429734148749316948012) (lf 936826793187459084) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 82814444134824463330082835) (lf 1008895937332641822) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 86869874638878) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 882790748243132424) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 1107963581577822222) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 221203) (lf 1080969474624847936) (lf 221203) (lf 221203)) (node (lf 35737953558569) (lf 819754091852234792) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 127553751547936) (lf 1810587) (lf 1810587)) (node (lf 7584096321) (lf 7969822184643240591382) (lf 7584096321) (lf 7584096321))) (node (node (lf 8412526040113556504708) (lf 1008900880973791256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 8855446056262632734764) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 8781289765007005958152) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 7674638258362913259556) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 9076861023945032040484) (lf 1138821)) (node (lf 31338833174537) (lf 100060793061400) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624272048) (lf 1080959575597367342) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241477) (lf 936823494652723208) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 94568939094040) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 783712105525526556) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 8265105220901695832128) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 114354578259980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 918828892922937388) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 819741998834958366) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 118757658394636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975031351) (lf 8781623034677966864398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798358) (lf 117656200593443) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416630964) (lf 117653516173352) (lf 12416630964) (lf 12416630964)) (node (lf 1810645) (lf 1044926383417786406) (lf 1810645) (lf 1810645)) (node (lf 3490065) (lf 1107976775717404704) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 8781478938181588418608) (lf 2483101701)) (node (lf 1400875) (lf 123151745400856) (lf 1400875) (lf 1400875)) (node (lf 13758931077) (lf 8265060178308352278580) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 7674593206973476683784) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719401) (lf 864776898818342940) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 936849882931986444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 107214061289518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508503) (lf 954849988058923038) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 698140415546802196) (lf 1777753) (lf 1777753)) (node (lf 958553) (lf 1107966880112705556) (lf 958553) (lf 958553))) (node (node (lf 6509830175) (lf 1080949679992307736) (lf 6509830175) (lf 6509830175)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1071975468972752984) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 972885277557686304) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 8781695123058330501190) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 6715326497336932417564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564253833) (lf 7896071254737473241142) (lf 14564253833) (lf 14564253833)) (node (lf 16175145191) (lf 8560181037701221892104) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219405) (lf 107212853723164) (lf 5436219405) (lf 5436219405)) (node (lf 131954281685166) (lf 8855446047466539712540) (lf 131954281685166) (lf 131954281685166)) (node (lf 1728595) (lf 1008923972731666518) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 6789077437138304417806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846101) (lf 1008906383028650038) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 864785690750451752) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 1044920335768289302) (lf 761939) (lf 761939)) (node (lf 134156258083004) (lf 936831191234117654) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1466531) (lf 105557411561496) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062288) (lf 972852292208394248) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424553) (lf 1108013059601661984) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 1008892084880736284) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874766020744) (lf 1008906380545622070) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 132507057873101) (lf 81366008102924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 107212987940894) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1044920334828765192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 7674584203072756809742) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 112163272900684) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 1080962874132037672) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 135250333057056) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8781623039076013375510) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 819750793317302296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341855) (lf 8264952088618760306734) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 6789068426640514777096) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 8781442902787499622436) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 8560081975002093977638) (lf 1138823)) (node (lf 26940786647049) (lf 105558351282200) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1107960283042938888) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301985295) (lf 100066497314840) (lf 5301985295) (lf 5301985295)) (node (lf 131404458746023) (lf 8855247889082935050268) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769924) (lf 1008911878103760960) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 130849265942540) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84022336846697872777953286) (lf 954870334929666092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 819742002056183838) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 698139315632504846) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 6789077440436839301140) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 122606218043535) (lf 131952335110256) (lf 122606218043535) (lf 122606218043535)) (node (lf 499755) (lf 1008922871206674472) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 891809493645049904) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 936845484885409824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 7674737348549831868472) (lf 4630618117)) (node (lf 11745452171) (lf 1008922871206674456) (lf 11745452171) (lf 11745452171)) (node (lf 12027736546106338197510) (lf 1008905279020580916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 7305703361494888349704) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940877) (lf 864780749122306076) (lf 5435940877) (lf 5435940877)) (node (lf 62125695672361) (lf 8855355975473992138780) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510223439) (lf 116556688949326) (lf 6510223439) (lf 6510223439)) (node (lf 7584211025) (lf 1107986671322202124) (lf 7584211025) (lf 7584211025))) (node (node (lf 48929945346069) (lf 1080959579020197934) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 86869874950174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 792718756500865044) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 9002758786880050085908) (lf 7852466233) (lf 7852466233))) (node (node (lf 4362346525) (lf 783713199668314136) (lf 4362346525) (lf 4362346525)) (node (lf 855787295240175770) (lf 7896026213243641315372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321697) (lf 1099009161364930670) (lf 6510321697) (lf 6510321697)) (node (lf 3473695) (lf 972886377069330464) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 8781695128555888640080) (lf 4764852231)) (node (lf 130304007577771) (lf 7895918118056491204636) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027366537) (lf 7896125297933001785398) (lf 14027366537) (lf 14027366537)) (node (lf 15906726091) (lf 9076770936559321677832) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436219425) (lf 810737553727979550) (lf 5436219425) (lf 5436219425)) (node (lf 7717969971) (lf 783713199668396062) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 698136016694919176) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 792711602964267022) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48932092846089) (lf 918841539252813888) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 1080958476085461032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 90170355646496) (lf 778323) (lf 778323)) (node (lf 1040481) (lf 1107967979624333334) (lf 1040481) (lf 1040481))) (node (node (lf 88255274414891845003001860) (lf 131948911853592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 1080958476085739564) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 5534662808028219293704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440941) (lf 6494001601647080685604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91276186993368266130636814) (lf 7084324429206577840156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 972858889278226444) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 100066497314856) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 6715398556030482104350) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 85221680726028) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 6789194530728616263694) (lf 2007157) (lf 2007157))) (node (node (lf 85837127537679366701088780) (lf 112163273293900) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362543157) (lf 1008906378532012072) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 882795697320525860) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 747687700647411744) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 1008901980485435416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 9002677715489687502856) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 7674674287159932289060) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8560118003799113007142) (lf 1204363)) (node (lf 57727112224777) (lf 1080969471201902616) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 1080959576537169966) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 13086867480) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 8855256896282189807644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806795) (lf 1008918473160114252) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080995317913796782) (lf 936838887815544844) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 1080958479508570156) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 8265006123018195828766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 747682759824424974) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913385) (lf 792714901499150356) (lf 7986913385) (lf 7986913385))) (node (node (lf 8191210140077751713934) (lf 774704900767711256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 117656200593448) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 1044936279022436408) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 1107982273275625504) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 26941055131685) (lf 1080981565829988376) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027382981) (lf 8265096207105371308084) (lf 14027382981) (lf 14027382981)) (node (lf 16577781959) (lf 8781442887394336833544) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288604687) (lf 89620667285532) (lf 3288604687) (lf 3288604687)) (node (lf 7583703081) (lf 1080949679992717340) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 123153758814286) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 1071971067906097164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957911) (lf 954849990877544478) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 738675561106538518) (lf 53332287332377) (lf 53332287332377)) (node (lf 7047159865) (lf 7969822183543728963604) (lf 7047159865) (lf 7047159865))) (node (node (lf 6510092321) (lf 963857187447488536) (lf 6510092321) (lf 6510092321)) (node (lf 4362575901) (lf 864785691690139692) (lf 4362575901) (lf 4362575901)) (node (lf 6510223393) (lf 675614712372756488) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 1044949469739221024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9003056061838852423768) (lf 9597689991)) (node (lf 130304812884133) (lf 774704900767809564) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143185) (lf 963870381587415094) (lf 15638143185) (lf 15638143185)) (node (lf 1941613) (lf 78067473170444) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090458612383752) (lf 918823944785068062) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 16308953267) (lf 86866653413406) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 738675560167014408) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 972855590743441422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84628054252200188107194376) (lf 963877535526600768) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558581) (lf 95662746484776) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 107762541953056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523620417) (lf 6494001593950499291158) (lf 8523620417) (lf 8523620417))) (node (node (lf 810742502000967812) (lf 918828887084204056) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592303) (lf 954857687458938924) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 6493893499862860808200) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 8560036937906308562980) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 8264916049926136627228) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 954868679756595264) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177901) (lf 972859988789870604) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840614172431630340) (lf 131954482479144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 8264925058224903012382) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 85222217662476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 9076590795872761413646) (lf 16443547861) (lf 16443547861))) (node (node (lf 103364630364308) (lf 131952334995534) (lf 103364630364308) (lf 103364630364308)) (node (lf 35737953443865) (lf 105558351282216) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1044925280483049504) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707295297670) (lf 864790088797028376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 7969669054559328321544) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 7674737337554715590692) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 8781587017975575740452) (lf 155653)) (node (lf 31339370061863) (lf 98964502642712) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305118384) (lf 954858784151945262) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 792708304429383688) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020136461) (lf 107212852920344) (lf 3020136461) (lf 3020136461)) (node (lf 131403519221927) (lf 783712102304301084) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 8265096213702441074752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 101158828113932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087049461892) (lf 878300894926897196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 8264952079822667284510) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 96767425511436) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800663) (lf 8560226076996030562318) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696838159) (lf 1008922875703066708) (lf 34636696838159) (lf 34636696838159)) (node (lf 105565532897460) (lf 112155421147176) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843421) (lf 891803996086911014) (lf 1843421) (lf 1843421)) (node (lf 3408145) (lf 1044926379994693664) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7674674293757002055728) (lf 7158066364012550996100)) (node (lf 89464347826474012186542088) (lf 112158642372632) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11953940565910645915652) (lf 8265006135112823734324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 6494001586253917896712) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 878288799225069596) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189365801) (lf 7896071240443822080028) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364581849158054887438) (lf 954875279644983372) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856946281) (lf 972874282441244684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851410) (lf 819750800632234030) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638441930791) (lf 8265060166213724373022) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1044920335231418382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974905) (lf 972858889278324756) (lf 974905) (lf 974905))) (node (node (lf 35736342749209) (lf 954848888546885656) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548443) (lf 7527055302971760164908) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1044943975603830854) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 1044936275599491104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 9076861041537218084932) (lf 13221798021)) (node (lf 59926403915789) (lf 711654505716105244) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077639) (lf 8855446060660679245876) (lf 15638077639) (lf 15638077639)) (node (lf 7584161893) (lf 8707691939896383438856) (lf 7584161893) (lf 7584161893))) (node (node (lf 5435924489) (lf 1080953531236483100) (lf 5435924489) (lf 5435924489)) (node (lf 132504104607917) (lf 954848891365916700) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 8855446078252865290324) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 666610812324053006) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233365) (lf 864791194952532022) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 1080950780444147742) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 891797948437413910) (lf 15101272277) (lf 15101272277)) (node (lf 16376496316) (lf 828744798566613014) (lf 16376496316) (lf 16376496316))) (node (node (lf 1351843) (lf 95660598951960) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 864785694911365164) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 828737101985054728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 1098997064119549984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 85767141785628) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 972891882010476680) (lf 8855401025763917086774) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13429720636300764741676) (lf 1062927584632881164) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 1080953531370700830) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 7527046288075924013086) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 891797947497889800) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367650955440) (lf 6125057700878335901710) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1286299) (lf 1080971125838446656) (lf 1286299) (lf 1286299)) (node (lf 35737953558553) (lf 864790088797028392) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 130852286480416) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 8560117995003019984918) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1080958476085461016) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 1008900882987483180) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 9076437670186895654920) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 7969786163542802956324) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 6789194543922755797030) (lf 1204357)) (node (lf 57728185999399) (lf 1008906378532012056) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115490054320) (lf 95665967972398) (lf 106115490054320) (lf 106115490054320)) (node (lf 15638241445) (lf 972852292208558088) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 107213926793240) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7084360458003596869660) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 8855401031261475225664) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 118753161641996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 918841537910636588) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 7896026205547059920926) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 127553751547916) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805189939383) (lf 8781695092272004923406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798350) (lf 1080987066810892384) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12886417590) (lf 123151745400872) (lf 12886417590) (lf 12886417590)) (node (lf 1810637) (lf 1071947981182058534) (lf 1810637) (lf 1810637)) (node (lf 3522835) (lf 828759092217905184) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 9076626843361478115376) (lf 4630585349)) (node (lf 3154485291) (lf 131948912164888) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 8855355988668131672116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739465) (lf 783715955829489692) (lf 1006739465) (lf 1006739465)) (node (lf 4362477615) (lf 918820091125661724) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412365) (lf 1008918475173527628) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211049) (lf 972878680487821324) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143619768341) (lf 954870335063883822) (lf 18143619768341) (lf 18143619768341)) (node (lf 30239992635415) (lf 963857187447881758) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 85222083526676) (lf 53332287348821) (lf 53332287348821)) (node (lf 958521) (lf 6493992585651732906004) (lf 958521) (lf 958521))) (node (node (lf 2214830105) (lf 85770362912792) (lf 2214830105) (lf 2214830105)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1071984265065775208) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 1098986069003108384) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 9076861042636729712710) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 7084261378811794538524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15637995657) (lf 8265006136212335362102) (lf 15637995657) (lf 15637995657)) (node (lf 131957033582820) (lf 8560226073697495678984) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288604681) (lf 89620801191966) (lf 3288604681) (lf 3288604681)) (node (lf 131954281685164) (lf 1008892086894460956) (lf 131954281685164) (lf 131954281685164)) (node (lf 5839167571) (lf 1080981566769725526) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 8559964868217642598414) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31338296188937) (lf 1080963977066709046) (lf 31338296188937) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 918828887084204072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1071941933532561430) (lf 761931) (lf 761931)) (node (lf 8523800687) (lf 972859988789952534) (lf 8523800687) (lf 8523800687))) (node (node (lf 1351717) (lf 116553870016536) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 918828890439909420) (lf 12685058205) (lf 12685058205)) (node (lf 123709823844560) (lf 1044909887320064008) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457321) (lf 1108015258624950304) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 1080949679992406044) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 1080963974583681078) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 738671705165299724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004497941) (lf 94568939094056) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 8264916051025648255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 1071941932593037320) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 8560027918612425900046) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 954875284275494988) (lf 1286173) (lf 1286173)) (node (lf 3825655833) (lf 98964502642728) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 135248185573408) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 9076770944255903072278) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952352403462) (lf 864786790262095896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 8855247898978539700270) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 7674512142180183867400) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 9002803831672416895012) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 9076590809066900946982) (lf 1204359)) (node (lf 57727649128485) (lf 954868679756480536) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 963865986225324078) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 6125057697579801018376) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 105564055535640) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 810733703289798684) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697860) (lf 1080969472141819968) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192090799) (lf 135247849324556) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 963864884028997667) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 864777995108745246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 698140415144149006) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 7969669061156398088212) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 855771350710796430) (lf 131954482593904) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 1080980466318344232) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 972874286937866288) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1044931877552914464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 8560181064089500958776) (lf 2483200005)) (node (lf 15772016811) (lf 1080980466318344216) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 1080962874132250676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 7674638242969750470664) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214715401) (lf 878307490923020316) (lf 2214715401) (lf 2214715401)) (node (lf 4362477613) (lf 918820094346887196) (lf 4362477613) (lf 4362477613)) (node (lf 7583965263) (lf 1080981565829988430) (lf 7583965263) (lf 7583965263)) (node (lf 7584210993) (lf 972885277557686284) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143619768329) (lf 95668451393582) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104703966975552176150) (lf 7896161313535881281566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 1044920335634071572) (lf 53332287348761) (lf 53332287348761)) (node (lf 860249) (lf 7969786154746709934100) (lf 860249) (lf 860249))) (node (node (lf 6509830173) (lf 864777994168942616) (lf 6509830173) (lf 6509830173)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 1108016360619688046) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 1044943972181000224) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 8781713142954398154832) (lf 2617434119)) (node (lf 130303739125925) (lf 8264852999531353325596) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143173) (lf 8265060179407863906358) (lf 15638143173) (lf 15638143173)) (node (lf 15906726059) (lf 8781695088973470040072) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244966473235529736) (lf 819744752982736926) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 12282405043) (lf 810734797835272222) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 698139315229851656) (lf 16309215443) (lf 16309215443)) (node (lf 132507191877809) (lf 828740400520101902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84626873552489231146975240) (lf 105564055650368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 94566456066088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 91269867290656) (lf 778315) (lf 778315)) (node (lf 1040449) (lf 6493992586751244533782) (lf 1040449) (lf 1040449))) (node (node (lf 88255274414894044026257412) (lf 8456044568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548445) (lf 94566456344620) (lf 1548445) (lf 1548445)) (node (lf 1892581) (lf 639585916024897544) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 6789149506826970382372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9195012228) (lf 3449251) (lf 9195012228) (lf 9195012228)) (node (lf 91277957880799342247591950) (lf 774704903049543708) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 1044916484389896204) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83417800140907063963435012) (lf 105564055535656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593222676) (lf 783713201815928862) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 81365672558604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 7674638246268285353998) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663781805736280084) (lf 116561319460942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339638497305) (lf 1080963973643681832) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 891802896575283236) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 792723697592205344) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 1080959575597105176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 9076464691784659927048) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 8560118002699601379364) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 8560181054193896308774) (lf 1335435)) (node (lf 31339370061833) (lf 105561572507672) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042086981) (lf 7084369478396991160372) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 123158389325848) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 819740902544556060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806791) (lf 1080976068271784012) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268718) (lf 936839987327189004) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118208171532423) (lf 1080971124496269356) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 8855301933377975222302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 792718756098211854) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913369) (lf 828743699054985236) (lf 7986913369) (lf 7986913369))) (node (node (lf 18144022470681) (lf 783712100156669976) (lf 18144022470681) (lf 18144022470681)) (node (lf 94905178124558540946620442) (lf 1080987063388209192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054863) (lf 1071957876786708536) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 882806686598234144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 8781587028970692018232) (lf 11074084997)) (node (lf 24741897609229) (lf 117656200593432) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253893) (lf 8855392017465150701620) (lf 14564253893) (lf 14564253893)) (node (lf 16577781927) (lf 7305739390291907379208) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436088335) (lf 107212853329948) (lf 5436088335) (lf 5436088335)) (node (lf 7583834161) (lf 85770363322396) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 131949851967566) (lf 7584096337) (lf 7584096337)) (node (lf 7584194641) (lf 1107999865461932044) (lf 7584194641) (lf 7584194641))) (node (node (lf 48929945346057) (lf 918841538447507508) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669491) (lf 8855401012569777553438) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 747682760361295894) (lf 5973385241) (lf 5973385241)) (node (lf 13872483031964266987576) (lf 9003056024455457079316) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 303139) (lf 1008893184392282136) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 7822284272944942678060) (lf 4094074925) (lf 4094074925)) (node (lf 106389051217826615441096736) (lf 74768938270728) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309861) (lf 1071971067906097184) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 9076861052532334362712) (lf 10134560903)) (node (lf 846773498580123812) (lf 810733698323644444) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14564335753) (lf 1008906378532208694) (lf 14564335753) (lf 14564335753)) (node (lf 62129722466349) (lf 738668406630367244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090458612367368) (lf 107212987547678) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 8929043885775664726162) (lf 963857187447570462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 747682759421771784) (lf 64327135158341) (lf 64327135158341)) (node (lf 132506789224625) (lf 1044913185855111182) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 1008901980485435432) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 108862053597216) (lf 1827037) (lf 1827037)) (node (lf 925793) (lf 9076545764274534137878) (lf 925793) (lf 925793))) (node (node (lf 1026919682631049378) (lf 94563234840600) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 6789041405042750504968) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 6789194542823244169252) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 8855211860285916020764) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 963875879145553984) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 1107967979624251404) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840616371656237060) (lf 10939777064) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 99517816152213) (lf 8855220868584682405918) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 10402136076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547829) (lf 7674674275065304383502) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873428) (lf 131954482479182) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543145) (lf 954868679756480552) (lf 4362543145) (lf 4362543145)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 1107975676205760544) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663461) (lf 98961281417240) (lf 26940786663461) (lf 26940786663461)) (node (lf 96716463925156082222497824) (lf 8855301942174068244526) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852630117) (lf 8781325793804024987656) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9002947946860493013028) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 864791188308672536) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304824) (lf 963865983540903982) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 828737101985218568) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167620109) (lf 107212987154456) (lf 5167620109) (lf 5167620109)) (node (lf 105015240155279) (lf 8264925057125391384604) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344237589254090412032012) (lf 8855392024062220468288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 107756703186956) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 819749701120606252) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702859493557) (lf 8855247890182446678046) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 107762541953036) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 8781587005880947834894) (lf 8523800631) (lf 8523800631))) (node (node (lf 86440483642843358226989070) (lf 1008922877850550356) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 105565532897460) (lf 1008918473160097832) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 936839992360697894) (lf 15101304989) (lf 15101304989)) (node (lf 3440913) (lf 1062940778772611104) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3490125) (lf 8560118009296671146032) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 116553870327832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14295867589) (lf 8855301945472603127860) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988618) (lf 89620666974236) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737416622125) (lf 8265006121918684200988) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 8855401037858544992332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211053) (lf 1044931877552914444) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772698647) (lf 8855355976573503766558) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1071941932995690510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815065) (lf 1071938082556870676) (lf 7986815065) (lf 7986815065))) (node (node (lf 53328528793625) (lf 963856087935844376) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1044949473161969744) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1062950674377408544) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8560226107782356140102) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 6346391615862070296604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027382921) (lf 1008905281033994292) (lf 14027382921) (lf 14027382921)) (node (lf 7584161833) (lf 8781478916191355863048) (lf 7584161833) (lf 7584161833))) (node (node (lf 3288604685) (lf 1080971123422527516) (lf 3288604685) (lf 3288604685)) (node (lf 105564995961004) (lf 8855401011470265925660) (lf 105564995961004) (lf 105564995961004)) (node (lf 16175079633) (lf 1008922873220038740) (lf 16175079633) (lf 16175079633)) (node (lf 7583965233) (lf 675618011578810382) (lf 7583965233) (lf 7583965233))) (node (node (lf 31337759285257) (lf 954863187500105782) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 783720896249823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687700) (lf 936833944711200790) (lf 123159866687700) (lf 123159866687700)) (node (lf 16376365244) (lf 882787994900365334) (lf 16376365244) (lf 16376365244))) (node (node (lf 1368227) (lf 98959536488472) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 918828887218683948) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 882780298318807048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 1108004263508508704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025444) (lf 954848888546983964) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1044949476048404616) (lf 963870384271835190) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13429734148748914294828) (lf 1071934784021839884) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 774706002561171486) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 936833943771676680) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085497268139327664) (lf 6493992582353198022670) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302683) (lf 105564056043584) (lf 1302683) (lf 1302683)) (node (lf 4362543159) (lf 954862082686615592) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 134150821412896) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 9076626829067826954262) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 94566456066072) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 1080958477025542188) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 5534689829625983565832) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 8560081973902582349860) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 7674638259462424887334) (lf 1335429)) (node (lf 57727112241161) (lf 100064014286872) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8265096203806836424750) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1044909887320227848) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154370575) (lf 95668450738200) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971431) (lf 7896017197248293535772) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 963875881829974080) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 127550328406028) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447000599) (lf 94568939372588) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 8264961087021922041886) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 130852286480396) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259798) (lf 9076861011850404134926) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86441664369572064459407374) (lf 1080987068958376032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886417588) (lf 131948912164904) (lf 12886417588) (lf 12886417588)) (node (lf 14832738461) (lf 1098969578946330662) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 882802288551657504) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 8560226095687728234544) (lf 1409392645)) (node (lf 11745468587) (lf 8456355864) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 918833288486420532) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8781397851398063046664) (lf 16577798375) (lf 16577798375))) (node (node (lf 2214715405) (lf 878300893853155356) (lf 2214715405) (lf 2214715405)) (node (lf 7583703087) (lf 7896125283639350624284) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 1080976069211586636) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 1044936275599491084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 1008893184392675358) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 738675560972320788) (lf 5973401685) (lf 5973401685)) (node (lf 7852597337) (lf 7674584206371291693076) (lf 7852597337) (lf 7852597337))) (node (node (lf 35736342732825) (lf 86864103194648) (lf 35736342732825) (lf 35736342732825)) (node (lf 1466523) (lf 8855247897879028072492) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1099005862830047336) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1107993268392067104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 8560262142076933308496) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 7526983236581629083676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564335813) (lf 8855301946572114755638) (lf 14564335813) (lf 14564335813)) (node (lf 7449976939) (lf 9076734907762302648328) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436088329) (lf 774708756708950046) (lf 5436088329) (lf 5436088329)) (node (lf 1466419) (lf 1080949680932519964) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1080987064327864416) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107185) (lf 738668406630514702) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48930482233353) (lf 100066497904694) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 94563234840616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 1098963531296833558) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 1044917583901622294) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 117653515862040) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548469) (lf 963864884029276204) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 1062924286097981448) (lf 843877) (lf 843877)) (node (lf 3375405) (lf 1108016358136594464) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 61027123585063) (lf 85770363011100) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 918839882334961728) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 747678904554258444) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 95668450738216) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 8855211861385427648542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 1098963530357309448) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 6494001589552452780046) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143888187405) (lf 1080976073842098252) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953542185) (lf 864791188308672552) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 9076843001849941131286) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 918829986595848216) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 810743598894448686) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 7969660047360073564168) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 9076590807967389319204) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 7305739406784581795878) (lf 1335431)) (node (lf 31338833158153) (lf 963875879145439256) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 6493992579054663139336) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 107215269134360) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010555477762724118670) (lf 7896026204447548293148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062970472298815690) (lf 954875276826361932) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507192058031) (lf 792723697592205324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546404981246148614) (lf 1008900885470511148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 7822284265248361283614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 85221680873486) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 9076473705580984451092) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459926) (lf 711654505045000216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516147) (lf 116556688949288) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 972874284790382640) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 1071953475719790624) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 8707755016679445807160) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 116556688949272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 98964502855732) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 8560081958509419560968) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288457225) (lf 918823944650850332) (lf 3288457225) (lf 3288457225)) (node (lf 7583703085) (lf 963856087936253980) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 117656200593486) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1044949469739221004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31338296188951) (lf 107214061682734) (lf 31338296188951) (lf 31338296188951)) (node (lf 93696104730989123407757334) (lf 8265096195010743402526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 1107970730417373204) (lf 5973401625) (lf 5973401625)) (node (lf 860217) (lf 9002803822876323872788) (lf 860217) (lf 860217))) (node (node (lf 4362346521) (lf 918821190502694936) (lf 4362346521) (lf 4362346521)) (node (lf 4362575925) (lf 819749698637578284) (lf 4362575925) (lf 4362575925)) (node (lf 53332287299617) (lf 639585914816921608) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 1071965570347876384) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 9076861048134287851600) (lf 4764917767)) (node (lf 103915728511141) (lf 8855148809891132719132) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237449) (lf 8855355989767643299894) (lf 14564237449) (lf 14564237449)) (node (lf 16040943787) (lf 9076842994153359736840) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661311385608) (lf 864780749256523806) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 12148170899) (lf 864777994169024542) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 698140414741495816) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 891790796242812942) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252200188107210772) (lf 107215269249088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653868811560468630) (lf 864786790262095912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 96767425511456) (lf 1007711) (lf 1007711)) (node (lf 8523751521) (lf 7674584207470803320854) (lf 8523751521) (lf 8523751521))) (node (node (lf 99517413499013) (lf 783720896249823256) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 6051171642093026263048) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 7305658340891777351716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 7822194192156302082076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921869) (lf 8855355995265201438784) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823917) (lf 1107966880112607244) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980732527781374738436) (lf 123156241842216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740197) (lf 7822203200455068467230) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 85222083428364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 8560081961807954444302) (lf 16443662549) (lf 16443662549))) (node (node (lf 85837127663781805736280076) (lf 117660831105102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825639465) (lf 100064014286888) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 936838892849070116) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 828752495148040224) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 95665967710232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819226783) (lf 819750798149206062) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 675614713043927048) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 8707691955289546227748) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 8560226090190170095654) (lf 1597579)) (node (lf 57728186064937) (lf 112155421147160) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953940565911115702338) (lf 8264961099116549947444) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 10939777048) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 7527136358968959959068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 112158642389068) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436235950) (lf 1071947978161569804) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782210711) (lf 94568939765804) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 864777998329970718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 882790748645785614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913337) (lf 882786895388737556) (lf 7986913337) (lf 7986913337))) (node (node (lf 2214846493) (lf 864776894657298456) (lf 2214846493) (lf 2214846493)) (node (lf 1564861) (lf 123153758814248) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1044942876092203076) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 891813885987192864) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 9076734934150581715000) (lf 13221568645)) (node (lf 26941055082509) (lf 1080987063388209176) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995717) (lf 954862085505450036) (lf 15637995717) (lf 15637995717)) (node (lf 15503777959) (lf 7674674271766769500168) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219407) (lf 963856087935901724) (lf 5436219407) (lf 5436219407)) (node (lf 106114751783085) (lf 7896161312436369653788) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078771788) (lf 8265105231896812109908) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584194609) (lf 1044953867785797644) (lf 7584194609) (lf 7584194609))) (node (node (lf 48932092846103) (lf 1008905283517022260) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 963857190132301854) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 792718756635082774) (lf 6510288921) (lf 6510288921)) (node (lf 1040507) (lf 9076843000750429503508) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 1080950779503951896) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 738665108095467528) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326245) (lf 1107999865461932064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 9076861061328427384936) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 819740897712603164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077577) (lf 100064014483510) (lf 15638077577) (lf 15638077577)) (node (lf 13429734148749317144652) (lf 792711602964119564) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 954870333990141982) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1008893184392364062) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 792718755695558664) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 1062927584633028622) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 237595) (lf 1008911876090257472) (lf 237595) (lf 237595)) (node (lf 31339772813337) (lf 1080959575597105192) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 114359611818016) (lf 1810643) (lf 1810643)) (node (lf 925761) (lf 6789194535126662774806) (lf 925761) (lf 925761))) (node (node (lf 1026915284114751620) (lf 954857684640038936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523358271) (lf 8855401020266358947884) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 7231916400593078714404) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221931) (lf 774704906270769180) (lf 131403519221931) (lf 131403519221931)) (node (lf 59929625501773) (lf 1008911876090347584) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906676909) (lf 90162369658892) (lf 15906676909) (lf 15906676909))) (node (node (lf 810733704834072708) (lf 13087260712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573477) (lf 783713205037154334) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 8254652428) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 7969822180245194080270) (lf 16443416757) (lf 16443416757))) (node (node (lf 120958896808090) (lf 10939777102) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362543129) (lf 1008911876090232872) (lf 4362543129) (lf 4362543129)) (node (lf 6241755165) (lf 1107975678689460260) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 792724797103849504) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174565) (lf 963869282075574296) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 864786794422992942) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 9076473698983914684424) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 7969930278730879074340) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 9076734923155465437220) (lf 1106053)) (node (lf 57727649128487) (lf 918834384642424856) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304816) (lf 1008901980485697582) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443580645) (lf 891787497707929608) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167751181) (lf 10939072536) (lf 5167751181) (lf 5167751181)) (node (lf 131404458762415) (lf 8855220867485170778140) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947084) (lf 954868682575216704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574799) (lf 108856349032460) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 864785697394393132) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 810734802801426462) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 114359611817996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 9076734911060837531662) (lf 7986667575) (lf 7986667575))) (node (node (lf 86441664234464075638292494) (lf 116559172321364) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 105565532897460) (lf 112158642372648) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 972868789379727398) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 1071947978161569824) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 8707691961886615994416) (lf 1409359877)) (node (lf 89464347826477860678565896) (lf 117653516173336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15369609413) (lf 864790092957876276) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 7305658325498614562824) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988614) (lf 774708756574732316) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288719405) (lf 8855301932278463594524) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 963882478899740748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 1071953475719790604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 918829992434565166) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65424767508519) (lf 918821193858514974) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 1098963530759962638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958569) (lf 1098959680723746836) (lf 958569) (lf 958569))) (node (node (lf 4362346527) (lf 1008892084880637976) (lf 4362346527) (lf 4362346527)) (node (lf 1564843) (lf 783720901618548780) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1044953871208480856) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1107986671322202144) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 8560262136579375169606) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 6641539521041959993372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143175) (lf 1080962875072053300) (lf 15638143175) (lf 15638143175)) (node (lf 13282160193960349040680) (lf 9076626821371245559816) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5436088333) (lf 89620667678748) (lf 5436088333) (lf 5436088333)) (node (lf 131953275027628) (lf 963856090620674076) (lf 131953275027628) (lf 131953275027628)) (node (lf 131956429430988) (lf 1080980467258097748) (lf 131956429430988) (lf 131956429430988)) (node (lf 111225344864161882050265136) (lf 6493929531958414721038) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 48929945329673) (lf 963870386754863158) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 810742494416699432) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 972862741730230294) (lf 778333) (lf 778333)) (node (lf 15839494332) (lf 891795194289324054) (lf 15839494332) (lf 15839494332))) (node (node (lf 1400995) (lf 100059182333976) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 7896125292435443646508) (lf 1581245) (lf 1581245)) (node (lf 123709958095056) (lf 936823494652559368) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326247) (lf 1071984262045827104) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 963856087935942684) (lf 1433647) (lf 1433647)) (node (lf 1044953874094915720) (lf 8855446061760190873654) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175177963) (lf 675621309442588684) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 89620801896478) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 7822194193255813709854) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 972862740790706184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 6789140487533087719438) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 107215269642304) (lf 1269907) (lf 1269907)) (node (lf 31339772715033) (lf 1008905279020367912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 135247849324571) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 9076734915458884042774) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 810743593928343576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341871) (lf 7084360467899201519662) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 666607513789169672) (lf 1925315) (lf 1925315)) (node (lf 3473717) (lf 8707655926492527198244) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 7969786164642314584102) (lf 1597573)) (node (lf 31339370061861) (lf 918839882200645656) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 954858786970566702) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1071931485487104008) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 98966985670680) (lf 5301854223) (lf 5301854223)) (node (lf 105015105872015) (lf 8264952078723155656732) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291503) (lf 129749620097036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47832447049751) (lf 107213927071788) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460773) (lf 8855256897381701435422) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881943) (lf 135250333057036) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 675621310113693716) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 105014031999119) (lf 123158389571680) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 8456355880) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 1107976778201088038) (lf 1810589) (lf 1810589)) (node (lf 3195157) (lf 891809487940616224) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 9076861030542101807152) (lf 2483134469)) (node (lf 15772000427) (lf 963886874261880856) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504854511682) (lf 954862082686828596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 6789194527430081380360) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288457229) (lf 819744752848519196) (lf 3288457229) (lf 3288457229)) (node (lf 3288703017) (lf 8265060165114212745244) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1080980466318344270) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913457) (lf 1071957873766367244) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301653) (lf 1008913530592428078) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 1080950779504345118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 747682760227078164) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852597305) (lf 9002749779680795328532) (lf 7852597305) (lf 7852597305))) (node (node (lf 53328528777241) (lf 774706000279355416) (lf 53328528777241) (lf 53328528777241)) (node (lf 1400987) (lf 810742499382820908) (lf 1400987) (lf 1400987)) (node (lf 6510321745) (lf 1108013062084804712) (lf 6510321745) (lf 6510321745)) (node (lf 3440927) (lf 936857579513495584) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 8707908152260916215888) (lf 2617368583)) (node (lf 97318390292645) (lf 711654508266242076) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077637) (lf 864791192469504054) (lf 15638077637) (lf 15638077637)) (node (lf 16040960235) (lf 8781623031379431981064) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 783715955963707422) (lf 5436219401) (lf 5436219401)) (node (lf 3691421747) (lf 774706000279437342) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 85221278056456) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 747675606019473422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48932092911641) (lf 918839888039215168) (lf 48932092911641) (lf 48932092911641)) (node (lf 9076653869361651925142) (lf 1008900880973791272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1107970730551590934) (lf 761883) (lf 761883)) (node (lf 1040497) (lf 1071939182068498454) (lf 1040497) (lf 1040497))) (node (node (lf 88255274378863047984037892) (lf 123151745089560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 1008900880974069804) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 1071931485486940168) (lf 876645) (lf 876645)) (node (lf 3391789) (lf 1108019656671526944) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3252619) (lf 2751668233) (lf 2751668233)) (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 7822338327135587500096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 792714901499052044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801155093) (lf 98966985670696) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 774706005782396958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1107970729612066824) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 8560036925811680657422) (lf 16577880243) (lf 16577880243))) (node (node (lf 85835946946058649289785356) (lf 112161125810252) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35737953542169) (lf 963870381587218472) (lf 35737953542169) (lf 35737953542169)) (node (lf 999920077649821850) (lf 828752501791981604) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3449251) (lf 9076861016248450646038) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 95662746484760) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 819750794927980590) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 8559955857719852957704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 7305739405685070168100) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 7674674288259443916838) (lf 1597575)) (node (lf 57728185999397) (lf 1008911876090232856) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 1008901982499110958) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863536651) (lf 112161125400600) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959783715651750) (lf 8264961085922410414108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472298815684) (lf 963882476215320652) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131957436268774) (lf 828752495148040204) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 84023517546408279848181766) (lf 1008913530458210348) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 7896071241543333707806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 974965) (lf 747678904554356756) (lf 974965) (lf 974965))) (node (node (lf 999903581552459918) (lf 85764591550488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516139) (lf 1008923970718318632) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 972878684984377400) (lf 8523620447) (lf 8523620447)) (node (lf 3375385) (lf 1098975073886666784) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 8781541992974418231352) (lf 4630814725)) (node (lf 1417261) (lf 1008923970718318616) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 7896161325630509187124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 8707655911099364409352) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435940873) (lf 918841536836894748) (lf 5435940873) (lf 5435940873)) (node (lf 4362477609) (lf 1008892084881047580) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 1080987063388209230) (lf 6510223437) (lf 6510223437)) (node (lf 7584194665) (lf 1062963868517138444) (lf 7584194665) (lf 7584194665))) (node (node (lf 48930482233367) (lf 819754099167117364) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957927) (lf 8855392005370522796062) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 85222217744406) (lf 6510288981) (lf 6510288981)) (node (lf 729145) (lf 7674674278363839266836) (lf 729145) (lf 729145))) (node (node (lf 6509830169) (lf 86866653331480) (lf 6509830169) (lf 6509830169)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 6510288929) (lf 666607512983797768) (lf 6510288929) (lf 6510288929)) (node (lf 3195173) (lf 1107994367903711264) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8781695132953935151192) (lf 4765048839)) (node (lf 130304007577765) (lf 711654511487467548) (lf 130304007577765) (lf 130304007577765)) (node (lf 15637979273) (lf 918834387998048310) (lf 15637979273) (lf 15637979273)) (node (lf 1071986469458493610) (lf 9076861008551869251592) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10035389090458612383756) (lf 878307491057238046) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 12282388627) (lf 918821190502776862) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 85221278220296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856689) (lf 936826793187606542) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84628054252200188107210760) (lf 954870336271843392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 918829986595848232) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 101165472088096) (lf 680011) (lf 680011)) (node (lf 8523751489) (lf 9076536757075279380502) (lf 8523751489) (lf 8523751489))) (node (node (lf 125906229502117) (lf 864785690750451736) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 8855392013067104190508) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 6124958618387998687240) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 7674593222366639472676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 7895981168451274506268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 918839885556187200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 82465519747084) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840616371656237074) (lf 123158389325864) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973740181) (lf 7895990176750040891422) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 81372115009548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662517) (lf 8781442890692871716878) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663780156267462668) (lf 123156241842254) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825639449) (lf 918839882200645672) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 972867689868099620) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 936838887815544864) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981061849222) (lf 819754091852234776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 864796144030826654) (lf 7527136368864564609070) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 6789077433839769534472) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 7674728330355460833316) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 9076861025044543668262) (lf 1335443)) (node (lf 57727649128457) (lf 1008918473160097816) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953868503918561476612) (lf 864790089736650804) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 13087260696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 864776895597117468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 8265096220299510841420) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 828759092217905164) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 819742003734659206) (lf 107213927465004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 918821190637289502) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 936833944174329870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974953) (lf 891794094777696276) (lf 974953) (lf 974953))) (node (node (lf 35736342749213) (lf 918820090991050776) (lf 35736342749213) (lf 35736342749213)) (node (lf 1548467) (lf 131949851967528) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1098986071620747332) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 936849882931986464) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 8781695115361749106744) (lf 11074183301)) (node (lf 59926672416805) (lf 123153758814232) (lf 59926672416805) (lf 59926672416805)) (node (lf 13356277897) (lf 8855401024664405458996) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266164902) (lf 7969822176946659196936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214699017) (lf 1008895937198424092) (lf 2214699017) (lf 2214699017)) (node (lf 132503030849709) (lf 8265096193911231774748) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206733) (lf 8855401042256591503444) (lf 15101206733) (lf 15101206733)) (node (lf 7584161873) (lf 1108013059601661964) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143619751945) (lf 1008913530995081268) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 8855446048566051340318) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 828747553654112278) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443613373) (lf 9076861015148939018260) (lf 16443613373) (lf 16443613373))) (node (node (lf 352291) (lf 86869874556952) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 8265006130714777223212) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 747672307484426248) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 1044953867785797664) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 9076870070726705397868) (lf 13355786375)) (node (lf 1062946280693907620) (lf 864776894657396764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15638143113) (lf 8265096208204882935862) (lf 15638143113) (lf 15638143113)) (node (lf 110016382146554406048989228) (lf 828740400519954444) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422740499) (lf 963857187447529502) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579237) (lf 1080950779504033822) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 828747552714588168) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587504) (lf 1071934784021987342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 253979) (lf 1008913531800387648) (lf 253979) (lf 253979)) (node (lf 3825655861) (lf 95665967710248) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 118757658394656) (lf 1810635) (lf 1810635)) (node (lf 794689) (lf 9076590800270807924758) (lf 794689) (lf 794689))) (node (node (lf 1026919682161262724) (lf 963864884028997656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309039) (lf 963864886713696300) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 7305703376888051138596) (lf 3522863) (lf 3522863)))) (node (node (node (lf 909820593553129611) (lf 3506559) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015240155303) (lf 7084333436405832597532) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 1080969471202017344) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307497500845) (lf 91262015504396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954848892909928580) (lf 783720904101576748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 90170355646476) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 8560117990604973473806) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 13087260750) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 1080969471201902632) (lf 3825541145) (lf 3825541145)) (node (lf 15101305045) (lf 828753601303609382) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 828753594659684384) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 1008905279020367896) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 8265060175009817395246) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693605) (lf 738665108095631368) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 8560226089090658467876) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p26341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x401a8d3c7890f59469611983b0a24b449440451a3805614928d0c7371ff9467637f84d909d646728cfc1bd0c5207a2875c63121d546762118ff6a3370444002817f00ea02540548ee8a33300ac2298ff6a32f052c7bb47298e5240128cac81b230a079a8c9c40f0c4a13fc219519189fa1c428c7d0ad102946363939004a317001c009918989da0c2c08151878e3e401a8c2c84f0f89460e2b2848ea3031adc323450f8bca1a7a286c50f0a1a15ba8bfd11510b545f61a39006a2f709ac0f34525881a180426f84228a47148c2b18524a2f31384211431d881a01542829175063a04528bbc7390e5a3fc418590048227103c2198113063b0c7440c51758c4a14142194353909e1df21a8c351074a0d4a8b6c1bd22d945ce0058007023d45c60038120a2df06f410481e7225601c28b6c61f00a607a218ec8690f290c6618e839f063145ae2bf85a70b8542ae03590aaa2d312fc8b05167824e3c6c0a38fa0824f05140a88f228247049c009812286db0db48b38f79042a3e8a8b3c21904423dd21b6ce0d1c0a085c6ff435b86e60d6c1b68a04a2cb0dfc1bd89f8825f45947918fa1025e3d2a8b2d1651e3604f47875165829204c47a1516381c603f2753cea51d421ab475351618afe150c2e1515f8b8a116c2e3515d8b0613142e3515b897e160424b47d390da1f4a8acc22b04e9455e8ab8a19034e26f28abc1a1036a2c6a8aac3f10695454e0718120a2a312cc048868b1e09453625984bb097232628a1c3ef080945060438aae8e2b45048a18e61018a3bca388c7110bbe1c5287dc3ef080d065e0b2855b032d43d687a81ab135206744de50f387da43ea2e5d0f3229917262e5855b0b911fbe43987eea29f1c1c3818a0ca29b45344d3819d137545360d081ab14a5452e8a5914d037206a44d9514da29626ec0d38a16a29706840db81b51631065e051819682fb058c0be50f1a1e245260dc81b7036626728a3c5a90b8545168a281b5034e06c44ca5145a28a26740ce89b2a28b06840d58a4aa28702e40568ea0a28302ec06380d11cb944fe17b80fc864f0c9c0f4513d87da100289dc6292273103c2185137881e015c219513585a60ec2899c31b071944c605d8ddea25f010407f512d838a18dc2f7512b8d3a1de2894c3a30add449e31b805d03e9449643b877aa247191c0f391218d3a216a418d1151061447e40988750ef1447600980190141446e1168294907721cc41d51198c56192a438c37d06d631323b7c76f10e1445e2068420885f103c217511590ea204a889d113222a3e0c0fd8f78a22b084c1038f70a2273dcc7c982011ef9073e0dd81cea22302fc06680cb1d413c4609f813302963c42887d10f19aa04ac669510f827e04cc694510d881a17dc210510b84a20ec2884d109019202bc76b51099cb202f474451078dfa1d12882c0e301fd121623585750909440e25b81a901ad44062c38425092143fe0af83e10212062287ec15f07ca02640c546f98df21bd42f7419582ca065287dc22d057a0a6a87cc59f02be0684085818721ef141c42187aea1eb26a40d08a54a1e706dc0d981a9132943c687889a70362285a878c1ab036a2a92877c58b0e8d04163a287470dd618342f741018202002c082440b838600ec30a830903bd1026205839d08111da600287690ecd10de0348436a1230af4848479b90e61e6a21bc4130a3618e421b50ed8bf2073a875c1c5068607da874c4ed0a89439e0e2863103e94396303864aa1c718e4870c6eb068e1c4a86fc2d907614376169834ca1b7038c09250d985fa0c3c1d84d259a4a15ba407c84f101d435e36d82c88f6f21dc3db50d586b22712863c0e507611ef601f831102051db63b687bc80ff05a403f427f84fe09e41d847aba18e1eaa869c7710f6143463278696a19f18ec0fb50cd81ce047a865c0e3023d432625f85c2a0d3161483450c790f62142862c22d0535430e31c90c1882610da85fc4130c7a10da853c163214d07e60e2863d03f142f61e28406a177160425f8490a1730f1c20350a582c64292414c87b105142de406879190d21e4285ad0a90cb921964378864a16719dc3408be08fd7160424847758eea1faa858c583215f0f343a350ad90ee2022855c63d03ed42a6432886f101520fe43d883e905b1e2442947718ee220b23e7c8790f9d210e3b788408fe3210c42b87f0a133058c84c50a78b1a42961e2817ca147203c42787baa1430f0c845506b8b1a41aa84fc7e510e61e8a84cc58f21314276404887710b9426e0b28169014142661e9817ca12f08b414b50958bbe179434b50938c661c3a435c77110d542461e18400a11f0eac14f508d838e07241d8508b845a0982844c3d10d021d22843c061014142163b8878701ad1e863ff878990f21e823b9c7730f11420e1c38f8a8fc721e43f15081882a105c2b7507f859e0bba83ec52d099613a283dc4cb0a0d21661698803845a0f241d847778eee20fc283469d90ea1efa053c099014d1a6e34d85dd0d39029e3458ede814b029400880a68fbf1dd440147658eea1f7a2e8c76510b2174243ec87d0fb721b43ed47d790f61f5a83cc0e3004541de0b28196a0eb016405050738ffa41c643d87aaa0df21fc3d9c8570f6541b61e08400a0d7058c834c3cf02f91e9e3b987a6a0cf0574041817520cb035c831c7a110f21e0a0bdc16302f5) (q (ReplayFast.packedGroup 6 0x13b4802442181be1c9c80286eb061647541c681010c1a0ffc2c7874681273d547fc80df06823f5c10391c3200e10842f885f50bee024c8028ff71ffa13c437591770dfd10867fc80df040e020430e840f10321fec3e3919f021a1c621a0d0eb01be1fcc7f88115230d0cee164880305950cde1f888588523215c3fc411180ba07148938637051a0a44088431d85ba040a182c8530b75020606f808105171ccc7fe411580ba218a040c08101be1fcc7f88729200e04548c641f78ff61f1a08ad0eb007213b418586eb231204048ea8021003e0f4c2c785d30baa0412089c20b237d04460fb8095866e0ec2049d0eb01be17dc8b7408181be1ccc8d08ffd02263f5c79680df1ff228247aa918d21d6037c30e84551fee00d404982071fc202041968861200d020687584551fee00d406e81bd01be1874207831d200e045419d8341010207ac3e087c70f8621dc3fd88690ece20743ca80050862044403a817f012a41d47744081a1d606f41338081200609bc77480f380b2433a040c0df21d611547fb80dd063a401c01a85f70c3a103c6ba863301020e341ff83b10caa0a2c89c881510ee2024210919d1eee1834800408181be037418e90070c6600d42fb861d081e35d416e8305076219541459139102a21dc40487670f1e108400280f301023a62145c26701be17dc87586990d9a40047bb8421100e21d43b18793000a466c04b828a9eef120474c411581be18747bb91910229024e87584551fee00d406e80df0c3a470c803809310c33ddc08a831f2321024e8e1900721d6037c22a8ff70bee1874207916d138e024c3e08647230221dc80088090c1a46741c0875d1391206606f861d10c220623f3c1bd0fcd28267fe851581be448406f8515141144861a39186941343ac409c05b23cd1f9e13586af22451efe89086468e3310cc40d884f10be1b043234093837a037c30e840f21d6217442d887710ea1d9c3c987bf1026001408881eb0862024c133919b051701647744113a342037c875805d10c6401c8ef90eb234201744319007038a3cb406f8ff90c3a35d438c900508aa3fdc5048f5501ba1414089831d063e07c41c4838b07820be41f683b11eee0a2c3f34a0981be43ac02e8863200e1c6480281c51ff235d41a181f103ee0e241c5863707820be41f6900307620a2c77484a1145a1c1450451e7824a002c03951e58e723ff2867c0730012028a1a4c1c50692433a8bfd17f0c8d478e3b488149033206432351e1868a0e2a8efc7251ff947660e281f703ea0cdc13f4863838a218a8e9c853107321e441c5179881a17dc8bc47a18f420fea8e6d1991ff945f6207917ca17f01ac85f51cb837a09bc0f34423881a108a8e0c6ab0c8d07a60de81e8a37f06f430f91d88a2b14548c351b18ca646fa8cac1bd22ea09bc8ca51a181be1cd47f851998e66037a855c1c52155465e013814700e145f62808432a2f706f48bd48418ab221044398846a1570d0c8554fff80ca430270dc3c1080d218e31d91b090331b0406f47f38e6a037a394c71f01bd146689280708a2f146428b432790ee218a120c2410bfa12048e6411790f61fcc1cd40df81be045c02f8e1b00ca470208bc0df008a3ffc7fc840f064e43ac02d805d00b23d547eb8ee90c52117c7fe85010866206443487951eee060409b8113022e037418f87291e5903e606e813109c200d407c516f88aa3fda895c5dd0c951ca61c4830b0e5143ae7bb91d31c3504562078433103221a43ca881510ee1e3c06e8113022a067418f80f305ba0e224fec6eb0e191df61e9817a864f27f47fc8e1b236e3fc402290eb00ce01847eb8ee92332465c3148209081e45bc038826704d209bc3bf877d1fc2400c3fd884f0da218ac40e87c508660c9c8cf84fd200e0c7c34c85e50e2543ae8cc8ff1008a3d5489590eb1fad44ae09c912aa2eb18842509138a2570824038912b01e943ae03191c081eb0c948cf40df9ffe472c70d844b2396386c7ff8ff9081e27f422f80731ffa115c005802500723fdc7968e9909c2037c87580f51fae015c314917508663f8440a88771012107c21184810be2400436b864b0c5a46a206fd1cb1c363ffc4fe807300723cb422b8ff708be3ff47aa813101bd45d674c80c51eed27f68d08ff0939b071485544fb807201ca27bc4f70aba13ea3f3c1811dd10bc62d485c684473cb40958f7681eb13f427f917d0249037e7fe91cb1c363fe42078f5500aa140406f81bd0c5210cc40a887710121d9c3c78073004a00e47968e9901ba138400280f50102107a06fcff91ffa3d5428080551ffe472c1ab840f1fae071431881f7063e0d14803852322ea273440c82230e3621a43e590050f2a21b408a87e701be03741788f2d061627f28eec5d50d31476e316864aa343117c8d051d9864a07a28ebc515068e048a8eac30b09da1bfa8e9c0bf1d31474617c827b0761473e18182f707610c9e0de8326a39b193432f51cb9d3202fc7bb51c98502439a8e3c5e10bc6008a8e2c2670145470e207832d22ea467c8c2d1851035470677480b31eed145e28b856ea37f09ec1288079046946f636b864aa37715942e3510b8d061cfc88551b9838a07da8dbd1a11fe146d6302864a864f189c19351b38c9e1a0a8d8c34503ed46be206802b084546b6364862b0d3146ae36490d0a33b1bac8ce51a98e42) (ReplayFast.packedGroup 6 0x41828c8c60b21f941e60309078a31f18a40f3518d89da1ef2292c7d904e9146628c852490f7139443d50d9801201e486c81de8f8f1dc43e3432582720c92149c0630525462e2f286fea3130b740805187804e407a8c2d18f0e5144ee01f913a863b180c18e51818b5641da8bfc60b22310b6e1d886ed05b5185e30b8043083d45f600381dca2f700fc30a831103bd45de2fc9060a2eb185c021842aa2df17942ea86fea2db0a04163516b90ba1aac42750ed8c361ab424d90eca27f188c8bd513b8c160c1c0ef4fcb8c06445a430c60310c1195e23686569d830b4c1a74e578b061d1a089cec10226395c05f8fcaa24f095418081d8a24718f40fa5121849e0ec286bc28507fa435a192c325138d442e1e58178a1fb00ec0ee50eda2fe44e2830c02f047a073a82fc83b0fcd417630a81dea0b70b4c1f8834ea0970f2484550438c160772820c7b710ba191a173c0370c06407c173902f90221db40e8501f89c2108a79fc03b219d3c3610988228227044c76048238c06073c85184228227044c81780c51f95107e8dc81f503be0cdc0ee440f8c2e077a089c8231e1a103c80f886d20be107c8258793102a42b40898f3f2082117422d845120ba416c2109042a0ab185c0ee5041904643b220fc82321f9103e820905b02263cfc4118f0d20c2417422b9043006a138422e844b20aa412c3ca8815215a107c23d8ec0805b037403b802d081d43f622290ec881f103c8f190e2a0c3448c820c8231e1a1154224845b08be410c825905520ba1e5440a90ad10963b02804c03b03b1001601a840d01ba001407c4113a012416c08984492095044e01c8f6f0226407a7b7c05d00e5044e804905b08be417422d905510463c34028861d093a44e440e81f709f6016c7b781132082462c3939060a19f016c03950099f96402482a873308ba4172804c82301763c32411c82320863b04228910b20a9208e02c8073219e407c41180590012009401d803920123cfc301820120ba117c225845d20b6412c82a84e10846201c88a87290936028c144905ea19f016414090ce9047208c87e8455208543f6411844908be116c825905d20aa187487e4823a0b6448479f912320ba0d0480f8457208600d42708809001200ec804860300b2112c21188232095448e399905aa243016427d48239046201a885c0c71f9543f676086bf10b10c7601b842303a2136418e50ed9e1a415405d8fca892f187c10681e68927124c2af849694131a744118767003228227f8c0351fe1208e31480570d3a47140f342938526208a42cc859109543ae1f9834ea1c701548be509185a60c4a844c63b03e941a611985eea0cf06042828b2aa00f463c3c9500589e210aa424c6331091400e2b184f4a00318ac8d54ffd88f244327fcc84501013fde36891189fe3138420f4fe1866e0e2a7ebc05b22a53dde19c81249eab0c2c2794f2d87da1012774c63521813a6639b8fda9aeb1afc427448f8b02123a504c31f0249212e018884a90f7180421148799fc6140c7f64877878a05ea43ac62d13f921ce018861d109621be8c7843290db017441248699ae615ba430c47b222d21164228ecd016239f242cd09d109d215e30e9138809f013c134861f03cd213e2fb8646909b46143b3484b88f64432424d0950e19211e2d49076908b02ec0638e5a906b16042e348258506208e31b81f4800b1e4400248218c1a442a40dc3bf20cd024e30f8092903318848ca480980b201ca120c6a90481201630291bc81eb015c07a40e581ca44fa0ddc1bb21d9049e0a58126890b12ac242417382ba05ca0c2c15f0309062e0af818a83a706ec0e941d1837607420bac15d02e905de0ae817682df05740b7417182ba05c220ec40d0839107e206841e831b057c0c6418982be06220c3c15f030d07ae0de81ea8867103c21941e7837a079a3a6c73d0e99038640280e08f5320143d447fb90ae20923bfc7fb0efd1fe6427881a8fef21b441147cb90da1f2a3c3c86d0f0d1f9643987e48f9321cc3e4476b90f21daa3fac87910411f0e43d87c28fe721bc41a476390ea1d8a2acc84d0ab11f9e42385588f8f21242ac47c3908a15621cdc7f907351e2e3fb839a8ed71fd41cd40e18f160382002c76b00091d8e3b180048f2b18a402b849d22711e4e02891748f1f14fc8b5476780ae467a394c05722751c662d190fc8cab0fb4848451b82c641a211ac1c7046907d60e281f483e707140f9446f882a11ba0bcc16302f107860e181e083bf070c0ef41db8386076a0eec1c303b907c60e281f08857104421542db83920b6a26bc41709ad07660e181d8833305940cc419382ca064a1a4c067069114560e391b08683018c8e441f980d607e2145c58b2111037e1d583a70699020606f8ff90102015c1a08fd684470e241e0838a81bf43ac06f84491ff9037e11180df0e721c943968ff1200e401428d90e28447037c1118ff121d63d5414580551ff211248f2443180ba071414081f48517088c218425f84be0e841324223844643ac1458ffd1eaa01542248ff8844743ac14582231ff90a2e875828b022a46a2145cf551fae0a2c8e642918ab20e6c148884a8517014c1454431851646da210c03522f10a2e875822388920202049c2070fcd020606f828b0fe63fc428a80811eaa088c8cc8ffd01263f843f98ff10e52401c06f87270842))) (q (q (ReplayFast.packedGroup 6 0x347a899cd2d1b2705942b0856722be058c2e5431b805a001c11e831b059134b62b3856b020e147c2b084f51ab6357c6ac92931a550c6e0168039007600f408383a30ace0ea42b083ad071a0e2c18d86fd03de0d548af86390c5a1c2c2a28d2d252936461d183ad226600340079243071900b601680729a330e8c2b086830c1a1d12681c16702d2179c2f48022805b159c404802d00ba340c2b08d1908be170c68fcd1f250649ca68ccd911a3634c405d8d23040234626c8c0811a2e02ec6a84d739b4e08046c34d319aa608046b04d1b9b0a08046d24d03a43e02e2016c451020e159c2b0856b00e6116c22e8445008a016402e851f1eaa13d494a8d2d243e00b46ce8d331b464a4c6d3402d837a187c1038d1b1a06364c6c8802d1a6134b62b5856109ea159c083851f1a5a4a5c6b992931aee08046d34d739b4608046b952979ae208046ce4d2d9a660804696521f84ae487a94ac56b0ac213d42b381070a3e361c6c18d811a5e4a4e28084e1026228ba948c5610e8d4a3e030909aa24b44948cb528d8ac20e8c3a3528b853e0b1a944c16702d207140358022a50f18bc3254d078502341a942d2851626066c5085285835a067c4db527f80ca028292dc5a50315341e0b4816500c602a2682d25b1a0a1b64683928524fe335a942cd050db215842b385c72507058c0b285caa503451466b527f80b2426a683d27d1a0e02fc6ae527d8186033467d527999ca335c0638ccea1472df43a98b9c9a0b496c8518d04a4eb043c3848d4e9a0b0ebc1d4823d00c60a5c682525ba4b61b6405c525ba4b6347e6838d5d015a347a92dd25b24e734540588cfaa4b702ec0638cf0a4b301ac89151798ffe0fea88fd11f22f202ac0588ce4a2f3333c05b8d06a23f334467880c31a3d428e36680b8a0c3159c2b085c69a0b05940524cf588ee1f0a0c0c18119ad337639a8cde819704ec280911e817333d411e80b91a0602fc0568cdd00b2346a05cc0cb018a02e4667805919e133d611e8d5519f602bc0608d1500b2335a11ed25924e6114411e4acf806e180c8519060939704240418cf8847b496492d927d007645e411e80c519fd08f692c927d07460ebc01d825b24fe45e4567803924b6272c11e8cf4939745e493f83a3075e496493e803b04b600e4939925b02c649d468285610ad6116c27a8d09028613844e54acf82c60594567819d14b149d611e9274a2f3496493e8039004a49e4939925b250233ec6ac8d2b22ee1eec407917908b6357a940c03b1aa149fe92c927d007649e492d821319fe3544062925aa4fb01cc92c527b810a023c6785279a4f2342c92d909b015e348a93cd27308ba4962851d0a3222d49de8bb90418bf241028d6c64f235949ce93b925b213649cc05e8cf0a4e749cc93bcd0724b603146ae527582da2962939c0c924b549c60b38163007e0c1c07e526f8c62192a936c71f19dd499e3079266a4b3496484d925b016a03046785259a4b64964667526ba1363342934c057012545de1099176a4cf12348d95265809610ca896c64f22593d560b381630ac215ac07f8f5501f9498e29090c0a4b7340c6aa909b24b5144e0b381650a260482930c1d504b5497e104815100e1497647580831149471e0b38169238d496e0568d1aa4b3426c0578cd0a4af05b46b0486790ce203c88b5255a4aa010c01e8cd8a4ab338401d8d70921302144845253842641040dd525192160214454524f8216061a883c589079a441a91cc1b92471493618481da8ce702240ba46698cd219cc2f7524b895615d40448175236e491a924c1c7038a0a5208dc5772391046608c811b0045491e2ba9206a48b19c433385eea4871bdc37d85eea4830abc03780daa47f0fcc2d5811d032948f62ef85d30dfd15a62bb81b3247509362b485650a4109261268391049148ee1df808302e948e60d981a9149548de0d988b0a3671b2c8d952358ca211ba919c4cb0a5e13a23bec58f0ef948362c783d30e8911ce2c7920c853b155c23984e685330a741d38298a463132c3e1522f8b0a171a06fc0df052d48b63488274a45718ec0f952298cb2489e1e38746a44b018c0f852238de21d12910c3bb039a0dd4179521f8c2207723b2c2750eca129290ec7450e8e462e306918b0d05486e1e08404a0df1d34837818ca433045c3e682468fbb1f7413a52178c22076a3eec7b30fb920be2bf882e85db0e641765215878a10120bbc7d50f4e05da909c3ed24230b04203520f8a6e13a2906c3d30e8d482e12582ef0fca1f42904c39505dd481e2358486a40b132c2968506a407169c2e3520183da4552335c6750cd617ba8f5c3d123d547fe2b28494a3fb160c3a2448388d6120a8fdc7ef0f5d47e631b81f2a3ef07fc80851f58b4e171241ec7a9107947ce13091f184b647be30881dea3870f0c15e91c2a3db11ac25251eb8b0647a633c8746a3cf1c1419851e5a1a612928f1c3eb080d477e319870ca39b196424351c981d605ca8e2c553090d470e1f68406a37f161443b482f8b4e20ba8dec0f102ed20be29f85c48ecb1d9441751b78fee1e928d8c61503b546ae53589d103362b7a8d4c46f0add46863c48798a0db0fac1c0906ca33f00fc0ec519d8c16076a852c5852149466e2c2817ca207021c04682a70316440c8ccc7870f6146561f88095053d447e024862900e2447c21950618c06) (ReplayFast.packedGroup 6 0x487c12b803f249a009402181db05ba00140238ce919ce1cb46764047808e01346998d0b1b5a36740a384e10c02461c406879124ae03ea026c20d1a0234bc6c68d812346051c270880d0f2203ec0b68d52808f369c1068d86800b4a341a4861104ae076c16e8421249a124490f8043007e13dc00381cb054200b42b3856b0252341c4318521009a01dc0028d211a22349c68e8047234501de6a48d470e4a353a002c00501563422002c0050a0636bc6d08d350bee461c023d0b701f100160ad816302ca00140df81c1122622f446f8989077e060c39e9218800b011c69a80051a1d011e02387251a65011e00287251a1500160238077000a36743968d9e809b159c2b58521004a49546738cd3199e33546688cef081a03e427080dd00ee0134281878d13021d8a1a4c02d18060d24016879310e7341c6684793805a16d666780ad19ad0d260168c030b6a1e4c03183488f2700b460185b511c20d2667c80ab1a1504a60b385670ad605940338349068642ac28e81288b6b08640168c030b6a001c67f80ab11c2345a2dac491043200b460184210b6a10440e2816702d2008c0318cf9015633fa2dacc030ace15ac233806b0c7a42ac4319262884300b421087930b6a34a23c9ccdf11ae33a2210c02d0922072c308921f04ae00fc01281db05ba1e4c92a8cdf19a6333c6748ce702921084270880d0f2203ec0b68cd68f271e4c11087331b2d1e4e6d387371b311246016856d0ac21e4c4398d1b0c22487c12b80430922344c4e68d071a7127364e68ce919b6082c66f4d398f2600b488f4d1b90e600b44d18d1b19be235c2e18ce89a3700b443989a31a36170c6944d1b805a21cc4d185c30b69268e68d8cd919b607f466f48738f2600b44d188730c0a1b5c325863124f249f469c48739806341c4398ce519ae02ec668487399f234f405d88729a8331fc3a98cba9a7b020410c8da49a77362c0ff8d7a9a7302040ff8d849a471d4465d4d138dae44ac68f4c039a26300c6744cf99a46086468b4793805a1e4c66b87931a72184412b8cf908b249346b087271ac933e622c8d57044235824e6c9cd19f134e63c9845910e5346e68d8215041235b268dcd7f03fe35ba439cd51043235823c9c7931a3621cc0318cf090e7346c3c9845911c221cc69c82190166348a69cc0b31a2d34a66cc82191add16d611085b499e302cc05f8cf090e71b644394d1b8f26116436c8d1310e7095c16589a310e5344e6898d8903fe35e2689c20d043235b267ccd99041a35fa4d1c2570c220e8c2b0924d0e891e4e22684590db200b40b381630ac215ac0b28ce919c21e4c66d820b0402337c66c8611243e095c938924d000e076c1658cd309f233b4667838102da139408f910f13451e4e22c802d19d21b6468988d719b2337c3c9806319f11e4e2268ce1006e1104671816702ca2384412886319a233ac6778793094220548568fcb08e2131c2a0812120ce3352689c6d9005a095c8b68cf9999e02b46684c0399b6080466c49cd844208246c448d7842e088466c45b599d208546bc402d8b6a00b446b48e182d20594140809e805b0ea41d1802d0809235e0b18165228921ce1d483a3080921a60b181650861170e31888048b6b170c2da8d530c6220142da8d5300ba08f22dac02d1aae080c0fe85b48b8700b46ab8d61042e08742dacd511a5a3552218c43111ae06c44514431833a069c459431b917e0674470402d875e0ea42b0856b005a0c6c218805900ba017c02d82951a7634f46898d43040e07ec1348d491a72400489d840b1a96115c6948d4d09f212846a084e5180510c611e831b805a059c0b28d2d1ab210c469c805b0242047c1a383431afa35b467f85b5063635e42e1808110d2144c3928d7690d313f42b685670ac215ac434851d00ae11544398d708b87159c2b5844508b614722dac6d70e3e35e2218cd5902c6159c2b081650b6a10c436c85c70b9516d601683af02c60ea40b2805900ba017c02d8d131a76350c1008d492002352c14f826f09422bcc4f7819b150510c66ac802d02c6159c2b58165063610c44e68cf9068e16d428e85410b9516d60168d59063610c44e68cf906860d1c69685131ae635141008d0b1ae615b40b185670ac20594222843f0922170c68d929708f616d45578b230336287a6a2cd890e4a363a67cc5670ad635241008d3b10c6149c2248520939b059c2b3856b02ca047c6a482011a76218c4e685268863059c0b281211a9233e41008d3b086207c41408d448863357c2188d449abf05a40b281ef013e35160568d128637059c0b2860523b60c6c0908cf908ba031c6a24d599a5a00b40b381651a6e016c090811f068e0d0c6a8831b1a6134b601d921e8637159c2b5844b08be1472016cd93005a0c6c3278039007a34b4682856d0ac2124467d8d591aba418423d8d630d623466654875119590c6e016831b1a0a15b401e85610072364c69684911a3134b622d84451a59347e36b86050d050c6e0168007047a00e401d803d0ace158418d8d5f0586470c8af81f52506354468f845f1a61357e01c803b1b21347e6958d590ac215ac27a8d2d1abe111427081311aba28cc25d8a30863700b401c803b007a001c68f8d050635347e2b3856102d205948e1915f013e347c222844b22463fe49418d309a3f05940b4809f0ac2159c8af913308b6)) (q (ReplayFast.packedGroup 6 0xc5418b803f03b9262e4c5898d0bdd33ae16a802299cf1c641f287dc865709c4195818499cb16340bd4ce3856e0acc5a74ce1a11a41a41d84cdd85560acc5d24cd587b2335266dcecd1db608641008dd311be3b3a66cd1091d023e440588ed099ab0f5c5f84cd381863a02667c08d0315327e55f816d193d2fbe5f78c07011e2be25f9cb8502da29a25f7c08d01222cb2578c19520ee0184051498980e611924c0d07307f5244e1e482f52241238615b82ab16b5237e02e81f091af023c2d1818a917b0aec1598be090f70bd41d84873856e0aec5cd4863895e481a32bc22f0cad21861f983b090470f641eb8c17066e31a240cc2d321d5201625787928f7f08b412e4793810e49023c6c6930d2a17ba3b1c16921b11c961f291028843162c210429d8a960a7234cc3bf249519ce024925e8c8715cc9074627806e3c32307c04b227118162559246823706bc08d45f58b3e493a2f8c3bd239116ce01788608ab300dc4114161806a407a073c0e71eed03860b080e08a3b0efc1a44513806e3f2a288c057231d125e30a924c891b00d443d404f840e013a244c3ef108d01063098040887b010c82a4433878e395a210c48d091244a43a342ed85da09121a4c57d0ce50cd62be87a10ce50cce2c084c30b810c761db82b307f50ba62bd923a82db15f40b642a5a1ee062212cc18b233203620dfc59f021606220ddc46b0af215620c0c68121dd05b6042817482b70f5c152822b07f60e6c190827081bb0cd41ca833280cb012424b40538c2209640ee404da15a1edc18e404180824012022c0370c06108a019ccf119f602ac68a4025809a33a494680b9004a1b34675861b0d4200140c087330e6a1c9c38f8ce719be33b4677860d249a1bac66c91d50bf2334c323803310ba42b43db81d105ba1bfc26c84eb08463382012c04d19d2014c2e98619004a17e42fa864319b233b40c0924d19b90096032804d19d2009467180530bc2001402280dd19ca06fc675863324d9011602286190f82205442e91390866191c0ad8ceb09421a2c66881e700c6336a012c053004a02e40328ce30376186400280dd0f82205489c843302b6426c67584a119a1056e31b863319b633bc383876681bb014c2ee85d3009a33a494690ad0f6e05b40ad8682804b33940328ce3017206ec02991c701ba00920ddc05700a221cc66d40dd82d2059424d849d19d603746684025804a019467180530bba174c30c804d19d24a3489c8815215a1edc0ad868308e244342148ce0825342b488640dd851202a2032c05301ba18d467583a90c7233bc31e8cdb075e0eb4032806919a20a7c66a835504de0cb45f98bf50d0e2fba06ec0530c7233bc0268ce901ba144c3928ce681bb014c31a83a90c7233bc31e83ad19aa0d549358cdb065a33ac1d783a902ca022c137829f0251014e0dd805301b906fe356861b0c8e216c34e8007008a43b4671928900ca336c8e58cd081bb01346748ceb0c363394356800501ba338442c8cce81bb0ba40268ce919d6186c67286ad01ba06060268ce901720014946825702b6410466c40dd99ca33ac0b1843b19c6126c5e88ab90106333a029c04d19d206ec675861b01720014946805304ae056c66c87b70bf221748e04053837633ac17480530ff2217c0df405385d24a340dd8ceb01ba01346748181215a05b434185e50c36059439a871f19be33bc8eb870d0e1e335427e8511068a014c2198ce282db12340b642e999ce01343998ce883030134674818110ba06fe0268ce90c360014355884f089a338206ec04d19d2186c002928d0be2183c308860d19c23364676916b006e03746698163215a1edc21181d109b246220ddd0d12519060e3df81e683031ccc673416d99c211c48868031199d056e0268ce901720014946823704ae333c66c802f03750136026900125190136026862d251a201405c404d82da33ac0ad8cdb009a338c94680b90dae159c1d483ad0ad605a40b28cef030202840308cd506aa149c196850518c61a1c632418182b601349478cef19b6338c2b383a9075a15ac66a83550a4e0cb42828c5882db33ac0268ce302b6336c02b8005103233420add28d0b8602e2026c443009904a60c08af0809b4a346728129009a334424f900119d504a667280050ace15842238ce70b8216cc5c5405380a601546c140f9821234da06ec87b05d240ba03bc0370c06073a026c0652135011e003909a805b193c31a86cb0d31001605c928d0922001401685c3009a011c03b80dd0e42363a06ec1ff0e4235f203bcd8703fe35da023c04d008e1a142e18257243e001c36b83af0752426c945404d8dae18148ed4047a002170c01686050922362c69d8da91b66082412b8d9b249a1c6c6d8402d8dae1814937802d008e335466d849119ce1b5c302856707520eb42b591db0a420d54677832d0a06318c8008ceb18ca1a1c62c4047805a336c023804d134600fc90f404d89221b5c30281670ace15ac0b291db009a3d540038121250e1472023c02d19b6124436b8047009b00b430291db19de189c67385670ad610f48008ce30a3a113c675805709fe33948c9849b196a2074659868903ee1c140f54047805a334c2488ce70dae15842b584f519c213840168ce70c0a159c2b591db19de192c800862f19d6338c28e84ff0e963302002d28d092200b421083490c22) (ReplayFast.packedGroup 6 0x35541ab882299e32a9463980851d011ee650b87b9154921ce1e48743005e0c2412f47b986161bf478c85cf81da320a194c3291fca47dc71a43299d92083410c8fd0805f0f240c08873005e05ec1b683291aae0cdc15f82a1213235b46af4329805e21cc15f8cf0805f21cc0bd83c9046e0b7416486a10cf20ca469d81650b9e0b4c1d88d17049e0c541b68fa5005e3a0a2e7cd3b02f621cc16482a103a6173c3dc8b7c8b9f05ec43982c903a634ec15085cf0f73059433c83c9030211cc41145cf97f2349c62588df1a41074e6848d1316f900be7ba802f0bfe074c3dc88650b9e11c424080411f350ca684c817b10e634ec1948cff054235ea6bfc57b077234a6076817286530fcc5be8bf9065234a26bec2011efd35ee1d483c90302208e3a98823159534ee0bd8d8316fa285c5fc8db1163133c60bd8cdb99e2323a439c17b19b635ec6be8873066e34ec6ab8cd7043633fc5be487399b635ec6be817b1a4e34247c588730cf2343a693cb7d142e349c6254d7d845a3ddc02c805d052935ee66d817b074a0fd41f88d7b1a123e2c15b90a29af705ec5be8a171896361458c4cf18e9e324266dc17b03f223867c5836d99fe2df41bf8a1685ff05b404283911af907e64708b7d05522fe20ebccc3147a2b241b5853b0af605648d0817082f7470c0bd81f903ae0b0c82a41d78792101c1d38d7f173a19e4825417b83f20e040eb83fd058641a40bd91f9244a07c4937806706da064c17f825719b602346788b410c8a1a247e342ff83f2075c1fe838102f648940f8806703260b0c834926f07921d0c1848d7a82f707e40eb82c307fa0e041b6906703ca1a6c6a983c90302441c0bd8f871f0a09441d88e7f05fe0bdc78b8d990d1232ac0428aca9f0b441c3a18f8506161a9478b8d9914793b3e1e482f51d9d3b2670a82011c45075e0eb90b898bf03b491941d783f20e041e483a707de441c0c090691afe19e4817907303ae47e4912926f1f2a3b447c986ab19e1075e8178f8d1efa317c7648f9703ae444a839d17504b53b268178f951efa08dc16e8f8d1f2e3dcc88981ff006e476c325862f1c063e647bb845d0e963b2402c8c1722a233327cbc309060e3e5c2728f189aff0f246bf874283f319540fc4e9d8bc2179c34b41d78792446480081d704b905ee1e4818102f536ce007802101fd07e60fc8b9d0812365e161904a83f3365c0fc4d99959203b46614d1787920ec412783129a270da41bf8a0a86db305c3a78c1485ff28fc5058a3d143e269c34481e5010a3a720fcc409079207e4202417b82c6163c90684730cda208417f817a83f3441c16183a507d636640fc922b244a07c446f8db300ce0db412b92270aba156c2938bef1a2e344c76d506987921bec33e8742a0cf31a43a78c669b6718c46d95061874a101282acb9d20971d3c5cd46df8cf21b7a820c08502e140be15482b918293616037810906ce3d0c6c28e04a03f086c10f820520313c3678687aea00b1a4476f432996fa078c5fc83f3189607cc915922503e2237c31880670652024463e4fcb89960a927bbc3c924c201ca7aac2d306953c363cd81569d9f094c1d84ecb832a018483b4ec99efa3dcc7c68f8f0e52180c40a87b703a539761358fcc9bb3376472e80c31de536ce32583c91b65395e6ec8dc1016238ca3b1c763013d36861d5825a9b3f367c867805b0012002c6d081249ba337546ed82171bbd36ce0eb86070629362e3c3879c9a4f01bc1b38e048653362c69383291dc136666cc8bf1161a282c6d8c08d00de0dfc7698e051b5f01646d780729b330da46cc8f7f03ca27c403781091c0a3d0c02d90cd1b0936be004809e9b33366457c4dad9b5a08541048f709b5b38040fe8dfe9b5320f49194da78d1632e26ccc1e51b310b5616a83b09b4316ac5784d9f81e6064a6c5cdd11d9208847654d858792016c6c2807290fb1a442d08d8b10fa1d326c2c1d51b0934a650b8d29189536760f782969b370a6c14a863700ba46e26ccc3691efd365e1f783c90809364e01c831890070fd44014d918a5e41ea6c5c6911b15363e08483309b1b169487f4d8b812209da6c4c10d0e1203726c3c08f0b4609626c2c0390625360e67f8d168fbb1a243ee4d8195d6333c5d24d7f861209726bec0d3041209c26bdcbef19b519963d0816e8cc3469c66745cf8cca173c3304d5f9abe2b226bcc4b31ae535de2578cb69ae7235c2aac08f1a690cae838808d065615540c54d71800a33ec5348085170935be8d3816c9ab342040824823877232ac4118d589adb131c8a68f9e9abf0ee46338ca907ae35663d0816c9a9f2f841748cc29a9b19147c94c5f981a079462f4d4b8eba33326a4c4b301ad351e0478e589a8b19dc87740fb96b6023456e40f787b6235a001c0fb000603da6a1c1c919d534f62ad91fe9a77355419b432b82be41c43eb832b022d333e2d28cce99e333c460a4d3994a602345424d35a10a1ec2699c7730fa934be1f2818a99db02746764d2986ce3482693ced3244a3dfa690c1e51efd34763e987a49a37130433d86dc9a2f02945f78ed29a27151439c8ed89a231f5c3cf4d0f857e412a685c0831d0534261be83651415341e21284929a0327841be8e8299ff0dec1be89ce823304640ca4cf986fa27c2678c08d167d33be2e991dc875f0eac1d083af19c133b604d8022931b)))) (q (q (ReplayFast.packedGroup 6 0xf346a2511f9d5238f40558efaa2131d4c4c75103876e092a87bce330d7e38d2876c74f1f2d075e5f08c671592020c0eb4ead9d561ccc75650cd800e03fa6bbd105062d330e3539028973745346bb8ca883af2b245cd8cc303ae03b451e4d6da19a1d3c6b650eb8b4a0fa40c450d98cb21a0c8d28005209543461f4925aa19b1d3c85950b78782484a855c3f508090c4e18b803b0625238616588e0a10b0f0483dc381080941ce5a08e829e5b056c1e08f2ca0d30f5c1fd50678f0e49025cdca3d00de2e6a817c60b0c0e0c6245ec8bd177e0ad46474fe199c63b267648bbe9f8f1e6c3d74ec9855e2df2197d1fb065d395e0509248862f0c4c18b81dc9bff023c2598d351b3d21f643e80670529367e1f088d69adb020c5644b9197222d3c15a8b9a97230abc15c8be090fb0a6c14a86372371056e017815b10fa0e041628b9099f3383470082011bfd327e00380a2972300bc0ad8d2719e22e44606cb411d012e4667883cd0b1635143dcc74510e61ee243ecec902b60f340178d2706ae441c6788c0d19f2395c7e380831d020b1c6a28c9f0cb21d0c1858e6910fa03b40378b9099f30d5c6068d6d07fa0b1c6a28cf916832d0453c8085179133e61ab8c0d1b76367c46f8e7f1b5e39640468cf901f535b62038e031d020fbc6b6808d1b5e3b427e5c00900e53f1e4d3806f14d13b261c5815a9caf3b244f04dd99cae376405580b71d4132f629d8cbc9a4319643a14b418106450243ecb41147e282c4e7870503ca21f45144c0d950a2e944f88b5b181a01bc07682e9234234827cbcacb147e03b46624f878ea62efa66ec7af0c2b1e6c0aa43178626185418b476587ce024434885a1095e11ac3b2486185a62182346ccdd0d1a2fe20add09902b53b260378b4e9b0303a43be487f8b3e14bc7e547dd811a1f74667474d90fe1d3267cc1e5161917fe01c80fe82b717fc0ad87628faf1f5c67c415b82b60f343a18671005e17fc53c87450b162abc0438a85054e2b2c534898d05a62a5c0f28d810e0a0da47584d8187ce1c0443e8ab68d1b0aac1538bbe8bff17fc6c083cd02b6441c3a187450cb2162c64f868c8bff17fc6c0c02f1b023e1c1e6815b220e1d0c3a286590b16327c7644f87805e2e946c08c15056a020c1e6815b220e1d0c606865905d21e943e9824903960c541d282c7080536061e6815b220e1d0c6a286591f0e360464fc3bf01060a9c1158c9f1f1b34741254d819f0e056c1e687450ae21d0c32c8d45005e2f8c1f38f8d0f5a450c6c04f8d805e2f2404287f510c62f3a7c3c15b079a1d142b887430cb23514883802f174a2ffc0418c9f0f4a1fdc4318c069f0b0cac55b4d01999e1ec43ed8cf99a522ada66dc061023d0bfe1bf806f02b1056e17f815b12bb2a943a98aca8d1f21cc66d468d805e2efc5e480851a0117fe0178bf9174a020c67c8e8282b71bf417f82dd04ea17fc041868d1d061a3c04183bf02ba2574174815b06fa28fa4aec37d14611a3e04183bf02ba285c6488c8302b633fa346c275012231f43a98cb88bff00bc168cbbf0ea62f8a13acbf903831d4c60b415b87ce1cf411582a70f3e1e943c487a70fae045c3c387d30ffe09d413881c101a6092c122868f0d1a01240ff85ff005207443da869d03d20b440ad895d0ba13dde63e8d2987ce024491642ff9a520bfa78cc4790a25353e1bf8156823b16ac08e81989a530fbc90d4b4187be0f9c634432b8d16339a17fc2ff1a521bec37e83c1005e360c1958b410ec6023411582a7077e020c6a78ccd198a15ec174881b0f3e1e943eb87d304ea1a9c1254d4f999e1eb43c4874f1a9d2d065a08e978e9e2cfa3b1cacb0e9e2b22195cd8304560a9c6a2832b1e322b2c5298d39155e29a466780870f621e1c3ed80d304e208240ff8e5f1d2e45f43b14f199a8a360c11582a7077e020c64f879f0f4a41c43eb87870fa6091478c8add17de09c40ff80d29e330234667827101a607fc5ce432b87d60cac54b8aaf010e3a0c1b48a6886570fac6c1822b054e05741df80831d063c6464f879f0fae09c41958b41161a1cf41908116865741c41958ccf18d1327e1df82e9193d3c660468b0d06d203ea694c2ff0dfa34a46064f1797de35246034d29950a0ba43cf907115f2305c1f48d2885ff00bc17f8ec997c21d3c5f14db18e0e132c296810f0a0d0bfe0178a79005e0f046a28bc9174a2bac1f28be3199e1eb43c487b10fb61e1c042802f174a2bac1f2808d1a4e2d3c17f8e829b330ab41538be09b0b34741224d8387ca0f9c5a04d7b9596020c5f14d719c4a384c10b8e2a9adb2bac0418a529abf030c6ed4d4b8f3e0f9c8388cce9a7708ac3e982449a532fbc92d4d279a4e0a9c1548b4e9a4f2d6c1578ba49a4327c46068d178a760562439c7531a95208e257809101ad0a9638384cb02f7167c152402f82f600bc43990991046196433c8681059235c47f04823805e05ec1e4882307164a4419b45cf942e173c5524d13a0c6036a411c3c910461d0a684d1a102b1208e1e48181104533fe2bd8d28904705ec017887306161bf467f82a106ae0f243a38561104533fe1c5835716fa285c5528c8300de14ec2bd80ed02b2379c79187990a8a116c3c4923f1e4205c46d780b11d8521ce439802f02f602e47f04873805e21cc678c77d06164832439c02f02f607e4439868119e2) (q (ReplayFast.packedGroup 6 0x2e462d080911b4d2cfe2c48746957f0ef455f4ac9839a2df255fc57b237928f61638e5690e71d3c07d8a3d0356426456447d18fa206c40d38a528fa32a940ce8b18823316ac08c4275879e33920a9c1531f8e061207dd09904ea03ec6668b9d057200bc6228acb077a340465584b902da02143d2878701b601bc51f4275a13203ec6668b9d17c600bc6228d7b147e089e0e682b900de0dcc11340fb805e03ec13a47c9810a344c0b640fb90e61d3c07d47858402392a3b9c08d04b11aee1f38cce869303ac55f40fb991e426407d4181a1a6129207dc0fb07862b241de8181195205b43cf9071069243ec59f83e9167e03ec66791c318290d2656483bd01f60f0c0c08ca902da1e943c3808505420af460a8823196d0bb68d892170e8503ee84c80fa844f0bb412487d10faa1f243b982270d7e4902176c6b70d76089c3c2924081f700bc13a868f17221d3c1e380fb15922f841de808306ea07346c78ca906921e943d187d30fca0bb412486f11a41363e07d8be1039a2b2404183c70b1643bc3a286590de209243e887e5244203ac51e4d8d876a0bba3f7cd8d0f5e1fbc3828d8e9d2f0f841f48c688ed708ac1dd876a9caf0f1487d4d8f859e0d746c74da78d2212926ccc5df0a1d365e699824a85c71f8c17742478f9e1dac17182469adf35bc46b4d7d8036005472b4d3987a20ec2309c6130dfd0bde1de82f70f711c4e00d8015013d0cc61ae833089a3134438947e9877a05743f087e9022e1e9c2a685f08f1703ac1de815d048a0bac2a6878a860f427c2f84245877a03ac18385f081f72e7407d82450ea62df2122c245045a0af469c4d6d87a21a041304d3987a2412c693c67904c1341e7418f9f01923e2a313c4e10c4d2fce2f185e90d2d2e6e1ae82ea81f709140178b9b14d22d9c07d8b9d15ba0ef486887ad0f122fcc680c3d103012e6e5cd90a2957f03bc55f4b9b87de34045cd82449a032e746cb8244894b11ac25784a485ef03c417b4c0d820203b478d4bef87de2e6e1e18406968319dc3a047dd87ae0f746344245848a428a3ebc08f0be91d8e2be8862848b415489482448cc316243a242d1a13e05ba13ac74f1885091613a824514f22bac1688be285c3029472c42d1974a0f940178bab077a333c3d6878902da2f242c5874f2166489c7c3424584ea00bc168824517f22be45f483db180e235c83882e0848b0b443468275048a294c3308aca85c31ff4170466187ca08ac680424584ea0b44346824485c30dc418e4245805e0b841228c230a4b1d4c6224245968208ac683824519221eb466742e1968200bc5818d0716310b4653483c705a2351413a8b5b077e00bc6c182e1160630a4622866106910b8611582a71b0609143d68add199e2e72168c27505c20b445cd42e1856a366460a42d184ea00bc1688b0318862fa41158c4507ca1f72168c2d1182a09d404183bf078e14941cb82e104961f543b98f168a4b2be40418d79180d0b4613a8bef1b060b442928da719990b4611582751b0609143d68ccf1d2d09d63b182d10ec61a3413a8a85154a2b2c0178a8f06e20f64115831d0fae1ff213ac76304ea1d8c0178c0d188a00bc3a98c228a4b08ac1228524981b1d8c3468b41181a341e11582450ffe0efc6834c0d8ec61a341158b41048a1f646064d0786e20fea122c0830f1209142a6923a981b3ddc648411d87e604725a0c3d907ce32423b1cb4f07de42e41e387631a8a0a845ad8b9d170a08ac3b28b8a8ec72d043b1478b8fca1e2a5a0c02f01062d9c5ad8d27173a08ac39e83e7048a1f645a042e18cb2196c8778bfe848b0efc0ae87890f9e1dac0b782e104892e6e5298a851a7208ac7c28ac88c2b18543d1439b87ae0c7211cc23907352d066948b8a8f0b1f243c2427784324092139c277072e09ca470c4c11a0d22f610a8eea8f730ef42bd80f102e5173e01c80fc881f08a413040438086103a183c7a30fca0baa17bd09f05dd075e005801300e500be84c802e82b735f47d1402f83ae00bc0ad82f7070222f416583070b160f343dc430783ae0bdc017815b07020b2c45e8c0c85ef00bc0ad8b911e5a23820adc15b2252075c1f882d3079a00bc6a28b4119f646942e78fe11d0209fc73f9107079a0bdc8518e6906160c1c3a18e7d1a3e1bee1008e8c8b9f00bc0ad83cd1a8a44a41b6907284fb0f34678840483af42640eb83cd005e074c2e7827d21b235b487745cf83ae074c1e6802f1a8a45aa17bc5cf0ea63e5a13ec02f16822e6a0ebc02f02b644a485582f707ea05941e6910704fa101c0eb86fb05f20c2c8d29141229a1a0a855c15b079a42ac17b50d987163a0a17bc2f7213245b48838873142e173c86c516da2420bdc0e99099005e45ae1c59072a2a3469c28e4b9b898e2e6c74450ed816e380a86cc1d31632312c6488c8321b2363429d8cdca1b32c6450b810918950bde79690d904fb00bc0ad912921320fb41e691070e8a1d0c20381d70ac2162c5a0827d05ee43b4734427da34a0ec468f827d1d1a1aac74851339d1a1ccc74550d99e5a0be4017815b07da44a484c86fd03ae44cc8a0830b0df643648a6d099005e43b47348d6d9ada35ea86cd099079a056c0178b4121b23e5c7345141805e056c84c83ed079a489c877856116820ec4747827d0d4a3a42899c15b22570fb470d512987da448e16090b8a243) (ReplayFast.packedGroup 6 0x3f4795497b913624fc0b589550bb2008400780fb058623dc0ef8917039a020c07e8e6a92d7263c1f6912312d51efe33c87be92d7179c2f085d90bd61d3c4c5489b85ba46140d5889a92c719e4239495592aa36044604955913603ac0d5918489f3162427c49358b1213d2495c1630b1e4202494c2d30702243e1f5834a91d31294414879e91bb23744b5892b0e4a2442472c1af01da4532454c1b30b7521a68f588a8804b490401245b583622322012c5c90d2e487422e80250b691a5e2c18415082e485a2dac5b512f6005c00e80a111ca023c2c1921d0bce17842e286971326169c9248edf12c61d2c8de88751dc116d62c185c50b524884056c3d302f900962e484bf0b0600942e285a9003a005c05085e70bc21a5c2c185d9213202b42da89350d0e1a0c21988688b6b492c45d40ad815a373c0598e64815b02fc0568de0804b172425f85830bce17842ec8017082a105c2da869711d2159c1d1909b19a21d1c32c8683004a243c69280ab1a19243e343868912520af44aa48e98bce178434b85830bb2005c20a8417003a15bc84c85a90142351c34388e9117625a4341890f010a196c7474d479c1e3a440558ede91d31a1c3448929238625522dac5c9097e005c2da909b02c605944bf897111d249ec46445b58b06005c20a8417003a15bc84c897f12e216a446480a10b6a23a2668c017047916d60428d468067426c01985b519a1428615e90a0a497067446d49358d0e1a2c43490f31269485e0b29216a4931d4c4c9486992ce105420b8869034e15bc2d488e8a48f024472c5241898a1722916c5a92457160c2e25229897e1722910c8e5033a231290ec413002e003c208807308cd486e2818f4aa433169c28f518187de460288dc3ed2235485e2d4856ea41f162c3a2495592f625fc3ab8954a3ff1a1c7dd51fb81da3c8a26ec4dd0f8547e604790d0a30b00bc49f433d8936461204ac33d01292d962e985dd0d05299607780eb14c9296e5b28a5b01da27128e3c5f90c8d3eae0cf81ad13593c9e23d8ace9e3b17f48e345039e3a3d1c2818fb69e3b140427f8f5089c7138c78e84df1e4d138e27184e11f5546168c28f18a3ef00dc21151bd8b0646f2504c4fd1411060e10680490305471e01891c6a3bb132c82f9232a3a720a45c840278096009c0a280708cbf075c081465d836e16ea0fbc64d0d46197a0f5c1f703d50c9e193865ca13b42748e451cb8c761c328e4c5f7235d21364268866a38f120488b47d1a4721f428e0c5d30e1917ee2fd84df08f210728dec3c70e8946e623c85fd2272000488b51b18c16095c0ed41838c3e060a7b8ccf9043208347b851a78b4a0f9c38c86910f661d328d2c0ed0c2a33fa8d0c3c30586101a8cfc1b102d9464e2d483ef0329463e01585fd0845462647888f306b223ba8bec4fd10cf18a489b4241890200c44338240a2eb04dc6fb4f7f9eea3dfc0ff8e04a2db07341b98fdaa2d7086c10a8fe6a19b004c866514d82e220b42dd5141878e1d0a89ec5730b2648cc8e985ba82330fbc08c51118be2469c0df50ed878e3512820c09923c90cae04c832a982b018c873418d87d20632284c7030a1122f645e8c149b63167c6d846df85861b7a66cc57d20811c5638a8cd8a13f068c84f411b877a046a86cc583243928260308a08866b0efc19a50b3877e05d2855c21d0436083c70e50a3873a0d3a783c5970b32164c59e4de3819a02ec6f14e4d9c9a02cc783509f87b606fa033c06722a534be0468d2ea023376405a80af017a371a7e5c0cf019236d2666cccd1f96374c0608e589e5b3cb48088dd3019e3b5a80ec21903fe4072839c4650822109c2f75067878244f280fc07907613e4e7018f93041a3df2430c16510c12e8680f8ba0a0ab163c0be500d9c66082480643158c0e182c18a4eff8e0a2a52599c5310a6e2cca6e0cdc31c5e032471e4cd399a603160629111018e03446e04cd39dfe334a80fd01f20aa081c10e8e24a0ab407c71582031c8119c607f8316885719c433b842aa097021452250198c2243f2808cf2d016a02f4704415b82b63dd27f0cf7504863e927e5c0b5015e36ea7cbced31f3e02c47414f779eee3e1c7cb8e88945f14f45174f97815638227c3c0b1016e36ea7c2c7ab03113dde76b8e590186374a796ced121da3e4278bc08701062932517c5310a6e28ba43dc30110f5271e4e38365139135c678b8f771e5a080410c8d709eef3c5c110820b1ae13cb670b820d1fa53c5e78b8f2d03fa08546b84f2da03207fc7204f179fe63f641048e1c9dff3bfc74480c11c113bfe06480cf1b75334e7c88cd31c052e865d0900b202208847114ba1974238d41058e2e974308341049024968b2d145d04ceba11a33ac1d84ba197420aa41538b4897432e841578b54968b0acc15582b716893bf677e8e3f01563aaa773c5eb0bb21bfa6e8c561245200126d3c5890df21d126c7c6f305ed35ee29a810b19ba06fa0bcd19f02f134860858f0c9a2701840904c8f991e336a062d1111b8e03147194ce599ca031c0668dc299cb3aa405f8e3c92b722fc0d8895a999f01647e580a0999b3a0470180ab1da1327e0048c9e996f002400380a0995300ec0394c8f8032004c04f48bd9ba2088445e4c159dce3bfc10c8dd097c33f8c3998fe4844f020c1134873a0ce1e9207dd09910e603ec56581ab147d))) (q (q (ReplayFast.packedGroup 6 0x12b625691ec932718bc7ff49899bb240447e58ddd018239824c2c087010a29f214ac29b11660a52370c3ef0b523b2c8c9848902ca0f1c21990b9080a145437042a58a5a0a924bfc2d3240125ee1fa884691d323a40b6455591ae12c42aa497392e631343a98c6a92e70f144b9919b18cd25d637984e892e71d44635497181063e342b44959a46625640df40a9845a0a5484580a904b525b629d837d234925a60d183db19ba06224b3c3cd0e89257e820871891ef15ec07888f690ff042c43f495990761eba4abc34311bd2546102913e906312f44188856927718cc3a3864f020924ae1c68f8a923f180c27091f69237193c31a85ee92233ef477080b71c21242e6f18e4c91fb034c831817491f306bc8fd48e58b323e142dd48dd8c6e0a0c04a81f2801f003c83c4119801e046246dc00f1a8523260078cea918b003c6d348bb801e33b245bc00f19c10ebe00783ae9167003c896466b801e19aa3c6c00f0f1922b600792448cd3003c334489f801e490a37cc00f0df1041600781048bdf003c2f74023801e008a44cd125230d0d3e844834f03e10136071803900991ae646588cf0546233201bc6b90bfa00dc11f92528d2f1a5c44c8c110d0e304a44cc6910d16332a34bccb5180a1a24659417181da05c22ecc0b9066d10c60e68248882b10547a18e05025a3c6a20acf111bd204ac6fb4413882627241b889c488270ddc1be8b6283c3299452d419f935a27240cf89968153003c308912c804b002c8b840218ea21d7c63b401d9f26007470682051f05007610f82071c01005e2828fb0801f02a40f080a9001e1a5c0568430801f00940108017003a1a5c00785bd0b4e028409085d911b625d47a48ec5016239da007c583004a10542098017125642042e38d5b1ac6150c25f909b001e128468a400f8042003c07f88bb12e6226473289688bb310542ec4895810e18122f3cfbb0bce3eba445d071213d078679581e08b6b14147c74197857201bc06c40a9815207840cb85b491070fac44a482d870243722f5c2b91a9917861f791a084cb0fac8d04197832e0b0c33c914112760f0c13283090811065e05481e1213217ac054889f015207840cb84a92132220c2f090ed12be22cc2dd88530f1248ec4459251105a23944569107122122ce0f085971e61227e0f087510a7a227a441c1b70366220a451c3bf19fd22561c08ec0910b22147f38ff50436387a442c8851c8608448134885a2d6083c71b486987d206fa370c0e7076117ae3a888c88bc302a40f085b58eb617820cbc5b5032e43b405485e103c117662ec88691f76179e2508ed68bb31054434849b093a3b7a2dac0a91a8d10468a890d08753083c04041978bb2003c1d4819703ba02020cbc4110bce17640cb86830752105423985b520a6413c75b86ab12da246c04488c48b6b065c1d48411015207842da86b70bc31d444c945b5882a41442da86a5123516d61218eb4882317640cb85e10c95065e2098017001e10444c480a9213207841d485e7032e347c2da8751116e23f41578ea08b6b1d4448f41978752426420a92270dc2162416085b50a5202a40f08017003a17ac1f781968bd7257c4c288a30b76214c3c4875111ba2324174891e8b6b005c209800f082201cc23142418bfa09021d4c0a912f60782054c58307521a5c21985e10bb2005c00e85b50c9644a436b80a90e2916d600b83a90826003c2088988875310cc8de83c70d2e426401284150bb217ac2de90810752374405c84050db211648ea85b51ac6358435588f88b6b009401080170a82116c09085b5221e220a434c41508263ebc76a849f1f6916d60d5819d1109105677381e1082a02b62c280ac882b3b9c0f085b51d3a130c20884150fd5210610881fb042638aa2dace9d0b6a179c2f083c724261a7a2dacee703c200942f085eb0b6a2544459808512ce22542a1854112ae36cc4ac870d01da1c0c73a47c3908236422dfcfd31fb6081470b45b59dce07843a985b50f8621a42df48b792e2021446447c38ea625c4257897e853b132c076829d0f8521a677381e11d3a21a445b808323d6242a434cee703c23a74042808710d116fe0128e890b7e16f467d90809303260484f4f318b2a25fa773cee71e553cbe29c88e49e571d7c3a889669dcf179c2f0869f22523a72735c2af039a3a52732c0851bc303b473441eb83d620726e7c0ed19b1062e69a818a9b030af488d48a3836606a44514d478eb60782692c57710593436169831699cf33fc0768d08967f1bc449f497592ea042c44c493b87a224fc33c8b3f1dcd240e1e88746905b06bc41648ad9276240c28e88ac99a315dc0d9881a931f07fc040498b8cee11ca4c2c5950b32236a416c5bb105a046a3d5c7ab0b7525ee25b84b112d125ae075815492bf15dc2ba88b68ee70f943b948c1a0e234ba0f0d10912be078484c88c092ab15ec379907c927f0f4433c8742925f0f448f448f78f7220f4274489b845602646734417895a481a0fac4e31e4507862f585d90bc2179c0f0898b0e9e263a0f0c89b02d6008400780fd03c225ec4b5889b127e25542f085d9002e003c47b81df03ea105c4978f351e6207ec797492f8bb217ac37f89178b1213e633c922683c325ec4b5889b02d6078220bc411082e1bc437984f9130907862ec800f03c2245c497893f12aa008447b81cd0546) (ReplayFast.packedGroup 6 0x23d4479875911f5003684c800c8067020c04289071a02253a00fc891114d003604f800d11aa2202006c09f006647ac006801f0386056c05080a701fa047c1c38e831e360cf40418fe1010e0cc2050c583001a005400d839d0e8e09bc2e385a9014209a2137c1c503861b6436a9113131d029e2c1800d038e005400d83cd11921d1c2b388f90db2171a04fc0330b06178c00680150bda006c1e384332252050c45c86d9013e171c2b385a7211a1c341fe80a704d301cc7bb40a7801a0054039890b0e463392019c8b5001a071c00a81c904d2029c1f583c7076201cc01940a7802a006c0508bf30532071c0e1888f02b6029c1e882630d0209ba14cc1c5038e0a7a137c88f002a006c050826f1cb20214457894e84df2fcc0e2888d010a39fc748826f126224cc3ab892484d32fcc00a801b116a02840e281c703921c3c150823d053222e41fb8d3904d122e60e381c3078e096c05c470f916a1c3c4b4874f11ce0674463470f915e17b42f1870f002a006c05088b912ca239c4be83c7011e3b8468a8ed10e4642341fe8ed29173005400d80a111721d3c471894b011e1c1477048b98e9e25e245ac8b5028705940a148b5915e25843a78964915f1d4c3ae89909157260c0468d34814f230c45588a1014e22e244ece2704023922448c08312112236493808d11b1222626588f6910f05743fe87ff022e1e2411d90b28f7f15042e442a5821e0a923d3c58b16811b2629a88b48d7314ec8d246618eb226421eac08302dd08e63d38238865b165432e426b8ebe3352134c91912c20ad4483411f8f7e24dc4a1836f112102e619680b907da0fac1f78015003e09a448e88e712660a9c08f81c511f622bc44e42698bda02e41f585e30e1e0cb41f683ef07aa071400a801f023e198435c85a50d9223b4443870502123d6c134826b20dd1b260e281c30e0a1b2444681091eae07ec7ad46c9838a0a8c0f2888902123d6a330c6610e0a1b22457c1e502123d62364c1c520263d7c0f288cf02122232330c8cb110e1c140848f5e865b0cb405c83eb120a23c41f583ed12460a8c4a686c90cc246f44a446c987d617b42f1870f129a070c7f681c312921d3c38f874b0866252c7f286c91fd119861f585ed0bc61c3c1f68923054625340e289490cc2404c3818721128e1504807466183fe07f420483eb0dfa25141f788d3061622443be853b115e0efc0cd8ce6865b02e41f683eb07de0cb446688d111a6233c33088ca865b02e41f683eb065a250448e894d126623ec330c1c503860a8c0f281cd1fa10cb633080b907da0cb449088fe865b007c05c83eb002a0fbc08f83ed0036027c1ea85e30bda1c3c196890511220a9c04681a11da10cb60e2808d065a0a9c480888903421fba196ceed1df20cb4763492187d60fb44918921059e0f54446810906ba261c3f691e6930f0fac1f6892306ba0b3c1dd87e305de03a4075877d115525263a88948930716640d48d2e8cc302e437891bd073a19843a285890ea2250437989868cc31bc449e86f30cc2260a05cc1c703920f1c05c83b099bb081c70e4c678b7e38bc0ff900a91f3005411e414387de050a0a7c53911f1050e1e3908c824f049c0a1814d029e37a2093c1271c7e05046f64127824e04fc79c4c119822319c099813f1e25319e6088ded025637e2608c143029a04dc6f24a65829604cc7b049c587ca35ba449c3c3038e070c161825a9103220444948d5836a06ac458488183622202447c88f138a235252dcf7119f23e0c0ff8f7892330acc15d8918938b06c4450496991c606744614939811e352245ac59f021625a2453c8a7010e22d2447c1a7033a22c23dfc7bf06ba0d6444947bf911e0d8c49c45db857e1efa19ec901111203ac453415b82b60714006801503860cf44758e7d1cfe07fc0398dba867b056c0e381c9138a33ec19e88f307d60f1c1d8433d82b60cf47418cfb138a178c2ed85ed03920fe41598e81058a0fc445b83cd06e223ba4e2c33d02b6225e0e281c31cfa39fc0fe8e82867b056c0e281c31cfa39fc67d8897055e296c10081ff18220b2c7468dbb0896115c22e86d70da23a1c7428e891d1e0cf4748489782b633ec44b85e30bb617b40e488ed07e222dc1e3898f91e61d4c47d489782b6099c1538cfb1d023044162415b82b6426492e458d82163b1209ecdf5027a382a198c677066105f636c808082b716340ad82af14b6056c0be81c5001a00540e18a648d9f263c7c04331a13222d20bec087001a0054039817d071a0fac1ff833100de335c84643318662429c44b417d81060e040be90991161056e00680150d9e27140ad8073111201bc66b8c11120e05f41c64c1187d60ffc84649c5838a003400a81c3138a29960398f7e938b0fcc91f81650bc607140068015038601cc444806f19f242341ff82cb0db61b44860890d1c12383c24d8e068d9f071400681c7002a070c8898a5b05520ae44e288ff12320fcc14b80730d9e334a52dc1c51efa070c7b9800d002a07fc0398e02938b0adc154890711fe0fb46be458d838a003400a81c300e636b214fc3f1053d056e0e280150386006c0ad8f7f08ba02847cb417d87f20adc0be800d002a01cc7018cd7058a0fc41e6908c82fb01bc1988889079605f4043858d112d0cc6440808311110a6e167833081530fc4116829b02c60f3c1d882d90151)) (q (ReplayFast.packedGroup 6 0x1dfc240880d0f22202c4328fcd0c9a14a437884f700064674016c2370cc5000e74980931f1200dc7d6802b064e051c0558ee109c20b740168002804f0c9c294800f1f4e024c7c480371f5a009c0ff82051ef63e6489d91b104ae3ca474982dd061213840a38fcf09ee123440687910007000c04189dc804f3f34193800f1f4e024c7c48049006e3eb40138f7b22763ca444c91970c021de47e7869d061209bc8d88f98804f024c7c48fcd0c460c9c0078fa7009200dc7d6802b1ad200a43018f990dae0ff47de8e9301563b8422185151f6e032c7a88045046e073c3da9115004d011603082c70596099c14283ff03ce0ec43e280e70ff245f2007c0931f12012401b8fad0056359c6b58209008a3dec00787c10f8a42b41a987f90ce601c47e2814502723ca47a880e3088e46347db8fcf10ce1ca4300859b222e46bc235857909b61f0a007c0931f12082402480371f5a00ac0078807102244543bf867300e23f1409c80e11ea2111c7db80279412219a007c0451ef6024c7c48209009200dc7d6802b001e3edc2238fc50886468c7de8fcf012e17342fe81e7022601d41888f29004e3fc204bc0371f5a445c013c47b1d25003e0228f7b01263e2410480371f5a00ac6b480f50a221d9c7a88267063e003c40e877f0ce6009c7e28f29007e038c8c68fcf0c0246bc26c810305f60c3404b80e180da1164488409780c2063c647400f81263e2410487670642144413380f5008a3dec4338729001e044c8d68fcd04de1a443458f990dae2e7a007c59b009200dc7d6802b037a359c6b585fd231e445c265857908d6003c3f3877b108619cc283407584ce024c7c491b1235a39747cc400f88d6166c7a881c3006e3eb42068d671ad6132c20d85790fce210c28381611e52038401f876900ea025c0078ee0808b024c7c48209006e3eb40158d671ad6180c1a0877b0ef242b43db869d222a144c022807703a215e416f82e507fa3ef42218fb70a221d9c433872904560c8c265859b08d60a42070c4cd01c206ea1a0c0931f1200dc7d6802b0ce60c9e7e284590871024e2268e11064e1134708834101251136749844d1dc211740588fbc889b3a4c1a08f99019211da21fc45f1f890c9e1938f9888730ff47de404f8c3a10e47db4037887e38440278e93089a00da21fc455009d10e630f861b1f123f340358824809f3f14027830f8e663f220c7c0a3031e407a0fdc2931f99024e77080ab1d25013e22b8e111d26113c01bc0c31f7900b67498d690ce63e9c061891321ae3ef2014c02d1f5a00a4708804f087e3eda016c037005a3ef201bc1fb1e4e3a4a016c0291c22013c2228fb6805300a423f8fc880530c3c7d686030092013c7db861f006e00a404980cf0226099c7e6802d1f790c3e0278fb708720c3a23fc04f1f6e110c187c0cf1f7900a60fd861f00ca1a74014404f809e0c9c708830f08ef11747de404f809e0e6e708832781823a4a027cfc90bf249a431481fb1ace35ac1878fbd1d2645dc1cd87b50f761a7488a880f009e1ca443384510b363eb4567804508fe11dc25684cb0f8d00a601485f90f6a216c0e782b50c8d0c3e0648e9285fb088470841f788f21934356861b0bee126c0fb91b9064e20520fbc64d216900d64368fcd1f4e085c7bd803b1a5a044c284845508b63eb47de84790e5e3f3c8bd905d061e0bf47948313006a08dc7fe90a903ed142639c8fc489271ccc7e243fd81863a4a1fbc2bf21150ebe2a184c50b81049601585188017002c00381248737084c93b438584be010c249419f833e0e145218fab15a90e160cd81a314bd0a561f883ab05b20a5219ec59d0a1109a62588268854b0f8415241718af605c218dc0f112a90a7e0b2880283ef17cc0fb411f8b32047a137c04912a1098e0d68d7e848f0fac416423f8772467a0c6c5a5031907261d383ae838f25cc54c41c58cde195a0dcc3bb048d056e1e390d882870f843f7411f83521c9205cc0bb1f0d029e1f590b8813f1d6c05340338eb600cc04f90ed014f1d445cf409f8aee42643af8a5e806715d43a88b86803f16fc0fd82111c49003684c800c802b0d641678d8c801b00cc053800d003e005408f4033801a029c00f801501f5007e4ad81b9246d0056053800d0386005400d80b90066007c0a1809f096e253c3ac896e813f3a040e18e7d038a39fc744809f0db61bea0a1c1c3003e39f40a182b3047e253c458869912a5050e4838759123900ce0a180a702b600cc458415b8386005400d800d0ebe02e20a1c1c3002a006c33b858b001a029c05c90af038639f467e815b02860e1444b414391e6229447588f111de46241dc857707ae0b3c443839a8173070c45f802f127a24540418e7d039a23d200dc3d10bb50056053800d002a006c05c8091124a1d6449940b992a61d644be401b925a02444bb40158172005400d8143003e028c72c4143817217a42f180150386006c33b80a31dba3b3472c82430d3e247447f9005121902e60e381c307a219e413140a7801a071c0e483c70286029c87691290e260cc444980b9003e0a8414f8cfb1cb20ec444683fd112e23d4476826f11950a7e14f831a86630f1c82a40a7801a029c07d429f836606a44504299810a22aa137c4b7115509a6153809119a1047e08f866112c1047e3b0875512c9029e3ad8751132102861de816c813f) (ReplayFast.packedGroup 6 0x63e2d3818e83d3130c41a41d5863e07520f3c7110005077e82f84e683bb1bcc47b41d9a4120fea0eac7110e12000a0e8c83d19fd073e2c185c6838720fc41b41bd8b0616a42e285410dc106462a185c4831f16048644161877235ba092c06f06e6056208cc3c12269044e0898091011a2cba089cc09011e2bea088c06f02ae362c06d4105873e0fda081c36506d60d7c4fc40f584560a9c3b240e7836215f440d407f846201fa071c3a5211d03860f58728801b003448d40cb801a24ea057c00d0231025e0069072812b00344624093801a22ea03bc00d1ab101d6006866a80e300343c64065801a22b2031c00d0cd10176006889e80ab003437c4053801a0412027c00d0bdd008e0068022809b0aac0d8899a80971a4444d40498406083c70940458b5248ba01bc707000500d61e686fe8063117c2e4402d8afe0eba015c703000500a61fa8d38804f1b8c32786e48023075446d400f8c5e01a48604003800600dc0078fbd1f5a3f24008885d215a212c7494011800600dc00780311f32009c7de8fad002235d47e4400f806e3eb400880031f9200b47db861d001e42b442e884f005212fc350875b01f5003e0018fc9001e384401b8fad239200ac886857908e200b47db804b00220124038861d0bee359c6b580290c8e216c88a803524ca11ac265859b0fce210c9028727025a4772014c00f1c22000c7e480311f321a8435580451f9a1ed434e80290d3501260018fc9005a3edc30e8037001e3eb4708802b00221dec1a990ad0f6e217c8868049109d00b6220802c806b187430740318736003e0018fc9001e18747db8449005b3f14001830e801f003c7cc80031f921b040168011006e3eb40018fc90bee191c02780371f5a000c7e485f710ba42b421184d910b64454008845b088a3f147db872d02c2438c7e78f291ea2013407187bd1ef500b601b8fad00623a4a007c0031f92014c0168fcd10da3e240018fc90c3e000c7e486bf002200dc7d68003001e3f22016c0371f5a00440018fc90c3600b401a804f801e3ef201ac003009e3f22016c0030d563f22008c011022600d40168e1080a73ef4027c45b092500d601a8f8900063f246b4821f044208647cc8fa7009e3dea016c011022600d47c4802d1f9a000c7e480371f5a014c7bd8213042e3e647d384930892116c7db8fbd09363a4c2d980b1100e3b8488a828110ae255c02a8f5080a7004408980351f12000c7e48d691a5a184401d90191f323a4c0ef805304a608747d38ecf012a02bc46f828f1dc100d60018fc9041a08041038e111ef634b47cc402d80063f2401a8f99005a3e2410682011c2234b47bd402d806a3e640018fc91ad200b4027886d1ef60864708403580063f246b4821f040e084c10e8e111f123dec7d3803b00a60442008c0031f9200dc7d680111f32081c7c48e93015e09040fd8ee08023000c7e480111f1208341008e111ef6124c01d845b10123ef477080b11d25004601b8fad00063f240088f7b04323844249886d0892116c7e68fb703ee3ef2008c0371f5a000c7e485f7002220947e686a30c9a3a4c78e8481216900b60018fc91f4e00d417e401180063f2401b8fad1ad20044003806300ba01ac7708e111f6e08847d3912700ca093c74988dd005a3c72032d12703b2077417a85d30baa09fc0f982350129013e3088257243e076c004800706020bd48ec827f0bba08d404a81f0809311c4022c0031f921c9c36086b70d563f3c7cc81131f9a18348d980031f9200dc7d6823704ae3dec10c80768053000c7e48267050601947c440278006013c7e4400f90b23a4a001c0931f12009c7bd80031c22003c794803910123b8401b8fad08ba112c7de8fb70f2a205485685b31d25003e0498f89004e3dec0018e11006e3eb40078fa703fa0b9c21f400f81263e240138f7b00523e640018e11006e3eb40078fc5123e201c88a845d08963ef47db879510ce1ca477084fd0a06126c02c8fcd219e075c40981210512002419f819115e1009e0018e11004e10fa016d0071f99009e0018e1108963edc01d80931f1200dc7d680272276102c7948fcf091a201c88a8867219e140a013c7371f4d003e001845f1c21000e0498f89006e3eb41938003001e3ca40138f7b0c1600b41028ff71f3100b601b8fad01263e24193800f1e52000c02488990bfa0112013c0490c0607fc44c400f80060c9c0078fa701263e2489d8f7b00523e640168027008b4004089402d8c0e3fda013c1ff006e3eb403a8fce80070c9c0078fa701263e2401b8fad004e044c2fe80451f32000c016913b0c0e3dec7e781ff00eb137c2ac82431d250116193800f1f4e024c7c48049006e3eb4102802911323dec89d8f28805b3f3401381130c9a00dc7d685fd01263e243118327001e3e9c024802b037a10346b38d6b000644ec7bd81ff005a3f3c26f91a3024a1564403881102761a742e8876d03ce07a437481d104da1dac3f6829a805b024c7c4800f1f4e000c89d8f7b1f9a009c089864d006e3eb42fe8623037a103401685df0dce192c2e886db100e3c647de402d86161bfc27792270719000e0078fa71f9a009c089864d006e3eb42fe80931f120c9c0248f291132461c0ff880b1ef62194749848100063f3c01684968007024c7c48327006e3eb401381130bfa3ca48c38049113207fc7bd8e931022))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc05a411987d604620eac4fd03a903de0d380f6853308bc14c4673857a419a337c533227919b60ce8d6e8aab06a42aa466b877e25c2334c577115119960cd911083ef1d7c0fb46638a3a2ee20fbc1f70ea231da02ec3cd00ba1d120fbc1f70cc312ac311426d87c209b232fc51d178509b629e826c83ef1d7c0fb465793aa14744cd462f8b7621543c38087054e208a0fbc0210c4619442ca857509be07dc29e865c83ef214c3fa8851105218bc0fb84731722196444a8bc28c5f18bc01046518ea22ff2326c75b17f518be26f862f045e188c26d85950aea14f42dd88530f1214743a88bc28c8f03b4610462f8ebe18ba31ac751163918be11781b7141e27ac4eb8a1101ea286a315c5750f061e1c3fa8855090e154c2dd46238ea2320230fc0c11c090416116810486133b3c18487428c3b43ec6474523a47a014a117c1f7238608ba288c7510c3912ee3a88a88845f340411744298976348a16cc42908c908be0fb83c3099a08bc16c840707de029428883c3080e0fbc30f8523199a117436f45239dae1d441af4511814a16b404f84c70a22148c7828ef30d660aa430d461d8eb6290216cc1f7058614442d684c7099a0b640798ed72302148a16cc1f7058614442d684c7078613346ae8f77014a0fbc91f8405244a0e2448982d9013d148e089875506bd143e3ad8b4285b31b3c704422f83ee08bc05282d917dd08be287862b235a0b640fb83c30d3e08bc130450f85b207dc1e191e305b21a6c28786230c3a1c54365845b04be3cfc291462385b21334666461f8ea213ba30ec4450c6a17a2287d0930c66143a30dc751183118461f590de85b307dc161869a820b07b4082823d076102a615e80a8820b0b640f781048c1f328c61e80a1158518260488ad88c071a1c4f74601a47a192a2fbc5771e5d17ce26789348bdf156c8c145db88d2118c304911889eb08741108e32807b00f477d40b586d60ddc5b0403da04602d471e4039807a00e427a45b3952630b40428a9302e2280a1afc5b3011a0d7a2d9cb3101222bf2272c5b3201a086c2ed40af993e0fbc2d58165032a02bc03d850c8293459c6f38e050292382a0fac1f51f8613947d445ed82ce431a2eec06f0bb917a637180270d3d178e2cc87ab13051776194884119ba384a2edc2031c510d7e0478c0a83ef34042e884cd06be1d7c33c892f220e11cc2b88021096e1d445548c87190214dc2ca85bb10a2214c3c487f503ed0d7e2e883d10cf20fdc3af85d10cf211cc266802106be1d445548c2717fa320458e83bd13890d7e2e88679099a11cc4978589247e1d445548c87184e0d7c62745d18ebe1d443ad8c928b9b14f450d45bf896212ec63f455d85760aac15b8b5c8a1314f451144dd8ea2331a242cca301da288a0fbc57702ba16540b6808508d633641c984dd090901de0fb807689a70f442ae84d30e8a14243a34029845a00a2055ced901563a2a2d9ce3d202e081481145598b66040e08185588b67040c1be837186e227da2acca0506ee306a290c36b16d9146616983548a2719fc337804e8a2312ec25884b7193513be25884ee89ab134c2904019803213548d445098cfa1bfa283c5370a7a28d227bc53d0a6e2892277c4b7193913863a88a56899b426426644df8ea2286a26dc751155113360d981b7091b1d444d5429982c20f1c208867907ee34042468311099a1d446538b3d18262e641548298899b1d44563448d882217840b0447f8bca177438644398ea228ea211c0390cbd10463ad875119950c461988160861f28bc65e8a3682c313340b0830f034e06d44dc430f962e068450a4161884610e40b0830d8b0619dc2618d3d0b8d0586211843923d611fc266830f06220acc1868bc714ee2ba40b08bcc86232c5c63d808f08210c3e2668423087247ac23f8311091a31c458b830f18f5133621185a922ba10e2208cc71177a2a8c58b84111919124e75c874b1d7512361868753194e32d459e8bdf010e12bc6b9447f815a108a187c30f191911de1b780eb0cc9113e1b882e91b1e1e241ca9178889b020c6bc443f897e10942a18462887310e421f8753199511061728ede887f1d7421c4181811e168c8fc8687030110e6645874f1919108e2118c890ea63322211c75f08371d44646440d87a219dc1fb43fd810e196c12543af8cfa19b402743a5a2c63c6a1cdcc8d0e0a31221b2cccb0e0a318a1afc2cf06be363a1a9cbdb055e2e5a193c32717bd0d065b78705173105d61de8174853306a425b8298864f1c145d843239dfe2b1a172c2e515ee02445954255849e09541d8425384a62cf2190cca70e0a3142188c311010e021453b4311978e020c556430f895e023c14d42fd811e0bf41c78d78861b0f741ed8b3c86031c1462c4291810a067414842fd8b4623a217dc0eb01da30da17ac22b054e092a173c67b1a1d0b96046808f18090b7e868919901a90a6e69a90d08523023406b87810f0641c43fa91c51a5d0a3e1e5919a850b0abc8b6426f896e16ea136c10911c9096604683e500de0aa412c42538e0a2c2a033c88300ce091a120c5a922b9041603a8104846b163c27c40998b461a2c04c871921a612b2118c46b0e32026434891e484130e341a8420782f23dca04ac3c7012907ee2c480550e8107de328874683e703ac1bb907e81bb079406e41f187d642120f5c3eb20f5) (q (ReplayFast.packedGroup 6 0x6fe0fb814f0eb615440df41af8f3e06bc3d141bf8532164c2ba84b70cba2144429878910721ca42f88393034a441c26e41a58ea21be2054c14f015212142e881bf034a143a0dfc4b703ee10442a88f070aea16ec428907103ee3c1c28781bf21fe0f9437d82330c3512160a78539015217440fb841108e6483430686830c9e17945b2858f0aa215d42ac85b903ee16b43868877000643a424240a9829e14e40fb85511e0e15d418884b70ba215640db85bb10a241c428781bf0bea43fc1f2808b0df602a430d45598a1e069408583e911c914e60fb814f0aa212dc29c455581d618522a8c533082114e678384110a1e15d40d2810b0b762394429838f07d21e240b6870e89df198c54f44c78ab20e1c7a1441b90fe1c5c4ac432d839a0a8e1518d3a853b04343848d90835f20ec0ae829c829f42640db81f7029e1d4419685330b2615d44c2841b09de14cc2c98575035e131a20dc5930a6615d420d84ef94fa12dc2aa441b8a66164c2ba87390f12214c27785ba865b15d420d8bdf158e022428e853d0f4a1e2425b85510fee214c66085bb0b12154c8e692268613073473e41af8f12214c1374075857e0fcc1e78165045a01d20a7c14f0cf211cc18481af0bc2136a184c14f053224bc2c4893f0de219e423983090ea22aa464380ed0cc219ba184c1f7125e1624517893f0de219e423983d102ca0b0c1f784090ea20cb4184825e865b15d425b85930b76214c3c4860f065a16ca0a7c92f0b1219e423981f70b5a28bc2a282990a7248e43b5810b1e96009488287511552053c6434539925e16240fb85ad0a8a28bc33c84730aea1d443a1853914ae154459c45398cf211cc3a181f7021609940918f4a8a1301bc6a744e7871e05b217dc2fb151a03bc55e439382ba132c67f817101da0e4a03ac4e721be19d403a80711b39139e1e783f6898f14740b8910717b10e4e273839319e90cb6077866e80570d1c01543058e0e2c42136c10d02161c0c58841f7803200843bf801901cf1d44389407d8ea2288a00cc4b70032144400c85d1003216b4263822f0ea24264321870f130a06dc28e87a50fee01f432c86050eb632ea03ed2271d6e162432d85390a11006600c877f0f2a1e3400cc1b7003207dc13683050ea2021c2d583f50aea01f423986590ed218143fa88530a7a0cb203ec07d0ece41dc04580e6860b00641178724803306dc117826d03ee0b0472b83050ea2261400c85750a0e142455d85950aab197442a87870f2629b2284c5750a3a14243c48cb110a61b9a182c26d03ee0b0472b822f0ea22f4c53e89850b2a17dc00c8bd880fb08dc2ba807d060a197a03ec5950b2e320200cc5ab02ca162403e92270cce0062136c26d0aaa1d543af89b28eab155413681f707da26fc1e38755242226f23c8c75b0ebe28622aac26d0a2209b43c8822f13ca021c3bf8a1b07b60acc2aa8a2c8f2309b43c885108f2b1d7c50d479184da1e360fb87592252137a3b0c9e30a3a26a22e6c2af086109b60db826d0ed609b43bf850e84db09b43b043058f1217341824761845e1c9404384b70b3215d43a8878d0f261d843c3910710aa141c2dd478d8ebe2e023b0c38d0ec23a0a392c7510ebe2f0a136c77f03ee16641178233096e15d43a8826d0df508ce32183ed096e1e340b18473241a19643068683046604643a886f90e4a1d6c5cf46438ea2190a3c6c3c70ea2101438783810df214f4692477fa25207da3bdc1011cd11de61f891348d671a54359476d8ebe2c6a3b5c7510ebe2c7232fc65f15511da63af8c808ecf1d7c554476588261d861b99164895b20a42564743835e069452b47398be214745d7472f870219ca287c7510a1d1cb60d787298ea21c3a266c75113e907de26681f68d6f06cc4d544858e963f020fbc4850c5615d40fb462b8ea230020fbc48503ee08bc3a889f50d6e2e9c25b80870e522a2423986590c561e4c5af4729810e12dc1e3851d0aa21e943c48c0f0fee214c2c4865d0e8e154c8e64725810e0abc3c98d330861186e3ad861a890b121484c87248067052401947258aea15dc36ac751156518be3a88bca8aa312dc042850981da17dc0b885530aa21e943d187f71076121c36a84e8890b1d44117862f179607dc28484ef04560a9c84c8ab3247619ac3d187890cb220ec4299227228216ec2c486f10aa2328c24284e88c871d6c5f2462f8ea207dc321862f213226aa317d09903ee1d4432187250a7a2aec25b85950c5d190e39282a7045609a43358659244e45042c486f1145a12dc28e878910a6141c2dd85510f4620ec65880ed0c851c9611789e5045e12dc29e909914fa2614392872910462f4a394c2a916a51c963c1862b0f1219640b892270b122f62389c75b195912d604c8a2c895712ac25a8d228e1f1d6c56646fb8eb631aa37cc75b188d1b5632c86d48dd314740448f8c8dcf16542dd46df877e339a16dc999046303d44d0411d93b608c44d7407d878e16ac1f78165099e441c2c487470e8a15bc333846f00f601f408e82da8dab1bc48a046cf810e412a35bc53d13e914e65208539198d1ace32486e28d470ddc4b5469d810a021c5374699854e0ab45f2467f95722a1c3488acc8bc72bcc3438afc89a706a42f143fd899e134a12cc2b507f905260d0825881cf0acc073404d836a0132093c127029107ce1de81f2816b) (ReplayFast.packedGroup 6 0x53e0a789b881531d7c26e85730a6e0e640548a1489bb15cc29b84dc8ae715cc29b84cd004208bc08f87248ae71d7c1cc86348a6f448426683990eb61db43af9107190a15cc29b85bf09a5186e3a88c0e8237472c7aa410f821e046a266c61b099a279c3ad867117d5186e266875f17cd133632684cd0c3619c68768036869f0d3c494464d8c9a44843af8674873319c41cc861a8c9b1d7c326467593d6053c5fb4671873219c48768037099919c61cc86518ebe1942331c75f0cc50e661cc81a507321d7c33190ed006e19be3a88a028cc71d44613439b8e060e6a258cb91153d11ae1e684b087330e6432d846b091a19861f7827c88d70f0401b8d4508d61ca232dc75f079a10c2235d06b147910c6258803709bd0e663af83990cc2441c32e875104d206cc01b81f70aee05742d68a231476286c51a89e508d6196c161824513a6151442882a91b2a10c2330c2690cbf0f346808d450c850e661cc8751006e28b232ec0370a210e663a883cd1a0243bc6a286590c861a641cc465b8a6614ac51a45318a6214dc55e4657864e1c1c5da462f994e1c1c62b44b19a8a17421ccc22b0cd5091625886e683470f6c0d14089877615f40448399048917be1068ee28347068c4c045b39e463c3c09d8de684772bac11d8b028b4318cc02745518afa0912275c00701f912b6076857b1b510a762ce829c890b0fa4381887e82ab13ac2f740e781d605540738484848f0e0416983150c9649bc316824687f71684256430f982e31a40f28b9c81cf039c3cb42eb8a6a0c3a121c013000e19c20dcc3d7076e0fec3ff815d01d60b3c0dc423b839a2b720dcc7e30f1205cc0b782eb05de1534121823b03710c6e1be86c882f30f4c0bc40dd8e0e0da40878db10fe2037216dcabf107a0c6a120d23d21c906ee265852d03b902be05781bb04820b6c2d3854124550b6e16d90a5133e067437089b485b716cc8528551225247ac37082db033a197a16dc2db1335154637085508c3b1d3c87a461588120fac1c445b38dc2429487a874f0aa1166e4cb819d135915464d5819d137d09060dd80af0482155229cc5a722b9090612084b5a1324512218c59b24610dc62d989bc84e3069c50d41bb8c2a09c41f780fb143e44a44f891a1037509c630a80af0b9603ec50f9129046a27c40ddc9e10c5e28fa057c4b50a7247ac0dd8539096a44a40574249855e347421840af815e27644f6822b054e42944cf8a2304921f646948a1c84930efc041811d8f9e092c32c8432815f196c852811d049226bc2d484890b0602ba124c11d04920f1c2c1843304e226c4244919305e21b6430e4271886619641b88230849310cc32c827106e209244d84271932a092691f86e0823b05fc2d2811d04e210cc32c82490cae1e7c838865c84930fa42d28551049109c62d2817f023a0fa42d285510866196412486571336270c3d283bf1ba20abc3e986e9086208a408c89e6849308ac04682a71a5e1eb43d887890f9e1e1c3ed851d0492034c13881ff132d197e4d789b101ea26da08ec9d513b612bc08e465d93de367c4f4465ba14a10cc4f289f5135619641b8c3bf04560a9c374436186e20d8486a41bb8a7212d48f58539096a197c32d8a1b0e7a275c056899d02ba14743d484c50b9215042a181611426167426581bb1421196e32d87530b06021c15980ad0cb9019637b80648cbb26ac28e87a50fa60edc4e98595066a0e5c88180890cb2073432e465f941e1d4c511465da15e280a32dc75313c914e625a8615225227c430a84b50cba0b0c1e18a1f046a13e448b8679134e24fc2b88a310de214e41f7840306ae00bc04289ff02ea0ef4078825f8f461f9417981cb04bd14e64dd82c30a7227fc8368a3f0cb6282a29cc917146208d44d387b90a721e7a32ec4b50c2a44a432e89e113e208ac15383bb143e273c0e680892132269a32ec02f13fd196e38291a7145102260448d850a3918be07a8a288c2b285c3a98a3e8a7341c438c8a28896b12d407d44178afa196c044851d236e105a25ac5550c5e470c85284b5144226a44f98a410866196430a882b0a711856042857d0fea185225ac62f2386160c25a85a9091202be37080af0b8912d625a865e8c5f19744f18a210866196404390a513521d842be862e8cbb197432fc74f144519762198b65237a1834341864f214a154474886ab0c963a3225ac4b50e9e26fa25ac74f096918be3d287f70c2b218c51545558aaa183e52086058ea62862301c3d104c117de1e8867d0c0e1d222f2c38d0ef20e2a2d9c9b30eae26fa2d5c2bb139115662ac860313e9165e4ce8a1301e227e22cac37b13a50dd6209837522c915663458689145915563ae874f14350a462be82908aa3021c04289988a732e4451544b5896a27d226ec75f18e112162aa85f088eb12142f840e78a921dda01bc037029e039a08dc3e10e0e05ea01bd099036e11d40a7811b006e00820dfc1bf0f3d00de299814f03ee1b543a884dd0e2200dc62b44dda20e328c83682c3170e18bc1bf806f0dbd046e23a814f0a661b543a88c2d023603ac3d1879b05fe2e1a255c751164d121607583770c2911d60fb814f07271d44653423386de0ed41fd414f8ebe053a0efc47b08ea077a0a7d099029d06fe41f8d90829f053c39681f7029e15440df85750822190c39485930a3a1e2442984ab0b75))) (q (q (ReplayFast.packedGroup 6 0x2fe2287c0191659140e00c8c30899f00646484483803232aa210c019182d106600c8be28153311c50083e909c22a4461988d70f5a1e243fa850301d203b461d80a90032133c621853f0b4e10cc32c878f0be612a420c8421185615f424140a9987e14d4054450399b230ac6808bad07ab0efc1ea44e18032311c62190a509bf1d4c61244db833a48ea269ca57158e427c4d54413871a104c0f0819f1e3512ee2978ce689633d2c2088ed883bf1ebc421833c831f15040c7415f81da15ec29784cb0b3e057c0d781df096112de3d985a50e9912c60cd8170891b0ee43d0826288d70ee433644398c16192a1fbcf8b0c3e3a0a1e4c0a50e290e9e3a98c46865b1d4c52b40178a06005c00143238032338a184ce2f2046030c74f42a380322efc5648c2285330064346423b803208ea137c0191d9100f601e80bd019e376a05dcef1204602ec7c542698b1e03ee00c80fa84b31d4c5a140fb925e03ea124c7cf04b1091600c8524805f006401742318032023c0468c06838300640e042079216000a0dbc74f163506ce00c8cb88353006407d41a5803231f2008c22d07920a7c008825a830f1514791410585762e7a04fc2bf07e204142d940378cf20fda010c6a9127100662d6801908d600848908037003214ca010c0190042198a00cc1a5030e027c28786610e5206cc00c41a5830e06a400c4187813e00840d240a9821630cc5b484ab1f8e142204fc09f216e02a204fd0ed006e19bc010c5ad0042027c235417d86de1f7c3ba92090465027e010809f21321ca204fc021078e197404f802121de340432c8643010609242b44021a13200848a4802102fa06dc0d98186836f468416183a7087105f6010912902fa00dc0d981b7133e08c44cd417d804243b48a44021804214cc01b817d00423404392417d804205f44c580370a6505f6010817d0aee081c3af853d09bd081e0be85690f12214c1228206804344a4010407d810639aa010c07d0ca21d7c01082990b2601f449f8679125e340437884730ae2162413482a30a56162c54e826f10a220a425842a3954231bc050879f10522e4463c42699552162c643422f86b216c2010c07d0ca201f439283bb054e08ac117898b08e6008432c8575010e092c3ea87fb10c6081a117c07d0e4a05f413482078ed21d64311417d89b61d643b3417985461e9203ec07d02f2245c11a893f05321bc425d858b0c3505e6876807d0c5612dc11782dd061205e423983c70b320abc0e6817d040d0c2603e822f21da18ac34e83c705ba0bb41848598845f1d445d3407da1da01f448b84f9046a24fc2b886f10532164c11785e1064612dc19680a10a62134c270432d8f3e1e24838885313062ccc2dd43238daa162c3a88ca280fb42648768037091a0ef403e80a1010a1d443d289d3065a279203ec03700f90a961528322830f1d4453e4175811e035c8cc8186824341940ba405b80b604822dbc3bd0cd916ce15f90968b630ed483445af858a1b8a2ccc75116bd162e29588888ae70e7c85140e786ee039a2a4c889146914de52281cd148514ce3af84de8a23165c26e86468a0f1c0c3838c4e89bb03ac0778aa0886313742188afa89eb30442d940df87e2037a123c3c1048d09861d5826089df168c4af40778aca01da266c57b18bd12ae0d087d688d71744347402982ca00a2227c4cd17d102a616e80a888730f4469340778abe01da218c4dd0bc510a62778c6c860b0ee4159844e85f31d4c53e42a58e061c1c54d4255a47e05820fbc703060906de0db86b683d71b64239414f8d9e3c5c571410f89ea40b410d8e4a8033053c08782dd003207ac3978791057e17620f5c10f029e0a9414c414f821e340401b410f84aa0be401b81f7021e0b7400c875f220e053c21484de829f10e40f5814e88530b0483642f9a242095632e85d10b160f343a290ef0cb20b7400c842905420fb4202827d05f2095411483b11ba2027a214c2dd003244ac2e84411a23a344a1ccc2b516a50e4e3818b7483270fd443e8192862f0acc5a8407380e632a46c9410f85ba006408783cd0ebe44a421842a589fa1c448a78002821f0a94087859305ba006418b82bd0a22190c29986610e5215dc2b4878910a619a4122842884ff0b4c1e0827f12510c5e3c8846b006d0a962e882dd00320fd470d410f85ba006408783c124260a940fb80370eb628e2152c411021e0f0416e80190b1646043a283c107ea059420291d1080d0956394866b0c85043e0b0846b03ed02a62668399003206dc2dc85b70b62134c0a74019803213341cc865b0152043a0f5c751146a0a94506410f829e144488390ed078209540f584fd145e164c4c1810f0f5509563a884b71445043e27e8a2f0a9215d40878a06829f1d444df411f877e1ba2054c65b078207ac00c84cd0732196c05484fd0246042c052808d1d8902a60f88037220e13f42d68545024614cc8768f4b021a1d6c587403384aa0c5a00cc2990066006405484cd073243b41c98037029e047c4ef4033882200660198471003100ce25580a9099a00cc87681f689ef0a9c8ac4033835207dc32f9107011a0a9c1f285991a5e1ec43ed91590a2213dc29b85af006513de27b804b0a0d14de2cc8d2f20e2214426982450d62348a255c0a9073212aa26ec4dd0d221a2c5a144dd89ba2cc2255c4ab21da143a26ec689165d) (ReplayFast.packedGroup 6 0x1d0c36a87510cba0c3c0c282cf06ba0cba263c1090da90e96393810902fe452c017836d098e0e1c8b98755074a42643a643a582d603ac1d24755848a19823a8c08d08411c9e36a87530dbd1c961bb807a8e1f01bc14d423987c60b4439e823902dd1bb60418e808dc300bc05086608d3b0afc862426d84da453a2ebc10b021a2c222b5c5d72381144603d8adf039a2bb226ec0870106164a098c4dd028e04c46dc44dd9cce04ec6db43e78a22137454543dd80f603ac2b541ad835a12321ecc3d90a4a0f9c26743d987ba0f6421045318ce20aac298466381da198a2f1c085010e0be203ec2a109be1c9403e85e289bf0a9c26f46898ea616622fbc599047e120a2f7c6f9047e1b9a2e8c577010a15d210cc2191bbe3bbc0ff8eea843308646eb82011ba9086610c85ee841b083480d81ff1ff5083610c820d1fa916c6040901d0f0a38a22cdcfc11c1e04ec7a74561871a1582290c37d0a4115863b2841484131464104435b86c20d6c4fc455f8b0617da209c101082514fe388800306830d041c9c707072513d660884f482a305447a544f589ea14fc09681471e9514fe70581311be9149e3a78b1c87fb1d3c55441d58abe46ea0adc3fd194a056c656859b18ea149c0ea81f118a9149e2d88b25034202ba1fec3fd0ac234621fec5411a31056e2cd8c75015e34642e8810723262c940858109194a31542d383eb0b0646f4913860d0d1214fc0ad86ff23860ff437586ed0a4e49641aa46899a32166c63a85d1020e02bc8c98b250216158465245d180f632b40578d190b622c941f485d1156203ac1de819b21d61eb43c48cff194220bc652865f86ee35ea2e8cd190b36429463a45b19a32166c0de8c748387070c6c84477877211da2cdc75319590c6e076831a8ad701ec0778ac08ac3160c8fa451f83e201ea286c58312cd13de4e6811889c31a243458c5c87370e6c2838c8c86031c0c180440b835a0ee44b642f985f216c4205922d14890be627b85b10816291417c8a7109c220bc37044e18b62150427041918afe0642205c40b09ef29ec3a78a7c831316941f48f0d0311102e0bf840b09ee2662205c5b1105e102a27bca45034229dc0858a7309561ebc3cd85350a122962270c5b108161b84522440b933229d453e81a1090a29dc29c85b08113102c044446f847606742d881cd0b15102e16081a882ef0efc0bb824a85ab15dc0ce85be8127059413d82d50125022684c81a905861c942f182a10a561c3c0d5837f005e113c0e6808921da14c2168c1ab01d60b4423740db81b6418c0b743ad89721f22192c52b0bc61c3c0d5806f005e113c075837305373c6c70281d70b9d09263c18397071e09220b4c939072e365a0b3c69d01062a0207cd10700f502d6085810d161d011e023850c80b3443c6958cd7025a34da023c28105120af4160829b21360a0415e80b507da0164023806112fe1c42023d0dd01f2011c40484f681f305940b38cdb02c603e40b4804710120c940d5859a82d3058c0b28a4314ba49d453340f982c6059457089d316a629b44e58b7480b302d415e82810746058c1d68165251e45540b4909b196e016412184f70a7e03e20b4c5670ad605a40b2927f0a3d0c4e27d8312816b0b0415e828905020eb40b4816507da02d414d908706950a6e14d800502c6159c2b081650352171c2e28459081643d432286a51b55102e6a98d611a621c9c1068d511aca102c66b429b83520a840b185670ac2059404585c70b8a12a422c84e11ac635843558b9f16a229ac14d8ade89c3058c0b2859b23561d3c0d08ae0816b0e2405a40f982c605942e5861b0b7e03e42dd40b585020af4270816502ce336c0b4907502c60594192859b0ba202d466f45d1829604cc69f43259aae335c6a983251a6d0a6e041829a89c305a40b2907507121382286c3ed0746101a27bc9a320862732270c9a3233a273226fc2a90ba1122e2f081a888df0b3c0758b9a824302142be84b902410e9e1568772840b3f641028e1c839f0e7c6d040a99f7e14047d9407b8cbe02a458281650b52160c1d38c250dc2464c24491bd0866073c915882f0a1a01ec8b7848b08dd136e0b58c0c81531384548819d188e02a426f4349811a0f9426d8d1109ed006600c83488e9b00644ae430f80320c3a057c019015d0d4e00c83528e930064418474380323a5a39cc0190fb9074e00c81d283f300640fc436d80320db2396c0191b051ca600c89e08e4b00645d2471380322be2387c01913e11c2600c8c988df700645f846f980322a5a374c01918391b9e00c8c528dbf006462546d5803231a2367c01916691b2600c8a308d6f006464146a98032331234cc01914a51a4600c8b228d1f0064586468d80322c0a341c019163119d600c8a168ce30064639466f80322eaa335c019185119a600c89fe8cc7006461c46618032308a32fc0191885197600c8c448cb700645054651803228fa326c019134d191e00c8bb28c870064575463580322f3a315c0191791188e00c8bbe8c3f00645ea461b8032273a2f9c01916cd178e00c8b5a8ba300645a745bf80322b722ddc01916e116e600c8b7c8b63006453c45ad80322a922ccc0191595164e00c8aae8b1700645474577803229a22bac019170912f600c84bc8ad3006455b453d8032316a299c019171514c600c8bfe8a57006454245258032)) (q (ReplayFast.packedGroup 6 0x122472c8e8700b60b9424e8e7702162bca1dbcb57095e2d6207ac0f509be2c5207ac6cf076e2cdc8f583b7166e2b9c876912916422bd459c80f516510ede3a78b3883470edc0d144e7897e4402271c6eb0b4103560ce80d4874b15fc1d285c889bf1d4c59c41f589c607d206ac085011e12bc06a87810f0641c43c484dd89ce235a263c1a7033a11dc15c8a5e894f2c4c0d88a4e86a70d4c1dd82ad16a90d4e1dd8b7e815302a47a641758b4605d20bec3b502f905be0b78352848b0e041224439847e1b821d1c3a30b350f9e1f38596860b06c41824261873e098203bc56d00ed04a6318843880bb04a402e43638a1a0c1a0d7c579035d0d861b7836316c10d6e1b0835b1391128e00984ea891b129c2a984a2816702cc7068fb9016e3b6a059c48d1e0602cc725448d819a44c201ac747006a1d02245d22702c111de553819d163511be23782d4802f005c90d444f845a0f0c1f683b08083119c23484bf0081103e207860915a1103e046808f16b1059e0b385e317450d7677a8e35016e40b2035c63d00d6169c860403d807a02ea184c30906ba37021a7d11f069e357c72f43e384da37da1ddc2b707750f7e1ef8b4b05662dda1efc2af056e2eda0c0cb7f16ee2b545c0818116f10eee15c82a917f50e962e2845120050e8e1d1814d026e37ea1d1cf690266393a1a9d03f20721ad481242f38862042c34b416f85e605bc81142f38d861abc81d42ed9eaa0d620c1c37f06fa2dfa0b7c6ad205104a62c18306800312f43a48833000204a2092c16b046a015203ec01b01d606ac0b58235005e1dea02ac16b035600bc00d80eb06ee0e8c1e3826505da0ef40b787a30f361f943508589244e1d1433386f100aa0bcc32481251cde39cc26f807d06a617e40f78159030639b2092c61900360ddc1de80eb035605bc3d187e50de20bcc26c879b09da13c41a9812502b23af4759909d238d0d4e29a87330e423a9475f870b06a50e8e1e38e690202162491387450dae13b489943878a6a1a8a00dc1ab005e140c0d5802f003606a42f990ed0cd602142be816b095e0e1c3378917225203c42278cd901220aa48324387835621cc91d401b8356006a1bcc5f101d634221b4ceb1019240f21aec0cf01823aa21acc35906fe0dec1b48a0486b314844e3434f816e02c46e1433580d23ba2197c7530ca10c8e32887530ce90c1e1838014861f42648784307805e42640f890f0837f06fc67f42f5893a3ed2177c0eb0cbd0a46156829085a302143b1411f866a0e5c08f429189720a42167c3a31a0a1d1a151c1311ce109be27a80ae84d707bc162425d84ba0de41b9866084bb16e41b785f281e30064326866901e21b2200cc0190cc6162a122c2d307d60d3a11cc5770be614cc2db85748397072c11a8e58802b06a400a80af224202bc11c898b0c9908e605790ed0cea196c334835903620e1c1188d0b0e5108c668080ae845f0ed41de85ac83e70bd431141cb84621c4c048850e838308d474141b98ea606ca08bc2ab0381005684c8014803700bc3aa40158036045c0d490f1005e00540e58245039643c40dc86f90c8e020c39c84768373072c34490f10352072c11787ff0f120f5c1b781b9091a08fc30f862b0cee23820e5d0f1005e1b7c31185ad0cc20eec04182a305a10056878802f002a1b7c2d6866106ba03ac1c1870f0b710056878802f048a43c4017836f21060afc13582330ffe1e243f1893f125e340437885890bde006400a401b822e06a4150830721e208e413782b70556072c00d85ba839700bc2f9401b87ae19e41e8801b03960bbc2bb401b859e0f5c33c83d1003609740f9852a84df19e41e890f1005e1b7c2d6866106ba0b3c137852507be0bbc0e5825d03e708a43f48b3f03e50bbe167835d081e1e2a137c40d003619c40e58550847343c4017826f05de0b3c19186230b5a0eec0ae808301d608e4267430784d2097a17ac75308310bbe33082b30cdd0a760d280910a4909be36f82b30c8d097e191826e846b178c26e862a82870a743f88d88822f06a4187802f0352050c1878117046a24fc27c86f10ae2097c24586990d1a0c1c0f9425f8352045c11a82c308120d5c49f86f121da19e418786e70dd21be405080eb077a097a08bc3a50456045c84c86f88457426417c4117874a0bbc0d490ed0456045a177d0990b1508ae84c84dc822f0e940d48143065e0fbc08b822b098d045e84c83bb06ba0b3c17a86592282489c37885890202006467982ef19ee045c3f042f587de0eec1f182f5098f022485c43e3a1da42642c983bb059e1f343ea87fb0ad2218c2a6854f022f045c1f18598865f06a48769129065d0e960d490ed061e0e9437386e90c8e02843d287870a7a20142dd43a582d606a418790ed074a19bc31580a10bc615f43d287a30fee1f940f986f1228219644318634874b06a4876830f074a19ac28e87a50f0e17cc4028502874b0efc0d490ed02d613741e382cf06ba03ac0b787a30fca0bbc37887450b121dea197c6430d321a3434786910e2608ac1538087077611cc906877d059e0d7432c86f101d2482a187c32f03560c3a197c2350bc2172a187c3c7242643b484c852b05f216642c9818581ea15a20a1c1a9074a06840c29129005e43b418781430e0a113c8d38502861f1b9c37d86bb0f621dc45c8853c830b068489484c7005e) (ReplayFast.packedGroup 6 0x12fc26280af018e002c0da81ab0023146c062400b817a00542628179018e08b4150800b002216a40cc4011871602f400a84c5001602041ac8ed280170e2c05e8015098a05e406382a10016040c051809d01360042081c0bd002a131428d80c6801702f400a84c502f2031c11682a1001632dc05183cf23e5028e05e80a30029002e08180bd002a1314063823702f2146c1fa809d0015064e3fb82d0818b297c15c8aa6801716a415081950326002c2a08fa107ee01b422e845119520a6c7d180c51f35064e40483f6818b189c7ba40bd858607e412f81d3045a03140c9914b05823b4c05e8f9e818b0b0c0e9825f03f20a8411c8809061203141604239845a074c0048007196e08e4654801104b60e0c1e790f11a0d0b0e3df82c285ab0b5415b82b914310b562d589d085870d641c581610e220da41c982b70a0d0b0601783828553272415489ea83330fd443e819884730c24008838282070d6c08182b706c1064e1508192830347ac17c40a3854212fc26280c7014605e40c082b7057208ec58d8aa7189a056c1f08d9f0cda1eb41d987f52116196416841818146060415d815b16e629ac56f8b8d07ae11aa082c7530209020604082bb056e08e2040c23b011e020458d423b96f20ae463f4239971a023c56f420b85f20abc2bb42018b5a06ec35b406580ca0d8a0f2ca5f055229fa0efc75316a5072e5b182bb056601ec8f58b46807700ec0e741a78c0619e40d4418d894e069c0ce8a9e830b1bbc38641798aba0d4a08ace0709fe382a066c7070e0631aa063c0c7056e0ae41578bc0818f031c15a82bb1691031e18b8b7e817f2dfc5bc86871701028e26380a3057606c452a40a3898e11dc040c2b915a9003e051800f08ae05e2007c0bf001e112c5f0400f9fbe03340c2800f0102031c7f4849b085e205c3f98fdd0d62033404084bd08f63a52063cfdf017e033423081851fba003c0408fe320023f9c0638feb0e621c6c2fd8fdb1fda201c08a9115226e3f42063cfdd019a020405f846120023f9c23c85fd1fbe06140078fe30c0e172439b87211fb63fb408a80c71fa2136402b886f0839061605f8fe30c4a18a47f68fd1022a3a62066c45d02f1003e05f8be1017e3f8c29a852d09fa003c066844b08ae3f7c27f85011fda3d4c31686c9015e161c0c6400f817e3f8c27e800f017e3f8c29a80af097e020427e81851ea614047ef844b1c2a02dc4c98ee4830b02fc7f18535015e12fc2c084fd030a3fac3988fdb068e451c091418589fa21d2066c179017e3f8c29a852d09fa1b2405784250b0e061431680cd1ea606360c68e98819b05e405f8fe31c2a14047ef844301990636870834709a213ca0c2c0bf1fc613f4007cfed10f213fc7a9800f1fbd05e605f8be0818f1bac18386fe817f031c22d80a39c2a3dcc05f8e9480c3029405180612325031e0408e95018e3dca066c081019a3dca0b3c74f0eba31da0a7c75309061d748f5815a8287066c177413b893e126c0ef818c81a738147d0813b1e8502260448f6b02663942044c003029a04dc6fe404b8a6a1422018d0ed0062034c04482c30096426400a80af024a0be40c285988063034c01882c3009642642f18307002a02bc0788101247e0bac2a28e7081a706f4018c2c3009642641608031029e050c0bc81670bc6103c0698e5b1a5a464436e4167898a059a0a1c14f02ce0b0c02590990bc60b04052840f028636d20a7c1670586012c84c85e30582053c0e5843d03ca08046e18497237908062628dc51b8e11e46e686d71b96119410592591b7d07960e58167058643f42ea85d3232234b416084c50d3e1b720e5c167029e00c4161804b2132178c6de8179108a13140404179858236ba0b3c2c321320b042e580a50395034e20785e30d0a1b343698e631cc211f41db84af14c62b641a48b4c806300c4161804b2132178c16082a1014a103c0698143098a39842578a6315b22d342be83bf033a23f20a1c40f014a178c0a184c51cc1050e2f180cd076e12bc5318b8f15b22d342be8d4b2165034e04482d5005e16fc39682388063012c16082c32132178c069814f006213140bc84af028602bc84c82c102ce2a0a0bccdc71d6a36bc10082171cc23a6c754811510da124c1af4031829e0b0c02590990bc61b6c36b80311b8e373423c8dc508a617220a1c17901a60b0c84c80af0356068429b8a4703e229240f28367098a17243df854314a203d40a18a5682f3034c0a782c3009642642f182c1015e36ec26281d71b5e17247448e590a8612bc04680f50bfe3784527414f80de02ba069c2c3060e08ec84c846f0112023402585e305820b82025d09901a602bc17282c30542053c5308b4b0aea06ac02581bd15ad012e0258b86829f0a8416182e501a60244057806f02f20f5416080a509f2053c2d18149095202bc2768dd30f7e075c275805b0b1913e605783d509da034c16080a5248e0b92276c1ab034229321eac2c305ca02bc0de817881a702bc17282c305820a843848b83178a01bc8528aab077e020c0d580d3163e12240798dba82f318ac11a8593077e006c0d580eb039a05e41ea44eb955a329c5e38c97033a012a172c2c101120b948528a8085cb05ac05781678356059a069c08d01a623f43c085471181059e16182c102ce022426287bf0b923a2405783b700de36ec079844903ae)))) (q (q (q (ReplayFast.packedGroup 6 0x7e00f800f029a319a00fc01f043601220a6c1fd042a388a006c6e3001a119201fc5ed01fa00fc0e740fb8a6a3d2a078c0f1029a2992078c06d01a604e40a840a18b06170201bcc870d6e47ac01b409b877e0eb201bc74f190900be1e891fd0e8e0ebc37584d4805300c4203401b8bc62f140418aaa803304b473c4011803206a41b683230036133c0da8011083200a401786590cee120c08f9099014100be00d801108320c8c26781b5005e0db423980a10106053a008c037035219e4008896301410046191801b099e06d4017865d07b2108415582330ffe1e240d4801102d623842fb403783520f4401b401b86460db484c801b21e200bc1c6829b00de1d4c2dc40118352004400cd0990031021e1da87990f361f8c40081d8802b0c340574011860e1d541878011002a026c84c820104a900460c1832f032a0054183809b01de0044080923f02c214bc0c34011832a03bc4c5858f07a603ec3a284730de21964008817d104e1d4c20c84830af2021c43181b281370c1c84c87d106da03c4080809a832b1d4c35440898112000a0c9c28f060d060e0da832283030c2c8c5401b803602820bcc5051eb905b6381862e829f0e347414125893e126c76a40e78336042c2cf8535028603ac1bb838701ce0e543cc871705c504761be81a2822f10dc85f834c820b1d7429341038de20d8a07bc74f190103360db8b1c818b177c2e98b65006902fe0668364815b03b40778a4681471e6c1c3401b81d6006a050c74d003306a48768018813f00c4204409d815e43b403e40918e9e015203ec0550e9e01d602a86050352429403e807521e901f63078055035242944d48075137a28ac11891f913c61eb404187890f9e0ba451991bd08661bf432c807b0b9a274203ac1bd0351011e15e83ed045a0f0c8798047196e422c12d887b23dd01560268a1b00ea013450d8055137e194405689ab036216a405791210a720ccc3d3802d140628ec29486f10a91015602a823113c901565168055009a286c1ed80f720e21ff42ca831c80eb1d74520405584e201360578a2d0462279402689bf21da290432890a513560efc0ce8083056a35e449c8397023a1e0a026c1bd0ca100ee158803a8033006400580af21e200bc12e838d1f3e43c4057802f04ba0e340e0804d095e053c338404d8372069200cc031003100ee0e6800e8017002c01884c50033029c00a400b801613142608019007601340da80ae809b131401784c1015e0974005892b03d6006201dc4a90b7219c40d2830f015e01bc01d829d0a4a013406c403b8b7201bc01781a503d600ec341808f1c06333c768403b871a0fd42dc806f0cc20dcc0b18e2f00aa0f3c03a822d1b360ec401d880880ab19842dc862320120a12026c78123a6133a00cc4c521e21314017800b098202bc12e801903823e2c15f86d91f4a3a0c19280af0ba201bc702845101e63e6c769848101221c2200cc4c5005e0e32005c04d098a0a8400580a704bd002e026801909821314005826503f1002e02a91c321e200bc15083f10d3a16cc05791c30016097465b8f6f071a0fda02ac3cf013d013626280148033006426084c5009a0054132809d213208d4057805500f9027684c852b054e08aa026c4c5002a006484c84c1098a1b2c85080af041601f484c820b024a02ba00cc6cb0982131402686950d260db423990f1005e02bc23981fb0202006404dc38d1e3501362628117098a130414c8531009a131429281a50d96133c5c8882b0f1210e423985ac809b09a48784029899e0acc20c4011856607ca005c04d0022027405180bf055e01bc00580c7015a0be4076837f0a760bfc673879907661e246a28cd907bd002e05f82b7013a146c00591eb0189002e04d82a100160984014400b813a47ac32c80bf05720adc04d804d02ca002c340833702b601ec05087a5032608ea05fc09d0022026c026800b054202fc081851b14be0594014833716c61ee43d287f704c208b46b68104820702fc04e8011009a031c5a4810314be020c17487a50fee160c0b68b6305b614e40b0416d879a44843a3810596ee19641688b78820702b404e40bf8566077c04d816500160cdc04e809b0a360aec0518011009a47ac535807b06de160c01483d1059a488c17b40a3813602bc16a80a313920acc20689c08147027404d82d5015e130c15082b7055e275c33d82e70709027604e861b056e19d204ec04d005e097c00884d90136002c12e809d035201d42bb838d09b5027601782b700de06a43308075045e16b491f84bb02c1004604d804d0016027415b801104be00bc33a81a900ea0974330806f0b5a03ac1c6829a8023027415782b7009a00445dd89d7220e01bc0568ba90eca0e3405182f8817b05b48db82d08023026c28d822d013a0ae415b804d001605948f583d1066e0b5400885e5030601ec03780a381d60a6a04ec09b009a002c0b282a1013a16a40518b7b015a297c05e822d23d600a419b86031ada2dfc5c081cb0cfa2ddc1de829502da022c3cf823b017e0fea05ec02d018d028e15981df013a47ac082409d81360a8412f822d034d026e0fc8b4523d605e2040c53b19cd013604081f9168a146c02681e503560aa2040c00b0102097c8788075035102062d48081015e07a416a4081836a06ac00880ad14be0abc0c040118022031a005c0bd002a) (ReplayFast.packedGroup 6 0x38ba077c21104ed023609580ee810302bc84c808103562aca040c0af170e30b41b9909900de2acc075829b037a470c59380af06ae2acc5c38c2d180201bc07583bd011a0f940a9810b194e05f40408ca282ab43dc36286c11c95047e30684e2823b067c29f40e7854a067406ec1f704a502561cf906080f307cc329809480c301e413d8060810f1a5c3838703017e13845fa4045866e031a014c02906622aec0d58a2c80530274043817f21322aec0148cb109fa14d408581b71e96048c0f88c35077a039a014c1bd166200a40228c5d09b242640f882e0808b0114043c1bd1661011627e831f0e221c1c0018029833a426455d40118022011401880291962021c61a906d18ba096c65a8e1b22560fbc6058b8f01ba2cc2043c2dd008a00c430a8045006242e2022c01119020474008800b023e011455d801100aa06d41be828b0a5207ac89087a717a630d437882b301d6021c17f8b8e823f004402a811d032a0a2c0058b31023e2aec0d3822f196a0c6c0aa8cb0823f262c08ec11f001601140578011051607ac0a88c8117a62cc418882b30239047e14581b7015e0984008828b03d605446408c9d15762f4c65a837d05660b8408f80f98cb2097a008c2e9002100a60db828a8023002c00880af032a08bc00880af032a0a2c00580f9144a05540d3401182be1d4c58980310052002c0f590ed15ca004400d8ea1055e2b620afc25b07d2057c01482ab034605843a98143054604da0d1c00b05cd057e01482ab149e096c014800b156a1c0c0fc87530d0a2a7c15f90ed03d607f443a82eb0036124a09bcb1318f2121463d40f980522684057828b0a52289c04e84cb250a077489089fa805300a4068c98b015d00a6005804501f200c40af83c500520fac09b81230e220c0418885d71ece03447af40f98ea6068c005822f01f20582170cabb196206ec61a42a3a20e307a145c00b030d09860da81ab153d04de18081e681a7061c07880d304c204dc22e87331ec5098607880d3030e11743998fa281a745d4069420d94da02145c3413f84c21804145413399022f0c5548c93082e31da095c133025637ca077cdfd027e3c52058c449036e0544294820d00160dd40b0842303ae016c00a8e831f3e3e743be8f1b1e8602c428283e701de042c26f420d85d212d2077c4cb01da03bc87c8a4683f30fa425b886880d301ac860806906a9079616285e88263473c080401982620a8c00c8dc883670b144c441af841a0b8a0c6c2e1000500b60ca81f880230bac05781ab0ea6063405082eb005a06bc58981b109b200420d7c4a9006206bc58f8085015e06ac0b887a3107607f412d86f1099a2caa0d7c20107de10240c38107080e0d5c29483b3015e06ac8d2402d831a12a40168b1f192a06cc0fc402d85d615f43a9818d014202140d78b1318f206c401641af85d6063405084a9006202bc0d581af036208041f7802d030e386c083852908ea30ba0d7c1ab006212a407a81e5036e2cac29a910716023a8c1bb80cf06f1004684c873d014212a40f5825b00220584294859d0ea631b463c81af08510bae0c690990142293c174c1b103a5063684c80a102fe0ba40c6825b02c207ac3a984290f3e41c443480ae80cb019412f42e982fe028425482e7878e00c490983c882bf068c11740f981f2011458940f98e0614d408581a1090a43ac63c87af036e441c90688430ede307c378833d06ee1cec21681890c8201b423440a184d20b9c050909915710286173826909520664050822f19650286173815b0afa09a40578cbb0e7a0284597815f07d232bc33280f881430b9c1348cbb037a1d4c05042e7897209a43a78c9c84d312bc13442e5817e000a171c89d1c310b862da8f4085ab19fc16a82db8e9e2aea16ac6870d162a2214cc453030d07560ea81ca828b051414c42cd87160d641a742c386222b1a160c38d06ea381215fc0310dc50ac60ca81a6853338f414c8e08828b051479b814b1e41051609f81451f3d076621381d8855706840d58a4e855336648ef4109934a042454a42a7871a14641c5429d83321d1a084c10d021229420aac67702aa1e9a073ccb5157630d4073805484a3094469c4299828237aa14acfbf09fe3eca147c2b517850a165e08083154d09c613887371d5909c675e87351d5509a6259815a84cb0b4440f882720e21ea426e40a18142056c2598c6c814312e42578c7e80230284008402f805e0042130c55f0021097e8588010802b0054008425d874a004212dc5390021095690c80108477139c008406180c20042035c06b002101060208010831f063c00842398fd6004211bc48f002108d68fe8010837b06f400841d583aa00420c8c191002101160228010846748ac00842318f7e0042117d203002100b60168010845748a4008421b92f60042105d1bf002108068c9801083fb46f400841fb891200420fcc2f1002107ce219801083d747ac00841e9908e00420f2c78f0021077e8b4801083b3456c00841d3a2ba00420e7d161002107368af8010839742ec00841c18b4e00420dcc5bd002106de2a18010836715fc00841b18b5200420d4c4bf0021069e2e38010834b171400841a38b0a00420ccc583002106562c08010830f172400841838eba28420bec82f002105462a0801080bf017c774414f89e2119a0a6c22d23e2422a024c43f0021)) (q (ReplayFast.packedGroup 6 0x18c03a404580920114021837d06d6013c3a78c4c8093010c022872b0e460d5c031807d06fa013c3928c8b0b3a441c1b18c850dee012401181a1090901266458193009201c4553407d80c6010c03a4063808a015e3a7804f00a9014e3ae874f17010116021872b0e460d5c04e837f06d60ddc02983eb242a147c0de874f013a2e64536874f16d62b84883859f021601145ca4053813a014c635807b18c6071c2ce81bd220e02d40228c6080a71d3c5ba405183a21332021c7350e561cdc028805303e607f4021887502bd014e03180af06fa014c03e81b7012627f431c800b0dd6477c37180570e7e15ac37f8711002202348228da32092127c03f8f00811b004400586eb23be1b8c02b873f0ad61bfc388808d20a23694250807f1e050236008849d09360232049d20d06c604041f38f3a811b15ac388800b0dd6015c8ef86ff0e7e1b8c7858dab00ff14544308779014901f6005904d20b2004437589fd23be18e482b849b208d018e33b87a700af1bac00591df10ea1b72028c06300a2015c05740518e6a1c8c031805080e3041c022406386ae027a02bd12106e9014602880538c9201941ba40518332002c00181350282052c0d38f6d1e7a39540d88fd6805b0d64027874f06ee1c8c39a825b00f6066412f83cd005a1c2c029865310c2008c0d08050805b0f3482a81990382069c016800280a306640e081a7034a000c285870b00ee11646b0856e809f0df41bf8b8080930fcc08d8818808b070c26640438c9e047a016c00b00fa06ac0da83fd154d008e066810504b1007e0fe816080270cb45254005845607740d1801f000a004a00ec74f001f06ac0d08a56800b06a400f81b703ba001400e800f0046010c6b883810059010e21e8043049e0e0427b4023800a003c1f5801d013a109c0ee801f03460b640db8045050209e415e81ef03da10f404b846d1a060464198807f0202008c16b88b707fe22f405c8144808b001400e80311a020b1a007c005003a00c40a8809d003e0774388800f00920af434d922500890126002800f003a00c4163828105060544388809d003e0774022c06f006202cc10380451c12383c35680be808b07ec84c80e7040d003e00281510e220074018842703ba007c0d182d9008a0fb415e843d1ae2088c1c48a5b001e024c0f4400f9ae20e24388809d024609f40fe91d5001d0116163869b038a18fc04b403d87d641b485e8100805b184c0fe401d83ba334a007c0e70119001600f81dd005a00f40028049001e04ac21e82750039003e024803d000a003c1c6838b005a05440b081a306864784027804522160632022c0450775013e0b1823d228a07b41dd8d54809300f4007838d084e4754181920e807b00b4213801f03ba068c0088049007a35c460181f7035e16c41c5838d0796127410c80a500e21de413d86e2807b007c02786e3009e007c01e404f884e06dc0ca88b3006901260f5843c807b077410986dd05020b34018867b04d6018a00fc1a908a60752009c1a908c90016007838b071a0b4c0d482c907e20cec0ca856d000a196424a400f83ba06a40c1800f05920b2c009801f053227346b883370085007e0c1800f05920b2c0ee81a3009206a42318465040a0cdc09f4013850607bc0e2851303b2013a007c0510306004c0d481dd043e0ae400f80e1052600f410a8221001e04a41ae401f843e0ae40ee81a3003e07bc0f6823d00ae119430b80ee80af04a48da8885001e08546619022803f0fc45d0801f01be0a5c305862d0391004e02881830352077434d80131742139400f860b0c9618b402b90dd07e601bc06780b7043e02942ac8ef680af0dd41844013830607740d180490352015c93790e7182a004c00380c306ea00f2061c2d3205e0c541e580fe80af1a6c02881dd03520eec10f816f1d4e030c0874051830607740d181a900a20dd402b81ff0406176c0a8820f042e33bc88c8154842f06a40ee81a3030601441ba81ff0406176c0a8820f01c20a4c16983f103da0a342ec823d07620f2c10d80c7228a380a107c2d305920a0c14391df0699080e02b837505a6080c16482cb066e0a7c0b192808407080c10784e5021e38cc09483a8841f126c35a8e30840738e4107821d0406388472981291c5907fe1bf837b1421015e1bf807480a3060c18f81dd034606a471e8e3b00a2391402b849b1c5e1ad415b8c7e80a338ec71e805101c20a4c01e40e1974245fc00f405185920a24141826700a2376c712849d0c5203820c1c359042e0b240c181dd03520a241a74183842e0b2c1ac81a903ba068c0c18e3b206240dc0ff821f80de01d20ffc6ad0d4e40cc81a82570b863fbc0ff90148307085c1ac81a903ba015c03781832076030c757418380ea060c34380548307060c03a4057859206a42388e3d1c8a126c31080512272205c3f986b10979014602b80511c4a0a046ed421786b206a40ee830882f340840bc902a8427057c68d85ae84231c0c1af41dd8352061c0d4819508aa0772102c56d092208da0c6d1450319077611c8565034d068e0ee81a282a70f7403a412b82a604aa0fbd14514b5077621d822a803b451400e41a3839615940cfc1a9056105f61f18e4682bf002c15f41538b620ca442086c3040904ae2ee807481df03bc855800f042a085c71a40ef81de385c007821f1fe503be0778e410426) (ReplayFast.packedGroup 6 0xdd40638178804700d40e081b108220054009835100a6008c034d14503420342011c035002607040d8841106a2008c0e080690ea60e6a034c0350005014e01a81c103621044009816100a601d405a80bf10e23d92029c74f0045012e01181b10e9e455a01ac1c100261c440d88411014a00d41f88f55001232dc88e80931012426407e84150aa900d600981c10e2206c405280090ad632dc011856703de07b41408f6f24de107c07780530ea62dfa011c009005a005402a81a1004601540e0853502c1008e0e08161002a0154085802300de01240ab808f0f2e222c640402380a62e7a00ac0090362008a009c1b1012e027c8a280350372012c0348013009606c400a8370802706c407a80130382058438180030e7a06c42c8855b02ba1d4c2bd80ed03762c4c57f83cd06c6032c378830b1e4a477424c8f2080d3025c0d8804b01ea027c8a281c102c2295c58e805503760ee4583810300a1012e0d8809f228a025c0e0816100d2015408580891552134c3d7879b009629b2044c1c102c202346438cb107b60ee40a1875d0cda30f46639121194501a601a81b90a5206c404f9145012e07040b087030006475c3a98069021607e409b813b1e9101a600a8554806b061c0d8809f228a07040b0800b035202bc01a809b004500d6034845d006a06c404f914503820584091834700061c7c14a4069806a06a405781b1013e451404b81c102c202c4012812308220d1c8828088806b06a400581b1013e451404b81c1088a02c40918411067e0ce41a380690ba6177c2b3855b018a00d41288ccc816309bc08080ab86160d8a04fccf10719026e08580fa812f441c1c640898006045405584ff028e3c7a039c563126a11440934065813a080400e826d1bea01bc1a0405d81a63e82018c05d0e9e00c403281b719450196018805d0e9e059c0de8ab3164e02340a88ca6806301743ae874f005a19642f184b900ca136401882f902a20ad455485e30a5206f41618a5702160444536406580ba1d3c0db806500de2e52032cac317b20ad404d405d82b619640a881b700ba2b045628acd0ea6121455381bd14a901760db85e3005a01745eb851d0f4a1fdc1688cae80bb15f40db81510a5203b40b8879f0f4641c43cd883b02b200c405b805b0996058466581bd21a22cea02dc97509d2040c03d403182e21e8c41d87a50fee15f424385570a5203b427486f106c61dea00ec711003a000c04e8031021a042c0d59099149100c618881ab0211007604e805b03ce00c484c801c806300c484c90f480b71c44091805b1ece3d7c0648e7a80b7048c388809d1ebe01747b6805b1bfa116c3998f6a80bb117422c808880b7030473d400d82da0c82004c00922520032013c28301650036004800d071a4264008800b033201941e686950d660b3c2f2827b03a606c48a28187012e11247bb400d85d242640059145030e06dc00a800d082601bc05882c0801b42640058231228a0044004800d0246104401380970d261a5402e405983ae016a006c00b2132061c118914500220034667844900e60d647cf8f9d093a3b4a006c0b92132002c00a8231013e0024006841507e2009c82d897f0126119431d89fd00b102e684c800b030e00540db8231228a027c86684fb001a009c232912f223a3dda02cc0590c2e0c62039c00907e2416c4bf8f5523961bac03940b3850242fc04b409f813e111c145409fa132004400582e9228a0a2c22f809f012e1b44796409f85d20a2c22f9099002a05440db8649196e447420880ff00ca158204bc5e7024a0bd476f409386ae0bb41ba402780120fc485f802708220cd40718116804f42fc00483f10412455431c8184801b0584049811c80130a2c005809f017207ac16280270dc61a7c006800b0172027c0f582c50dc603cc04b81b1039e05440eb85df09ae18cc06186e5168a00b40b281990cee02ec2b780b3246a0024867400d801602e404f81eb058a1b9404b81b1039e03342ef85d3001a10ac64f81b2819b002c05c809f03d60792061c00b0172027c0f582c50dc618dc0f240b98c92117c016809f001607ac03282c5071a0c22059c38b07e60a9a04fc1bd012f0294005809700621c5204bc4b501660294008800b033207ac11782c502c2027c1548096816707ac5a2409f9f223b4424f8f94812f029400182111da1024e1c583590e22048c037817c811b167c085853501da15ec20d838f00a2469438e81be80ff00445c6407d8a6a32ca038c71105c9018e0088c7e80af2cec3818b42809f145c861404d998e324c1318acc809334842fa40459a821d7407b404397ca0acc649402d8086096c022802d00ea0dfc1b58b72805b0114021874f009200b42aa4049809a0dfc1b58b74808b010c022874f0092013491f837f15c20124022874f009a0d5c1f5921506fe29b40218049008a1d3c026837f031e0fac1ab923f009a48540078b8f03e619641328b868093015c022c045008601240168a188093010c91f807506fe2b7c03a835707d648541bf8a6b00ea0ddc03d906d05420b4c1e08043247e0d5c1f5921521ea0dfc02280490e6a091c0f991070cb22e4c076857b009e2d7432a8b510486020c451831302ee1e7c1149071023243ac09c8ce8809f099c35d82c70f5a34043c48cd902b50126649804d06fe2e7a022c37d0ea60152021c043008a))) (q (q (ReplayFast.packedGroup 6 0x34188809d0362001c88e8cb70822202407e84f4800f004c0e08001078e001c1f58407030e008415e855b0916007c3068565004a499c0e591b2804b008400981c100020f1c00383eb080a101c004855b0916007c2b391950756194c0d48820804300240e080010362029434d86970881005e0068013000e0fac00481c10ab60004245801f0c1a0f1c42486eb0dfe10140db8187068e005a006c00703e2004a003c0090382000400580070e9e32ca003c0090382156c000848b0cb20c4400580130362007405f82a504a609941f4800d002a340419340018012002c0e08013036200cc01380210002001c00bc01303e206e400b81d704ba0cc42e74017802607c40dc800b038202742b385650ab613d41d1874b000615ac8ed90990946013c02081fc800f004c1f58027004a00040dc81c1013a212400b806b00be3ba41aa84f5000e42640724027804a002c0e081b1004d0086012800b038206c401080278056048a010c00103720704009809d0042009c27a803d00c9009e01080010372004c0e08445002e029c3884021800206e4009809d2132009c0f8810109ea111400081b90026027484c802703e2040427a802508a2117403683ff054206c42ad801701521c04010802901ea148c0fa4029804a0d5c00084a900160704009809d02160fa40c481f91b0e1aac03e40278016070400981b10065009600081b90382004c04e9099004e0094097810103e21c440328445002d009600990990372070404e81b1004a441402c8126804f06e40e08013013a06c40138025024601cc0f89162804f004c04a81b9038202742ad856301e2017409e80391ede111400b890f0e21000600581c1002602740d88001021600d401f802700061d3c02b4027820e004c00581c1013a06c4424803b004e029417981131dbd009e00580130382212401d81f107d6470c01480950696009c2044029836207042b5834523b62b7c28881db1ff200a452d403f801606c43a78b2e807712cc8ff4035802607040d8826d003900060058013038206c400080338e060072000c1c1036200042088f77038206c402c4021838211fa000c021000237d2014c1b1199d00067a480a108e206c401484491e8e333c22f84551d8a3d347a2849d0d7e0002010c021030d00a600980fb01390086009809d00de42640db81f1020207840e081b11e423c3c05b84111d85002e0e08013013a06c40108023001606e40148009168601c40f8807b00a642645664029802607040d882e71995002e0108023002607040d8855b0016122c1618ccb167a43b4049400b830e00840118013013a06c40058b430216023c29a81c1036212c2011c011197500860e08013004200a465a4021802602742c885650966008401a808f004600ec255810b00661ec43d781750f0e210c0cb8d9106622e5411d820c8077070404b82c280670ae404381c1002600d401082ad05720a8401183c30d4206c400e809b07d62124019804716bd008e01a801300460f041e2803b0111008e011801303620704010801d07d600cc1c0803b006a4264044403b85720e62011c1b100260704010801d006a1a842b382a12132020404483c1004609fc12382d3070215ac012843700b235dc4c68d0d036e053a01ac0210382004c04e81b10ace2cf400e804b006a2bbc84c8a5715c2105c1df806f06fe2c9c25d800501ea177c03c8610806b004c350803b07da06c42b382bd089e08b43978b07213200fc01a403b8362029434d843106be3b7a010c4b30026027401d808f00d2022c04b84ab0f621e1c0cb8013007601a40458097013a12ac3d887710b2200846808b868137004c04e802300a62daa010c08f04ca021401084a4812f07042ad848b1a02024e32c8265194d022e009803b011e12cc0e0808b013901a601d808f09660704009809d00d2022e16184ab0f621e1c0cb8087a13229b2034c03b0e020704009809d00d20ad45ef865700a6008c5d7406980d200ec38084b30382004c04e808b0046021c02986ed17bd022e25981c10026022c04e406980761c0425981c100260274150909900d2022401182a50117195c0418dff02ea042c6324089811e0704009809d01120b0c5368a930a6a01bc1b98048811312cc04381c1002602740298bdf044e2e62043c1c1002602745d78c410106042c0ba40818d420b1a034c01321320a8401d808f0e021a840e081b1057a029434d8edf05aa1a2c043806900462fb2034c2dd011e004c0908d010101014e255810b01461eba01dc70109661a840e08013013a06c459e85350e0e2c440118b07009600ec150909914ae03ac1de81bb01ea014c57782bd014a1a6c218835f036e3c22029c4b3002602740d8808301b601bc570404b878e004a01dc1b10382004c04e8701167a1c1c5888023160e0ddc1f58535006a03a4019804b15c200ec03782ff05721914577879d0f0e1f2c06c8225011608440f18d80809706c489d85eb15c100d60e08013013a06c459e85350416295c07581bb01ea2b840db82b91e6500ce20180128047004c1f581c10362159c441806705a60f041c08025212200cc2004015856a1132009c015004600440478023002a06c403480128047008c00a808f0089008e02580138046004c0168ed28047004c0e081610362029465b8411006a008c85f82810012014c2b9905b029a) (ReplayFast.packedGroup 5 0x35401e822b0a5200d40c7800f033a023c024805f19ce34041df805c80131d3c002800700260f8400a80091a020082004c005033a003c00980070b4643fc259808f0f621e1c0cb874f00122e1a009c74f0012004c01c800b001200140ce800703e6006c5e54021801e00140c7803517be00ac5ec401b8cb200c2009c74f000a06740078009000e12cc04785a31a02000c32c801318020f9434582ad02921c641d384ef06561eb43d8854b0aae0e443c487db0ee221ac0b98273091a1b1c0a3812d109a1c7c0bd40139a02470c005400f812201d2004c005033a001c04280270d4a1af417e4005a132003c010800f000a00f4003808102fe00240388075011e168c0378149008a010416f91c30bc500160bf8009001e01c40168007008247e43d7879b03fa008403a806f000a1bd437b80650112345a007c007011e12cc3a780550342003c3d88787032e29b2007c74f0012001c02a800f156612ac0c782c2801f01540d080070966023c2d180991512470c17c8985056a062c12480d6801300243ae874f21322aa2004c0092132011a004c75321320102003c00921320b6c003400d8ea601aa005c1670079002603d8011001606740f981fd001e0024009801b010600343a78bd28027004c02a401b833a05c429d818f005d0026016816b003602bc0048042801f003c3a78cb0808703b429d8e7100fa3aaa017c011013a06743d1879b005603b417f8b888047010c15d828e8017002c1fc801080173404057802f011a018c8e18023001616940a4807e811b000c32c8d010e9e004464e91c30522302a018c2b5077e020c0b4801480130024018405b8012016a021c0090085022e0048132809b002402640898012054a043c009050902060048268805f00240504001800200ba019c009006501f6004818080eb002403a407b8002064203cc001046501ce00081cc80e3002487a406b8012331a034c009190901960048ac080bf002465f405d80122f7202cc0091635015e004807a80a700042b7404f80122f02025c00917c9011e0048aa6808b0024543404180122b3201fc00914a900f6004815a8077000415840398002067a01ac00103bd00ce0cc80c4802b067400a40138e9e004a015c19b011900a60048240802300440224027833a0992012c009173d00860048a6a803f00245bf401780122e4a009c0111455003e0088cae801b00445e8400b80223022003c0111571000e0cc890280030004009809d0362000c84c800e8007000400481b121321872000c017001a00240e0855b0002122c00f860d00260c44005809d0006001c0db82fb0dfe040484a874b1e49001e0e080010026)) (q (ReplayFast.packedGroup 4 0x22005c0050002080407a853b02a203fc88e80098156001c0168efc8007007400280dc80034264000800307fa011a001c7530eba0102000c00d0012058400081ab0e9e1d74001800b006a321c0dd80510206309a005c0010e9e1d740d5816b0115000e00681ab1a02000c0058659017a0042006c00902c200040d583b3077a0ee41df874f053a08d46138bc30de21bf43408037001612b46e7400982a201e2003c19900e5000603d81ab000e000403480090f321e246e78d010079002600081ab00f601a4076853b05fe007a000c007033201ec0d5800f00ae00342bd840b04c606ec37981070f46058441d815100120002007c00700f61d4c680836304be00f437886f70afa08fc1d787a3107601ac004c40b0a7603b427484cd020e13240b08151086a0952003c005033201ec0d5816b005a001c02c8069010e013c0b2857b0a7603b40b883bf19ce1e8c35c806d1076041c02d84c90996014c0b08151049a09541178435088601dc1388019073a0e840984007805a01ec0b583b90ea601ac0268023009606b43d28083060a0e5c3e9805701f2092a002c009002a06a401e8005000e003c009806f033a01ec00b8cd90f3e41c48fc8024802f0024007800501da005a00ac03b000e0024002819d010200f40428e88802700b40048005000e) (ReplayFast.packedGroup 3 0x7202bc00081bd00f2001400081510005001603d8001037a001407a80010012082c003800b001a003c01f8a4714861914379806f1be200a46f7400f800a003429d8009000e06ac7918de700de054456981bb15b5003600280010012082c056400b83e20002004c009213201ec0804009a13201ec004800b00020e0486690db0402000a005c03900020f048a1800900f643348a9800b0ce60914001400b801201ec00083c1228607f4019800313fa019a004c07b00020f0486680090016450c0f890ca8017433400083c10702432c0b281fb07de43ec0308130801300140a88001040203d429d800b196e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26341 : (runProg 6 (evenMask 217) (s26341,get4 s26341 0) p26341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h70 h72 h76 h80 h84 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7541,(R u1 Z3 1)⟩,⟨Z993,(R Z4987 u76 76),Z993,Z993⟩,⟨(R Z1653 u80 80),(R Z5558 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6780 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,(R Z4050 u76 76),Z256,Z256⟩,⟨Z1180,Z5106,Z1180,Z1180⟩,⟨Z1943,(R (R Z5731 u103 103) u127 127),Z1943,Z1943⟩,⟨(R u126 Z2780 126),(R (R Z6934 u70 70) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z508 u76 76),Z4318,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1344,(R Z5239 u103 103),Z1344,Z1344⟩,⟨Z2198,(R Z6050 u70 70),Z2198,Z2198⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩,⟨⟨Z729,Z4649,Z729,Z729⟩,⟨Z1440,(R (R Z5372 u84 84) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,(R Z7415 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7634,(R u65 Z32 65)⟩,⟨Z1009,(R Z5025 u76 76),Z1009,Z1009⟩,⟨(R Z1735 u36 36),Z5601,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),Z6802,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4122,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨Z1996,Z5798,Z1996,Z1996⟩,⟨Z2840,(R Z6974 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R Z560 u76 76),Z4370,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1362,Z5278,Z1362,Z1362⟩,⟨Z2238,Z6142,Z2238,Z2238⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7194 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u8 Z782 8),(R (R Z4913 u76 76) u103 103),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2396 45),Z6562,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3452,(R Z7437 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7725,(R u65 Z70 65)⟩,⟨Z1111,(R (R Z5053 u76 76) u127 127),Z1111,Z1111⟩,⟨(R u100 Z1849 100),(R Z5642 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2628,Z6833,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z365 8),Z4172,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1236,Z5174,Z1236,Z1236⟩,⟨(R u100 Z2068 100),(R Z5842 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2858 64),(R Z7029 u70 70),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z577,(R Z4466 u127 127),Z577,Z577⟩,⟨Z1393,(R Z5306 u127 127),Z1393,Z1393⟩,⟨(R u100 Z2273 100),Z6254,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7295 u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4937 u76 76) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u128 128),(R Z6719 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3500,(R Z7470 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,Z7846,(R u65 Z125 65)⟩,⟨(R Z1145 u70 70),(R Z5079 u84 84),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u100 Z1865 100),Z5689,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2758 u62 62),(R Z6893 u70 70),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z429,Z4234,Z429,Z429⟩,⟨Z1315,(R (R Z5207 u84 84) u127 127),Z1315,Z1315⟩,⟨Z2151,Z5990,Z2151,Z2151⟩,⟨(R Z2890 u128 128),(R Z7080 u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4538,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1418,(R Z5340 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R Z6326 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3284 64),Z7346,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z934,(R Z4961 u76 76),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5499,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6744,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,Z7504,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7559,(R u65 Z20 65)⟩,⟨Z997,(R (R Z4994 u76 76) u103 103),Z997,Z997⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5562 u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6785 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,(R Z4062 u76 76),Z267,Z267⟩,⟨Z1184,(R Z5114 u127 127),Z1184,Z1184⟩,⟨Z1951,Z5738,Z1951,Z1951⟩,⟨Z2796,(R (R Z6938 u70 70) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z518,Z4334,Z518,Z518⟩,⟨Z1348,(R Z5250 u103 103),Z1348,Z1348⟩,⟨Z2214,(R Z6074 u70 70),Z2214,Z2214⟩,⟨Z3018,Z7154,Z3018,Z3018⟩⟩,⟨⟨Z747,(R Z4689 u127 127),Z747,Z747⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5391 u84 84) u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6426,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3397,(R Z7421 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,Z7639,(R u1 Z38 1)⟩,⟨Z1042,(R (R Z5031 u76 76) u103 103),Z1042,Z1042⟩,⟨(R u100 Z1751 100),Z5620,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),Z6810,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4132,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u8 Z1207 8),(R Z5147 u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨Z2844,(R Z6984 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z564,(R Z4392 u103 103),Z564,Z564⟩,⟨Z1370,(R Z5285 u103 103),Z1370,Z1370⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7200 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4917 u76 76),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6638,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,(R Z7446 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,Z7783,(R u1 Z91 1)⟩,⟨Z1118,Z5061,Z1118,Z1118⟩,⟨(R u100 Z1853 100),Z5657,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2660 100),Z6850,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4188 u127 127),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5183,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2083,(R Z5856 u127 127),Z2083,Z2083⟩,⟨Z2867,Z7057,Z2867,Z2867⟩⟩,⟨⟨Z581,Z4494,Z581,Z581⟩,⟨Z1406,(R Z5316 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2298 45),Z6270,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7299 u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4941 u76 76) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6724 u70 70),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3510,(R Z7477 u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z5083 u84 84),Z1154,Z1154⟩,⟨(R u100 Z1869 100),(R Z5701 u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2763,(R (R Z6902 u70 70) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z459,(R Z4252 u127 127),Z459,Z459⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2159,Z6006,Z2159,Z2159⟩,⟨(R u49 Z2902 49),Z7087,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),(R Z5348 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),(R Z6342 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7379,Z3320,Z3320⟩⟩,⟨⟨Z960,(R Z4967 u76 76),Z960,Z960⟩,⟨(R u29 Z1569 29),Z5516,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6753,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,Z7508,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7572,(R u65 Z24 65)⟩,⟨Z1001,(R (R Z5004 u76 76) u103 103),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6791 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4074 u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1192,Z5123,Z1192,Z1192⟩,⟨(R Z1972 u70 70),(R Z5746 u127 127),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2807,(R (R Z6942 u70 70) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z533,Z4344,Z533,Z533⟩,⟨Z1353,(R Z5257 u127 127),Z1353,Z1353⟩,⟨Z2223,Z6102,Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),Z7177,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z768,(R Z4718 u127 127),Z768,Z768⟩,⟨(R u29 Z1470 29),(R Z5398 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6458,Z2382,Z2382⟩,⟨Z3417,(R Z7426 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7697,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z5037 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u36 36),(R Z5627 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2605 113),Z6820,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4146,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1214,Z5161,Z1214,Z1214⟩,⟨(R u8 Z2039 8),(R (R Z5822 u103 103) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2848 64),(R Z6990 u70 70),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z569,Z4406,Z569,Z569⟩,⟨Z1383,(R (R Z5291 u103 103) u127 127),Z1383,Z1383⟩,⟨(R u60 Z2248 60),Z6186,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),Z7224,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4923 u76 76),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5448,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u64 Z2451 64),Z6690,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3464,(R Z7454 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z7804,(R u1 Z101 1)⟩,⟨Z1125,Z5067,Z1125,Z1125⟩,⟨(R u100 Z1857 100),Z5674,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2713 113),Z6867,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z373 8),Z4202,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u29 Z1267 29),(R Z5194 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z5958,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,(R Z7070 u80 80),Z2873,Z2873⟩⟩,⟨⟨Z585,Z4520,Z585,Z585⟩,⟨Z1410,(R Z5323 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R Z6294 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7305 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z907,(R (R Z4948 u76 76) u84 84),Z907,Z907⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5484 u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2505 49),Z6732,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3530,Z7489,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3860,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1169,Z5091,Z1169,Z1169⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u126 Z2771 126),(R Z6910 u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z478,(R Z4266 u84 84),Z478,Z478⟩,⟨Z1331,Z5223,Z1331,Z1331⟩,⟨Z2182,(R Z6030 u70 70),Z2182,Z2182⟩,⟨Z2946,Z7107,Z2946,Z2946⟩⟩,⟨⟨Z693,(R Z4620 u127 127),Z693,Z693⟩,⟨(R u60 Z1426 60),(R Z5358 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6362,Z2329,Z2329⟩,⟨Z3335,(R Z7398 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z983 u84 84),(R Z4974 u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6761,Z2522,Z2522⟩,⟨Z3578,Z7514,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7582,(R u65 Z28 65)⟩,⟨Z1005,(R Z5008 u76 76),Z1005,Z1005⟩,⟨Z1712,(R Z5583 u127 127),Z1712,Z1712⟩,⟨Z2575,Z6797,Z2575,Z2575⟩⟩,⟨⟨Z320,(R (R Z4092 u76 76) u103 103),Z320,Z320⟩,⟨Z1197,Z5134,Z1197,Z1197⟩,⟨Z1980,(R Z5791 u103 103),Z1980,Z1980⟩,⟨(R Z2836 u103 103),(R Z6951 u70 70),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z551,Z4354,Z551,Z551⟩,⟨Z1357,Z5263,Z1357,Z1357⟩,⟨Z2232,Z6118,Z2232,Z2232⟩,⟨(R u60 Z3054 60),(R Z7190 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z776,(R Z4906 u76 76),Z776,Z776⟩,⟨(R u29 Z1477 29),(R (R Z5407 u84 84) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6510,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3433,(R Z7432 u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7706,(R u65 Z63 65)⟩,⟨Z1096,(R Z5043 u76 76),Z1096,Z1096⟩,⟨(R u100 Z1845 100),Z5633,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2615 113),Z6825,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z361 8),(R Z4158 u103 103),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1220 8),(R Z5168 u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2046 8),(R (R Z5831 u103 103) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2853,(R Z7012 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨Z1389,(R Z5297 u127 127),Z1389,Z1389⟩,⟨Z2255,Z6238,Z2255,Z2255⟩,⟨(R u60 Z3072 60),Z7241,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4931 u76 76),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1503 29),(R Z5456 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u64 Z2455 64),(R Z6715 u70 70),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3491,(R Z7462 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7820,(R u65 Z115 65)⟩,⟨Z1139,(R Z5073 u84 84),Z1139,Z1139⟩,⟨(R u100 Z1861 100),(R Z5681 u103 103),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2734,(R (R Z6886 u70 70) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z378 8),Z4218,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R u93 Z1293 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨Z2882,(R Z7075 u80 80),Z2882,Z2882⟩⟩,⟨⟨Z591,Z4532,Z591,Z591⟩,⟨Z1414,(R (R Z5332 u84 84) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z6310 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3274 64),Z7320,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4957 u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),(R Z5493 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6736,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z7495,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,Z5097,Z1175,Z1175⟩,⟨Z1936,(R Z5725 u103 103),Z1936,Z1936⟩,⟨(R u126 Z2775 126),(R Z6925 u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z483,(R Z4300 u84 84),Z483,Z483⟩,⟨Z1337,Z5230,Z1337,Z1337⟩,⟨Z2187,(R Z6038 u70 70),Z2187,Z2187⟩,⟨(R u126 Z2989 126),Z7116,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4634 u103 103),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1430,(R (R Z5365 u84 84) u103 103),Z1430,Z1430⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R Z7405 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z988,(R Z4980 u76 76),Z988,Z988⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6772,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,Z7531,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z7542,(R u1 Z5 1)⟩,⟨Z994,(R (R Z4990 u76 76) u127 127),Z994,Z994⟩,⟨(R Z1654 u128 128),(R Z5559 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2532 49),(R Z6781 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4052 u76 76),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1181,(R Z5107 u103 103),Z1181,Z1181⟩,⟨Z1945,Z5733,Z1945,Z1945⟩,⟨Z2783,(R (R Z6935 u70 70) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R Z509 u76 76),Z4320,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1345,Z5242,Z1345,Z1345⟩,⟨Z2199,(R Z6054 u70 70),Z2199,Z2199⟩,⟨(R u60 Z3005 60),Z7146,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z741,Z4654,Z741,Z741⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5382 u84 84) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6414,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3393,(R Z7417 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7635,(R u65 Z34 65)⟩,⟨Z1013,(R (R Z5028 u76 76) u127 127),Z1013,Z1013⟩,⟨(R Z1736 u36 36),Z5603,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z6806,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4124,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1202,Z5142,Z1202,Z1202⟩,⟨Z2000,(R Z5801 u127 127),Z2000,Z2000⟩,⟨Z2841,(R Z6975 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z561 u76 76),Z4374,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1365,Z5280,Z1365,Z1365⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7195 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z783,(R Z4914 u76 76),Z783,Z783⟩,⟨(R u93 Z1487 93),Z5422,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z6578,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3454,(R Z7438 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7761,(R u65 Z71 65)⟩,⟨Z1114,(R Z5057 u84 84),Z1114,Z1114⟩,⟨(R u100 Z1850 100),Z5643,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u60 Z2639 60),Z6834,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u8 Z366 8),Z4174,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1242,(R Z5177 u127 127),Z1242,Z1242⟩,⟨Z2070,Z5843,Z2070,Z2070⟩,⟨Z2859,(R Z7038 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z578,Z4470,Z578,Z578⟩,⟨Z1394,(R Z5309 u127 127),Z1394,Z1394⟩,⟨(R u100 Z2279 100),Z6258,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7296 u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4938 u76 76) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5463 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),(R Z6720 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3503,(R Z7471 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1146 u70 70),(R (R Z5080 u84 84) u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u100 Z1866 100),Z5694,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2759 u62 62),(R Z6896 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4238,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z5213,Z1316,Z1316⟩,⟨Z2152,Z5994,Z2152,Z2152⟩,⟨(R Z2891 u128 128),Z7082,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4540,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1419,(R Z5341 u84 84),Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z6334 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩,⟨⟨Z936,(R Z4962 u76 76),Z936,Z936⟩,⟨(R u29 Z1566 29),(R Z5502 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6746,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,Z7505,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7567,(R u65 Z21 65)⟩,⟨Z998,(R Z4997 u76 76),Z998,Z998⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5565 u103 103) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),(R Z6786 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,(R Z4064 u76 76),Z300,Z300⟩,⟨Z1186,Z5116,Z1186,Z1186⟩,⟨Z1953,Z5739,Z1953,Z1953⟩,⟨Z2797,(R (R Z6939 u70 70) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z519,Z4336,Z519,Z519⟩,⟨Z1349,Z5252,Z1349,Z1349⟩,⟨Z2218,(R Z6078 u70 70),Z2218,Z2218⟩,⟨Z3045,Z7159,Z3045,Z3045⟩⟩,⟨⟨Z748,Z4694,Z748,Z748⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5392 u84 84) u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6434,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3410,(R Z7423 u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,Z7641,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z5032 u76 76) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,Z5621,Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4134,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1209 8),(R Z5157 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2032,(R Z5810 u127 127),Z2032,Z2032⟩,⟨(R u64 Z2845 64),(R Z6985 u70 70),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z566,Z4396,Z566,Z566⟩,⟨Z1374,(R Z5286 u103 103),Z1374,Z1374⟩,⟨Z2243,(R Z6174 u80 80),Z2243,Z2243⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7203,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u8 Z788 8),(R (R Z4920 u76 76) u127 127),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6658,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R Z7450 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7789,(R u1 Z92 1)⟩,⟨Z1119,Z5062,Z1119,Z1119⟩,⟨(R u100 Z1854 100),Z5658,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6857,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z370 8),(R Z4190 u84 84),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5186 u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),(R Z5859 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z7062,Z2869,Z2869⟩⟩,⟨⟨Z582,Z4498,Z582,Z582⟩,⟨Z1407,(R Z5318 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6278,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3216 64),(R Z7300 u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z883,(R (R Z4945 u76 76) u84 84),Z883,Z883⟩,⟨(R u93 Z1532 93),(R Z5480 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6725 u70 70),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3512,(R Z7481 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R Z5084 u84 84),Z1155,Z1155⟩,⟨(R u45 Z1873 45),(R Z5704 u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,(R Z6903 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z471,(R Z4254 u84 84),Z471,Z471⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨Z2176,Z6014,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7089,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4596,Z671,Z671⟩,⟨(R u60 Z1423 60),(R (R Z5351 u84 84) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),(R Z6343 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,Z7381,Z3323,Z3323⟩⟩,⟨⟨Z962,(R Z4968 u76 76),Z962,Z962⟩,⟨(R u93 Z1580 93),Z5517,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6756,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3570,Z7509,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7576,(R u65 Z25 65)⟩,⟨Z1002,(R Z5005 u76 76),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5576 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,(R Z4078 u76 76),Z314,Z314⟩,⟨Z1193,(R Z5126 u127 127),Z1193,Z1193⟩,⟨(R Z1973 u70 70),(R Z5749 u127 127),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2817,(R (R Z6944 u70 70) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z534,Z4345,Z534,Z534⟩,⟨Z1354,(R Z5260 u103 103),Z1354,Z1354⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z7181,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4720 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5399 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z6466,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R Z7428 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,Z7699,(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z5038 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1789 u36 36),(R Z5628 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2612 113),Z6821,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4148,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u8 Z1215 8),(R Z5164 u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2040 8),(R Z5824 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u64 Z2849 64),(R Z6994 u70 70),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z570,(R Z4418 u127 127),Z570,Z570⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨Z2249,Z6210,Z2249,Z2249⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7231,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4926 u76 76),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u64 Z2452 64),Z6694,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3465,(R Z7455 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,Z7808,(R u1 Z102 1)⟩,⟨Z1128,Z5068,Z1128,Z1128⟩,⟨(R u100 Z1858 100),Z5675,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z374 8),Z4206,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨(R u93 Z1281 93),(R Z5195 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5962,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2876,(R Z7071 u80 80),Z2876,Z2876⟩⟩,⟨⟨Z586,(R Z4522 u103 103),Z586,Z586⟩,⟨Z1411,(R (R Z5326 u84 84) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z6298 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7308,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z908,(R (R (R Z4951 u76 76) u84 84) u127 127),Z908,Z908⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5487 u103 103) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2506 113),(R Z6733 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3861,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1171,(R Z5094 u103 103),Z1171,Z1171⟩,⟨Z1925,Z5720,Z1925,Z1925⟩,⟨Z2772,(R Z6911 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z480,(R Z4270 u84 84),Z480,Z480⟩,⟨Z1333,(R Z5227 u103 103),Z1333,Z1333⟩,⟨Z2183,(R Z6033 u70 70),Z2183,Z2183⟩,⟨(R u60 Z2962 60),Z7110,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z694,(R Z4624 u103 103),Z694,Z694⟩,⟨Z1427,(R Z5359 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z6366,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,(R Z7399 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u84 84),(R Z4975 u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1591 93),Z5528,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z6762,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7516,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7599,(R u65 Z29 65)⟩,⟨Z1006,(R (R Z5011 u76 76) u127 127),Z1006,Z1006⟩,⟨Z1729,Z5587,Z1729,Z1729⟩,⟨(R u49 Z2576 49),Z6798,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,(R Z4104 u76 76),Z340,Z340⟩,⟨Z1198,(R Z5137 u127 127),Z1198,Z1198⟩,⟨Z1983,(R Z5792 u103 103),Z1983,Z1983⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6963 u70 70),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z556,Z4356,Z556,Z556⟩,⟨Z1358,Z5264,Z1358,Z1358⟩,⟨Z2235,Z6122,Z2235,Z2235⟩,⟨(R u60 Z3055 60),(R Z7191 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z778,(R Z4907 u76 76),Z778,Z778⟩,⟨(R u29 Z1483 29),(R Z5408 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2393 45),Z6518,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3434,(R Z7434 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7708,(R u65 Z64 65)⟩,⟨Z1101,(R (R Z5046 u76 76) u127 127),Z1101,Z1101⟩,⟨(R u100 Z1846 100),Z5634,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2616 113),Z6830,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z362 8),(R Z4160 u103 103),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1221 8),(R (R Z5171 u103 103) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2050 8),(R (R Z5834 u103 103) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u64 Z2854 64),(R Z7014 u70 70),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z574,Z4436,Z574,Z574⟩,⟨Z1390,Z5299,Z1390,Z1390⟩,⟨(R u60 Z2258 60),Z6242,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3076 60),Z7280,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4932 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5457,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2457,(R (R Z6716 u70 70) u80 80),Z2457,Z2457⟩,⟨Z3495,(R Z7464 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z7825,(R u65 Z116 65)⟩,⟨(R Z1142 u70 70),(R Z5075 u84 84),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u100 Z1862 100),(R Z5682 u103 103),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2750,(R Z6887 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z379 8),(R Z4224 u103 103),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1304,(R Z5202 u84 84),Z1304,Z1304⟩,⟨Z2144,Z5978,Z2144,Z2144⟩,⟨Z2885,(R Z7076 u80 80),Z2885,Z2885⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1415,(R Z5335 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2313 109),(R Z6314 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7330,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4958 u76 76) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6737,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z7501,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z5098,Z1177,Z1177⟩,⟨Z1937,(R Z5726 u103 103),Z1937,Z1937⟩,⟨Z2776,(R Z6930 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z485,(R (R Z4310 u84 84) u127 127),Z485,Z485⟩,⟨Z1341,Z5231,Z1341,Z1341⟩,⟨Z2188,(R (R Z6042 u70 70) u80 80),Z2188,Z2188⟩,⟨(R u126 Z2990 126),Z7120,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4636 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5366 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R Z7409 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z990,(R (R Z4983 u76 76) u103 103),Z990,Z990⟩,⟨Z1627,Z5538,Z1627,Z1627⟩,⟨(R u49 Z2527 49),Z6775,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,Z7533,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7543,(R u1 Z18 1)⟩,⟨Z995,(R Z4991 u76 76),Z995,Z995⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5560 u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6782 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4056 u76 76),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1182,Z5110,Z1182,Z1182⟩,⟨Z1946,Z5734,Z1946,Z1946⟩,⟨Z2787,(R (R Z6936 u70 70) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u76 76),Z4322,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1346,Z5243,Z1346,Z1346⟩,⟨Z2209,(R Z6062 u70 70),Z2209,Z2209⟩,⟨(R u60 Z3006 60),Z7148,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z745,Z4656,Z745,Z745⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5385 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6418,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3394,(R Z7418 u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z7637,Z35⟩,⟨Z1014,(R (R Z5029 u76 76) u103 103),Z1014,Z1014⟩,⟨(R u100 Z1749 100),Z5604,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4126 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1203,Z5143,Z1203,Z1203⟩,⟨Z2001,Z5803,Z2001,Z2001⟩,⟨(R u64 Z2842 64),(R Z6976 u70 70),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4378,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1368,Z5281,Z1368,Z1368⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨(R u60 Z3060 60),(R Z7198 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z784,(R Z4915 u76 76),Z784,Z784⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6606,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R Z7439 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7770,Z88⟩,⟨Z1116,Z5058,Z1116,Z1116⟩,⟨(R u100 Z1851 100),(R Z5646 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u60 Z2646 60),Z6835,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u8 Z367 8),Z4176,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5179,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u100 Z2073 100),(R Z5846 u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2860 64),(R Z7053 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z579,Z4486,Z579,Z579⟩,⟨Z1395,(R Z5313 u84 84),Z1395,Z1395⟩,⟨(R (R Z2291 u76 76) u124 124),Z6262,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7297 u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4939 u76 76) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5473 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6721 u70 70),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3505,(R Z7472 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u70 70),(R Z5081 u84 84),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u100 Z1867 100),(R Z5697 u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2760 u62 62),(R Z6897 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1318,(R Z5214 u103 103),Z1318,Z1318⟩,⟨Z2156,Z5998,Z2156,Z2156⟩,⟨(R Z2892 u128 128),Z7083,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4550 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),(R Z5345 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R Z6338 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7351,Z3318,Z3318⟩⟩,⟨⟨Z941,(R (R Z4965 u76 76) u127 127),Z941,Z941⟩,⟨(R u29 Z1567 29),(R Z5505 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6748,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,Z7506,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7570,(R u65 Z22 65)⟩,⟨Z999,(R (R Z5001 u76 76) u127 127),Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5567,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6787 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4066 u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1187,Z5121,Z1187,Z1187⟩,⟨Z1962,(R Z5742 u127 127),Z1962,Z1962⟩,⟨Z2802,(R (R Z6940 u70 70) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z522,(R Z4338 u103 103),Z522,Z522⟩,⟨Z1350,Z5253,Z1350,Z1350⟩,⟨Z2219,(R Z6086 u70 70),Z2219,Z2219⟩,⟨(R (R Z3046 u124 124) u127 127),Z7165,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z750,Z4696,Z750,Z750⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5393 u84 84) u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z6438,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3412,(R Z7424 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,Z7661,(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5035 u76 76) u103 103) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5624 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6814,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4140,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u8 Z1211 8),Z5159,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2033,(R Z5813 u127 127),Z2033,Z2033⟩,⟨Z2846,(R Z6986 u70 70),Z2846,Z2846⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨Z1380,(R Z5287 u103 103),Z1380,Z1380⟩,⟨(R u60 Z2245 60),Z6178,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3066 60),Z7207,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z789,(R (R Z4921 u76 76) u84 84),Z789,Z789⟩,⟨(R u93 Z1494 93),Z5439,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6662,Z2435,Z2435⟩,⟨Z3462,(R Z7451 u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,Z7797,(R u1 Z99 1)⟩,⟨Z1121,Z5064,Z1121,Z1121⟩,⟨(R u100 Z1855 100),Z5659,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2682 49),Z6861,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z371 8),Z4194,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1254,(R Z5189 u127 127),Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R Z5865 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2870,(R Z7068 u80 80),Z2870,Z2870⟩⟩,⟨⟨Z583,(R Z4510 u127 127),Z583,Z583⟩,⟨Z1408,(R (R Z5319 u84 84) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z6282,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,(R Z7301 u80 80),Z3237,Z3237⟩⟩,⟨⟨Z894,(R (R Z4946 u76 76) u84 84),Z894,Z894⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5482 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2490 49),(R Z6726 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3527,(R Z7484 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1166,(R (R Z5087 u84 84) u127 127),Z1166,Z1166⟩,⟨(R u109 Z1905 109),(R Z5717 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2769 126),(R Z6904 u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z472,(R Z4258 u84 84),Z472,Z472⟩,⟨Z1329,Z5218,Z1329,Z1329⟩,⟨Z2178,Z6018,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7095,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z682,Z4608,Z682,Z682⟩,⟨Z1424,(R Z5352 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,Z7386,Z3328,Z3328⟩⟩,⟨⟨Z979,(R Z4970 u76 76),Z979,Z979⟩,⟨(R u93 Z1581 93),(R Z5520 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6757,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,Z7510,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7579,(R u65 Z26 65)⟩,⟨Z1003,(R Z5006 u76 76),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6794,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,(R Z4080 u76 76),Z315,Z315⟩,⟨Z1195,Z5132,Z1195,Z1195⟩,⟨(R Z1974 u70 70),(R Z5789 u103 103),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2820,(R Z6947 u70 70),Z2820,Z2820⟩⟩,⟨⟨Z536,Z4350,Z536,Z536⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨Z2225,(R Z6110 u80 80),Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),Z7186,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4904 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5402 u84 84) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z6467,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,(R Z7430 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7700,(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5041 u76 76) u127 127),Z1091,Z1091⟩,⟨(R u100 Z1799 100),(R (R Z5631 u103 103) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2613 113),Z6823,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4154,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1217 8),(R Z5166 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2044,(R (R Z5827 u103 103) u127 127),Z2044,Z2044⟩,⟨Z2850,(R Z7010 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z571,(R Z4420 u127 127),Z571,Z571⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨(R u60 Z2252 60),Z6226,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7235,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4928 u76 76),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1501 29),(R Z5453 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2453,(R Z6713 u70 70),Z2453,Z2453⟩,⟨Z3488,(R Z7457 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7810,(R u1 Z103 1)⟩,⟨Z1132,Z5069,Z1132,Z1132⟩,⟨(R u100 Z1859 100),Z5676,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2720 113),Z6872,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z375 8),Z4210,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R u93 Z1286 93),(R Z5197 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5966,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,(R Z7073 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z588,(R Z4524 u103 103),Z588,Z588⟩,⟨Z1412,(R Z5329 u84 84),Z1412,Z1412⟩,⟨(R u45 Z2304 45),(R Z6302 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3272 64),Z7312,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z926,(R Z4952 u76 76),Z926,Z926⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6734,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,Z7492,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1172,Z5095,Z1172,Z1172⟩,⟨Z1928,Z5721,Z1928,Z1928⟩,⟨Z2773,(R Z6915 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z481,(R Z4294 u84 84),Z481,Z481⟩,⟨Z1335,Z5228,Z1335,Z1335⟩,⟨Z2184,(R Z6034 u70 70),Z2184,Z2184⟩,⟨(R u126 Z2978 126),Z7112,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z695,(R Z4628 u103 103),Z695,Z695⟩,⟨(R u60 Z1428 60),(R (R Z5362 u84 84) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),Z6370,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z7400 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4978 u76 76) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5531 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R Z6764 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7517,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z7606,(R u65 Z30 65)⟩,⟨Z1007,(R (R Z5021 u76 76) u103 103),Z1007,Z1007⟩,⟨(R Z1733 u36 36),Z5593,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,(R (R Z4118 u76 76) u127 127),Z343,Z343⟩,⟨Z1199,Z5139,Z1199,Z1199⟩,⟨Z1984,(R (R Z5795 u103 103) u127 127),Z1984,Z1984⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6967 u70 70),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z557,(R Z4366 u127 127),Z557,Z557⟩,⟨Z1359,(R Z5267 u127 127),Z1359,Z1359⟩,⟨Z2236,Z6130,Z2236,Z2236⟩,⟨(R u60 Z3056 60),(R Z7192 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4910 u76 76),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u93 Z1484 93),(R (R Z5411 u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6546,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3436,(R Z7435 u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,Z7710,(R u65 Z65 65)⟩,⟨Z1107,(R Z5047 u76 76),Z1107,Z1107⟩,⟨(R u100 Z1847 100),(R Z5637 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2617 113),Z6831,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4165,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1229,Z5172,Z1229,Z1229⟩,⟨(R Z2051 u36 36),Z5838,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u64 Z2855 64),(R Z7016 u70 70),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z575,Z4450,Z575,Z575⟩,⟨Z1391,(R Z5302 u127 127),Z1391,Z1391⟩,⟨(R u60 Z2261 60),Z6246,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7281,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4933 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2466,(R Z6717 u70 70),Z2466,Z2466⟩,⟨Z3496,(R Z7466 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7835,(R u65 Z117 65)⟩,⟨Z1143,(R Z5076 u84 84),Z1143,Z1143⟩,⟨(R u100 Z1863 100),(R (R Z5686 u103 103) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2755 u62 62),(R Z6889 u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4228,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R Z5203 u84 84),Z1307,Z1307⟩,⟨Z2145,Z5982,Z2145,Z2145⟩,⟨(R Z2887 u128 128),(R Z7077 u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4535,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,(R Z5336 u84 84),Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R Z6318 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7332,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4959 u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1557 29),Z5495,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6740,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,Z7502,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1178,(R Z5101 u127 127),Z1178,Z1178⟩,⟨Z1938,(R Z5727 u103 103),Z1938,Z1938⟩,⟨(R u126 Z2778 126),(R (R Z6932 u70 70) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4312 u84 84) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1342,(R Z5234 u127 127),Z1342,Z1342⟩,⟨Z2189,(R (R Z6043 u70 70) u80 80),Z2189,Z2189⟩,⟨(R u126 Z2991 126),Z7121,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z4646 u103 103) u127 127),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u60 Z1432 60),(R Z5368 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2338 45),Z6394,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,(R Z7411 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z991,(R Z4985 u76 76),Z991,Z991⟩,⟨Z1637,(R Z5541 u127 127),Z1637,Z1637⟩,⟨(R u49 Z2528 49),Z6777,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,Z7539,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7544,(R u65 Z19 65)⟩,⟨Z996,(R Z4993 u76 76),Z996,Z996⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5561 u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2550 113),(R Z6784 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4058 u76 76) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1183,Z5111,Z1183,Z1183⟩,⟨Z1948,(R Z5737 u127 127),Z1948,Z1948⟩,⟨Z2795,(R (R Z6937 u70 70) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1347,(R Z5246 u127 127),Z1347,Z1347⟩,⟨Z2212,(R Z6070 u70 70),Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z7150,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z746,(R Z4670 u127 127),Z746,Z746⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5389 u84 84) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2360 109),Z6422,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,(R Z7419 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,Z7638,(R u1 Z37 1)⟩,⟨Z1015,(R (R Z5030 u76 76) u103 103),Z1015,Z1015⟩,⟨(R u100 Z1750 100),(R Z5607 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),Z6809,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4130,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u8 Z1204 8),Z5144,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2002,(R Z5806 u127 127),Z2002,Z2002⟩,⟨Z2843,(R Z6978 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R Z563 u76 76),Z4386,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1369,(R Z5284 u127 127),Z1369,Z1369⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4916 u76 76),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u93 Z1490 93),(R Z5430 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6630,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R Z7442 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7776,(R u1 Z89 1)⟩,⟨Z1117,Z5060,Z1117,Z1117⟩,⟨(R u100 Z1852 100),(R Z5649 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2651 u36 36),Z6837,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u8 Z368 8),(R Z4186 u127 127),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5182 u127 127),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5849 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2863,Z7056,Z2863,Z2863⟩⟩,⟨⟨Z580,Z4490,Z580,Z580⟩,⟨Z1396,(R Z5314 u84 84),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6266,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7298 u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4940 u76 76) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5475,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6723 u70 70),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3506,(R Z7475 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R Z5082 u84 84),Z1148,Z1148⟩,⟨(R u100 Z1868 100),Z5698,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2762 126),(R Z6901 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4250 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5215,Z1321,Z1321⟩,⟨Z2158,Z6002,Z2158,Z2158⟩,⟨Z2893,Z7084,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4552 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1421,(R Z5347 u84 84),Z1421,Z1421⟩,⟨(R u109 Z2321 109),(R Z6341 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7375,Z3319,Z3319⟩⟩,⟨⟨Z959,(R Z4966 u76 76),Z959,Z959⟩,⟨(R u29 Z1568 29),Z5510,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z6749 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3568,Z7507,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z7571,(R u65 Z23 65)⟩,⟨Z1000,(R Z5003 u76 76),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5571 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6789 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4070 u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1191,Z5122,Z1191,Z1191⟩,⟨Z1971,Z5743,Z1971,Z1971⟩,⟨Z2805,(R (R Z6941 u70 70) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z531,(R Z4340 u103 103),Z531,Z531⟩,⟨Z1351,Z5254,Z1351,Z1351⟩,⟨Z2222,(R Z6094 u70 70),Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7173 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z767,(R Z4708 u127 127),Z767,Z767⟩,⟨(R u29 Z1468 29),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6442,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3413,(R Z7425 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7680,(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z5036 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u36 36),(R Z5625 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2604 113),Z6818,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4142,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1213 8),Z5160,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2034 8),(R Z5819 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2847,(R Z6988 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z568,Z4404,Z568,Z568⟩,⟨Z1381,(R Z5288 u103 103),Z1381,Z1381⟩,⟨Z2246,Z6182,Z2246,Z2246⟩,⟨(R u60 Z3067 60),Z7212,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z790,(R Z4922 u76 76),Z790,Z790⟩,⟨(R u93 Z1496 93),(R Z5442 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2449 64),Z6666,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3463,(R Z7453 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7803,(R u1 Z100 1)⟩,⟨Z1122,(R Z5065 u103 103),Z1122,Z1122⟩,⟨(R u100 Z1856 100),(R Z5662 u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4198,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1255 29),(R Z5193 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5954 u70 70),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R Z7069 u80 80),Z2872,Z2872⟩⟩,⟨⟨Z584,Z4518,Z584,Z584⟩,⟨Z1409,(R Z5322 u84 84),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6286,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7303 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z906,(R (R Z4947 u76 76) u84 84),Z906,Z906⟩,⟨(R u93 Z1534 93),(R Z5483 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),(R Z6727 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3528,(R Z7486 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3854,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1167,Z5088,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5718,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z6905 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z475,(R Z4262 u84 84),Z475,Z475⟩,⟨Z1330,(R Z5221 u127 127),Z1330,Z1330⟩,⟨Z2181,Z6022,Z2181,Z2181⟩,⟨(R u113 Z2934 113),Z7101,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z692,(R Z4618 u127 127),Z692,Z692⟩,⟨Z1425,(R Z5357 u84 84),Z1425,Z1425⟩,⟨(R (R u109 Z2328 109) u125 125),Z6358,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3333,Z7390,Z3333,Z3333⟩⟩,⟨⟨Z980,(R (R Z4971 u76 76) u103 103),Z980,Z980⟩,⟨(R u93 Z1582 93),(R Z5524 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6758,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,Z7513,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z7580,(R u65 Z27 65)⟩,⟨Z1004,(R Z5007 u76 76),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5580 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6795,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z316,(R Z4086 u76 76),Z316,Z316⟩,⟨Z1196,Z5133,Z1196,Z1196⟩,⟨(R Z1976 u70 70),(R Z5790 u103 103),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6948 u70 70),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z537,Z4352,Z537,Z537⟩,⟨Z1356,Z5262,Z1356,Z1356⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7189 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4905 u76 76) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5403 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z6506,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3432,(R Z7431 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7701,(R u1 Z45 1)⟩,⟨Z1095,(R Z5042 u76 76),Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z5632,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6824,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4156,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1218 8),(R Z5167 u103 103),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2045 8),(R Z5828 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u64 Z2851 64),(R Z7011 u70 70),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z572,Z4422,Z572,Z572⟩,⟨Z1388,Z5294,Z1388,Z1388⟩,⟨(R u60 Z2254 60),(R Z6234 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7240,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4929 u76 76) u103 103),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2454 64),(R Z6714 u70 70),(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3489,(R Z7459 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7819,(R u1 Z104 1)⟩,⟨Z1134,(R Z5072 u127 127),Z1134,Z1134⟩,⟨(R u100 Z1860 100),(R Z5679 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2731 u125 125),Z6876,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u8 Z377 8),Z4212,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u93 Z1292 93),(R Z5199 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,(R Z5970 u80 80),Z2133,Z2133⟩,⟨Z2879,(R Z7074 u80 80),Z2879,Z2879⟩⟩,⟨⟨Z590,Z4528,Z590,Z590⟩,⟨Z1413,(R Z5331 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z6306 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3273 64),Z7318,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z927,(R Z4955 u76 76),Z927,Z927⟩,⟨(R u29 Z1554 29),Z5490,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6735,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7493,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1173,Z5096,Z1173,Z1173⟩,⟨Z1931,(R Z5724 u127 127),Z1931,Z1931⟩,⟨(R u126 Z2774 126),(R (R Z6917 u70 70) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z482,(R Z4296 u84 84),Z482,Z482⟩,⟨Z1336,Z5229,Z1336,Z1336⟩,⟨Z2186,(R Z6035 u70 70),Z2186,Z2186⟩,⟨(R u126 Z2979 126),Z7114,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z696,(R Z4630 u103 103),Z696,Z696⟩,⟨(R u60 Z1429 60),(R Z5364 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2333 45),Z6374,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3341,(R Z7403 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z986 u84 84),(R Z4979 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1604 u127 127),Z5533,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2525 49),Z6768,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3593,Z7523,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,Z7625,(R u65 Z31 65)⟩,⟨Z1008,(R Z5024 u76 76),Z1008,Z1008⟩,⟨(R Z1734 u36 36),(R Z5600 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4120 u76 76) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1200,(R Z5140 u103 103),Z1200,Z1200⟩,⟨Z1987,Z5797,Z1987,Z1987⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6971 u70 70),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4368 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1360,(R Z5277 u103 103),Z1360,Z1360⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7193 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z780,(R Z4912 u76 76),Z780,Z780⟩,⟨(R u93 Z1485 93),(R (R Z5414 u84 84) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6558,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R Z7436 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7719,(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5050 u76 76) u127 127),Z1108,Z1108⟩,⟨(R u100 Z1848 100),Z5639,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2626,Z6832,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z364 8),Z4170,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1231,Z5173,Z1231,Z1231⟩,⟨(R u100 Z2067 100),Z5839,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 Z2857 64),(R Z7025 u70 70),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z576,Z4452,Z576,Z576⟩,⟨Z1392,Z5303,Z1392,Z1392⟩,⟨Z2269,Z6250,Z2269,Z2269⟩,⟨(R u126 Z3202 126),Z7285,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4936 u76 76) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5459,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,(R Z6718 u70 70),Z2472,Z2472⟩,⟨Z3498,(R Z7468 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,Z7844,(R u65 Z118 65)⟩,⟨(R Z1144 u70 70),(R Z5077 u84 84),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u100 Z1864 100),Z5688,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2757,(R Z6890 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z420 1),Z4229,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1309,(R Z5204 u84 84),Z1309,Z1309⟩,⟨Z2150,Z5986,Z2150,Z2150⟩,⟨(R Z2888 u128 128),(R Z7078 u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4536,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),(R (R Z5339 u84 84) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),(R Z6322 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7341,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4960 u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5498 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,Z7503,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3885,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1179,Z5104,Z1179,Z1179⟩,⟨Z1942,(R Z5728 u103 103),Z1942,Z1942⟩,⟨Z2779,(R (R Z6933 u70 70) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z507 u76 76),Z4314,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨Z2197,(R Z6046 u70 70),Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z7122,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,(R (R Z4648 u103 103) u127 127),Z724,Z724⟩,⟨(R u60 Z1433 60),(R Z5369 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,(R Z7412 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z992,(R Z4986 u76 76),Z992,Z992⟩,⟨Z1643,Z5554,Z1643,Z1643⟩,⟨(R u49 Z2529 49),(R Z6779 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,Z7540,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26341 ok26341)
