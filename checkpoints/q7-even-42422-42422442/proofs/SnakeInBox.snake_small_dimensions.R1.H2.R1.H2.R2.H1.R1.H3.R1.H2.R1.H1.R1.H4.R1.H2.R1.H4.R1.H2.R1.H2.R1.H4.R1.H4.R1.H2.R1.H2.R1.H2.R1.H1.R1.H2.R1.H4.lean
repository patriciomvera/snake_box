import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8707836070477622345764) (lf 57349)) (node (lf 303139) (lf 16107044931) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 8855256897381701435422) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 8707529810309797806088) (lf 7852564549) (lf 7852564549))) (node (node (lf 13356032135) (lf 3309933) (lf 9003074076237361938520) (lf 13356032135)) (node (lf 128104984289447) (lf 79169132593168) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679561) (lf 123151745187884) (lf 1679561) (lf 1679561)) (node (lf 15906726093) (lf 9003074032256896827400) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911371) (lf 112163272884252) (lf 96217938911371) (lf 96217938911371)) (node (lf 62125695688721) (lf 1143997876691959832) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881991) (lf 123156980039726) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463279156) (lf 9445705821332718682126) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 100615582834835) (lf 900815593925050414) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040758936) (lf 123151745187868) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101305045) (lf 8265096220299510841420) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 127555160834096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3473729) (lf 7231952435987167510576) (lf 1204363)) (node (lf 1026913085091496068) (lf 83572547584016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 9371909846634584522782) (lf 14564270277) (lf 14564270277)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 109960827043856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1080987069563076752) (lf 524332) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507192058031) (lf 130851279847436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225005488064806920) (lf 107212987432990) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 131953275027600) (lf 9371864807339775852568) (lf 131953275027600) (lf 131953275027600)) (node (lf 53332287348821) (lf 1008923970718318644) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 7231862348601457147924) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 548916) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 13422362652) (lf 8523341855) (lf 8523341855)) (node (lf 1827031) (lf 9371954913417183887446) (lf 1827031) (lf 1827031)) (node (lf 3211535) (lf 118760409858116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 8707755012281399296048) (lf 4630814725)) (node (lf 100617059360903) (lf 711647909451644944) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 900812289283096616) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 9002758780282980319240) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 89619861864464) (lf 5033287691) (lf 5033287691)) (node (lf 11068532859376786292748) (lf 83566373601304) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 134704738771155) (lf 15033172012) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084186217) (lf 8707745985290935238668) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161207443) (lf 92369915904040) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 918821190502694940) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 8855446061760190873654) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105581) (lf 107762206408726) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462601) (lf 1597504) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 1144037459110920220) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 11141079078) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 130856380121176) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 9445624786226239815748) (lf 4764803079)) (node (lf 31339370061861) (lf 79168327221264) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854107422429315212) (lf 8855446054063609479208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 9002893888271801679880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 10939990040) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384938639) (lf 7527028270378879615000) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 1008901980485582894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347121) (lf 127552879132686) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 954846693886673028) (lf 13086752812) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135252212498582) (lf 123151745122332) (lf 135252212498582) (lf 135252212498582)) (node (lf 1007711) (lf 14362001472) (lf 1007711) (lf 1007711)) (node (lf 70927023743073) (lf 129753378816036) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10478164980977407000588) (lf 1144026468625399884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 1080950779504066590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 5534662808028219293704) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 6494001601647080685604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 6789194543922755797030) (lf 548871)) (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 963857187447767070) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 8707538817509052563464) (lf 16443580645) (lf 16443580645))) (node (node (lf 40133315338247) (lf 3285391) (lf 9003074085033454960744) (lf 40133315338247)) (node (lf 101716705222821) (lf 1143993478645448720) (lf 101716705222821) (lf 101716705222821)) (node (lf 1843401) (lf 100059853537324) (lf 1843401) (lf 1843401)) (node (lf 1080994218402152652) (lf 81373255860236) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 131952334995484) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605713) (lf 9371765728147973521432) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804116164807) (lf 1008906378532012084) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403389523623988) (lf 91269397528596) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007679) (lf 100059853537308) (lf 1007679) (lf 1007679)) (node (lf 1810645) (lf 123158993305676) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 135251742343216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3178821) (lf 8707691961886615994416) (lf 1597587)) (node (lf 30239724199943) (lf 79168327090192) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502109321) (lf 9372026940224896368670) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 6493992579054663139336) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 8855391997673941401616) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 954875276826345516) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 6789140486433576091660) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 918841536971112478) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 8855401009271242670104) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 1144037459110920244) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310192311) (lf 7231952420594004721684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301641) (lf 12215148598) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441222253865320504) (lf 1008918473160097820) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1826975) (lf 131956428636256) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 134153572876356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 9002983982254581809200) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8855148803294062952464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 7896026211044618059816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960349040680) (lf 7969786148149640167432) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 963853888912588824) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510599237829) (lf 95661807009838) (lf 121510599237829) (lf 121510599237829)) (node (lf 13577380161132323242032) (lf 9003074034455920082956) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 46731190509587) (lf 900812289283219496) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258023) (lf 1144001175226662940) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307448473) (lf 139650191573046) (lf 119311307448473) (lf 119311307448473)) (node (lf 70927023792239) (lf 129752439291926) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119307280490633) (lf 1080973874818842696) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681115941660810297348) (lf 756691601769955358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 12349038648) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 129757942218856) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 57728185999397) (lf 918813493921415184) (lf 57728185999397) (lf 57728185999397)) (node (lf 1827015) (lf 139649252048936) (lf 1827015) (lf 1827015)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939))) (node (node (lf 112159850864772) (lf 107212987154460) (lf 112159850864772) (lf 112159850864772)) (node (lf 1071953480082833550) (lf 819738698689380376) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106587207) (lf 7527172397661583638574) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175145137) (lf 135249460641806) (lf 16175145137) (lf 16175145137))) (node (node (lf 116558434312324) (lf 123156241842220) (lf 116558434312324) (lf 116558434312324)) (node (lf 31339772813337) (lf 95661806960668) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 1144037459110920256) (lf 1810643) (lf 1810643)) (node (lf 17249067249) (lf 101166210285606) (lf 17249067249) (lf 17249067249))) (node (node (lf 34636696838159) (lf 14227767363) (lf 34636696838159) (lf 34636696838159)) (node (lf 12027736542807803314182) (lf 7527055295275178770462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 6493893499862860808200) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 9445480653445977653284) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 7969822193439333613606) (lf 1138821)) (node (lf 55528894341157) (lf 6198790635077291409424) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 1144001175226941470) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 96766150443016) (lf 15906676933) (lf 15906676933))) (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 9371765723749927010320) (lf 128105521160357) (lf 128105521160357)) (node (lf 1843345) (lf 1080963973643681836) (lf 1843345) (lf 1843345)) (node (lf 13503584177088541573222) (lf 91268860657676) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1187857) (lf 1597468) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 1008889885857677336) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 123151745286196) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 13087653934) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 1144014369366392860) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 139651667968076) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 118759604551736) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8560172052492199690288) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 954842291477118992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012041) (lf 92363272060968) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 123154966773776) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 1144026463994478636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 6789194529629104635916) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 97316510998665) (lf 1008895937332641822) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638464533) (lf 123155503644696) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972287513) (lf 1008906378532094006) (lf 48933972287513) (lf 48933972287513)) (node (lf 1144050111280234678) (lf 7969885233938512265236) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48929945329673) (lf 109964249595968) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 1080980466318344220) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 792708304429342728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 8781532985775163473976) (lf 11074183301)) (node (lf 22542605918217) (lf 6420223621556246741008) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 1080956277062369320) (lf 13758980293) (lf 13758980293)) (node (lf 13282160193960214593576) (lf 9002803816279254106120) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42333143965709) (lf 1144021517400522768) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770711055) (lf 1143997876691763224) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307415701) (lf 819750793988456494) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074417) (lf 7305586271203111387150) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004465157) (lf 11275624488) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 1080956277062172700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638552) (lf 1144024264971190336) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358953199) (lf 7231916392896497319958) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972861642219094152) (lf 1144024269602144328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111478853765) (lf 92369580261406) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 16509747227) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 140753058660456) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 9002983994349209714758) (lf 10134560903)) (node (lf 57727649128457) (lf 1143993478645383184) (lf 57727649128457) (lf 57727649128457)) (node (lf 1826959) (lf 1008901980485435436) (lf 1826959) (lf 1826959)) (node (lf 1941613) (lf 8560262102494514708488) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 10939170844) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416622125) (lf 1080947480969183256) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003799) (lf 8265060175009817395246) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679219) (lf 7231916388498450808846) (lf 7852679219) (lf 7852679219))) (node (node (lf 47832447000599) (lf 1335340) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 963865983540641820) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 9371864833728054919240) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 14362632278) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 86865713987614) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 8781289765007005958152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 8560081973902582349860) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8781623047872106397734) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 6715299469142098378768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512009) (lf 9371864810638310735902) (lf 13490512009) (lf 13490512009)) (node (lf 15369543845) (lf 118756383326216) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209030) (lf 3211639) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104984289417) (lf 1080943082922835984) (lf 128104984289417) (lf 128104984289417)) (node (lf 16174915729) (lf 116553870213164) (lf 16174915729) (lf 16174915729)) (node (lf 13503584177088541540398) (lf 108861046964236) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 26939175837705) (lf 783715955963707422) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524493969) (lf 8855337958876459368472) (lf 97318524493969) (lf 97318524493969)) (node (lf 9076770979996205891734) (lf 1008918473160097844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086116386390102) (lf 130851816718356) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7895918115861830975622) (lf 112161125400628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 123151745286172) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 131955623329876) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 134152767569976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 9076680886557006659632) (lf 2483134469)) (node (lf 96218610196615) (lf 1143993478645252112) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328511995280900106) (lf 1080956277062205480) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399556) (lf 878288798419763216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416781) (lf 711652306021744664) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327403610133) (lf 1080981565829988396) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 7231952416195958210572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 792713258540826760) (lf 13087522846) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11363446580124630417428) (lf 139648178307096) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12691792317210438467608) (lf 8265060179407863906358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007731) (lf 90170020102166) (lf 1007731) (lf 1007731))) (node (node (lf 10330573028832560971784) (lf 131952334995520) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 680003) (lf 14362001436) (lf 680003) (lf 680003)) (node (lf 1585337444088905816) (lf 9396248588) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3293463) (lf 135253218738246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8781623057767711047736) (lf 1105927)) (node (lf 57727649128487) (lf 8264898028930557345808) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931085) (lf 109962437656616) (lf 13758931085) (lf 13758931085)) (node (lf 132506789159081) (lf 7305793433487435923464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217805837) (lf 89620398735384) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 8264852997332330070040) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 9371765740242601426990) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 101164599672846) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 3490021411) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167352037526) (lf 100059182366748) (lf 101167352037526) (lf 101167352037526)) (node (lf 778333) (lf 1144026463994478656) (lf 778333) (lf 778333)) (node (lf 140754603131102) (lf 107763145932836) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 972878684850651272) (lf 13691543628) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172896167502018) (lf 86865713922078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 6493884492663606050824) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 140753461313646) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 9003074066341757288518) (lf 11208351879)) (node (lf 92919941079177) (lf 8264925050528321617936) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040681615) (lf 4295393324) (lf 16040681615) (lf 16040681615)) (node (lf 13429734148749317144620) (lf 9076770936559321677832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96216999387275) (lf 10939269148) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189333009) (lf 95667712540696) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038939215151126) (lf 9371900848231422787630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 8707754993589701623822) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 139651063988268) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107875993) (lf 1144009971319816220) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 9371909869724328706120) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 101166881374256) (lf 3227907) (lf 3227907))) (node (node (lf 14899470486) (lf 15033720928) (lf 14899470486) (lf 14899470486)) (node (lf 48933166964805) (lf 1080950779504132126) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 6051198663690790535176) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 7969885242734605287460) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 8781623046772594769956) (lf 90117)) (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 100066161770526) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 8781316786604770230280) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122313) (lf 3162479) (lf 9445795934007196483672) (lf 1122313)) (node (lf 101716168335497) (lf 954842291477315600) (lf 101716168335497) (lf 101716168335497)) (node (lf 1843405) (lf 131948911951916) (lf 1843405) (lf 1843405)) (node (lf 16175177957) (lf 9003083039456151584776) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671480971) (lf 116559171977244) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605737) (lf 7527091320773662916632) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 9371954891426951331886) (lf 122610110881943) (lf 122610110881943)) (node (lf 1675403390463148084) (lf 8707908115977032499214) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 87421443301511) (lf 918829992434565166) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416516248) (lf 131948911951900) (lf 12416516248) (lf 12416516248)) (node (lf 15101305037) (lf 116561923440716) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 129754184122416) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3506497) (lf 7305739412282139934768) (lf 1335435)) (node (lf 1026913085091496068) (lf 9371630615761105649680) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 123155906297886) (lf 15638012101) (lf 15638012101)) (node (lf 7047274535) (lf 135249057988616) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 7822338300747308433424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728595) (lf 139646432968748) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 134149814779916) (lf 17114734831) (lf 17114734831))) (node (node (lf 1225005488064790536) (lf 900809546275553310) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1080961229026295952) (lf 8265096191712208519192) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106603593) (lf 14362001460) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805995245751) (lf 7305649324896429572116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13745439023113) (lf 1597492) (lf 13745439023113) (lf 13745439023113)) (node (lf 70922862534705) (lf 1144024264971190300) (lf 70922862534705) (lf 70922862534705)) (node (lf 17114587351) (lf 131955757547606) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 127556503011396) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9445624775231123537968) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 6715326490739862650896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 1008898681950601256) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 9445480638052814864392) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 918823943845543952) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786243596) (lf 819738698689249304) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 1144037459110920236) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695729) (lf 8707754992490189996044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 115458788458643) (lf 819747502097350696) (lf 115458788458643) (lf 115458788458643)) (node (lf 65424767508519) (lf 954849988058529820) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441666201) (lf 123157516910646) (lf 119311441666201) (lf 119311441666201)) (node (lf 2105565) (lf 108861718052886) (lf 2105565) (lf 2105565))) (node (node (lf 119307280507017) (lf 139648916504640) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 16107044892) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 11811553307) (lf 17248821465) (lf 17248821465)) (node (lf 3391773) (lf 134154915053656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 8560262135479863541828) (lf 1543626759)) (node (lf 26940786647049) (lf 819734300642869264) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663175) (lf 123156577386536) (lf 1663175) (lf 1663175)) (node (lf 1080992019110232232) (lf 9445615746041636225032) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918813498284261508) (lf 10201096216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96768768655502) (lf 92369177608216) (lf 96768768655502) (lf 96768768655502)) (node (lf 9003002017000365523092) (lf 1080959575597252654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177905) (lf 129751902421006) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558434312338) (lf 109964249595948) (lf 116558434312338) (lf 116558434312338)) (node (lf 1515577) (lf 131948911886364) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1144031961552699456) (lf 778267) (lf 778267)) (node (lf 70927023743041) (lf 135250937036836) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1279072873654468628) (lf 963886881576763476) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 10603560990) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 6789149506826970382372) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3211577) (lf 7231916401692590342182) (lf 548883)) (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 1008893184392560670) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 8781325793804024987656) (lf 15638241477) (lf 15638241477))) (node (node (lf 22541666230281) (lf 3309935) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 8264961079325340647440) (lf 97318121808009) (lf 97318121808009)) (node (lf 1974473) (lf 918834384642424876) (lf 1974473) (lf 1974473)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 131954482479132) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446957) (lf 900803493190172696) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211661586583) (lf 12214255668) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 96766955749396) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782161559) (lf 1080959579020197934) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 918834384642424860) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 9371954907919625748556) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 140749300564016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 9445561724836340236336) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 819734300642738192) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 139648580960286) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 6789140484234552836104) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 116557896908816) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 963882476215304236) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 7305649320498383061004) (lf 16040943791) (lf 16040943791))) (node (node (lf 97316511015049) (lf 954852741804097566) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579221) (lf 117657945423896) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106505241) (lf 16107044916) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805189939383) (lf 7305739396888977145876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346057) (lf 12214362166) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441222253865320496) (lf 1080976068271767580) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 17114587295) (lf 139653010145376) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 135253084520516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 9076770958549554233392) (lf 10000375941)) (node (lf 1384489) (lf 86871082516496) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 8264961092519480180776) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807456308923179341512744) (lf 8560081958509419560968) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 15944059559947) (lf 9664225296) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026184060943) (lf 1008889885857382424) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007239381) (lf 900815587817979950) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107241) (lf 81373390077966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004497941) (lf 918826693899681832) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 92361929850908) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622395033) (lf 954873077803057216) (lf 123709622395033) (lf 123709622395033)) (node (lf 115457138711704186634747966) (lf 134150485868566) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 119309428007061) (lf 13423108168) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115943859833552900) (lf 756691603112132638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 13154345028) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 130857453863016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 8560262136579375169606) (lf 4764917767)) (node (lf 57727112224777) (lf 1008885487811002384) (lf 57727112224777) (lf 57727112224777)) (node (lf 1958087) (lf 95661001654316) (lf 1958087) (lf 1958087)) (node (lf 16040960235) (lf 8781541966586139164680) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 92369915805724) (lf 1171471) (lf 1171471)) (node (lf 130853629116558) (lf 83567179038744) (lf 130853629116558) (lf 130853629116558)) (node (lf 65426915254343) (lf 109962840309806) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248952497) (lf 140747018862606) (lf 17248952497) (lf 17248952497))) (node (node (lf 1237015) (lf 123158389325868) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 900815587817930780) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 16107044928) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 107763280150566) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551960965571011592206) (lf 14228676692) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217821732469624815622) (lf 8264925058224903012382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 7305550239107557474312) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 6789194542823244169252) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 8560118003799113007142) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 684626311150501904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 109961766567966) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 101164197019656) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760533807327459983364) (lf 3539315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 918813493921579024) (lf 128104447385737) (lf 128104447385737)) (node (lf 1974417) (lf 12214255660) (lf 1974417) (lf 1974417)) (node (lf 110621361578709332567834670) (lf 96766418878476) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9346855575561) (lf 139648916504604) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695639569) (lf 1080947480969347096) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571270) (lf 524340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260759) (lf 118757188632596) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 1144009973803499566) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 112155286831132) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 117661971955796) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8707746005082144538672) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1008885487810871312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 918826688060948520) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 8781388844198808289288) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454313395251101828) (lf 10939293740) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 131951059927056) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 1080980466318344236) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 7305703363693911605260) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1080953531370700830) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 9371954879332323426328) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287234073) (lf 12214337590) (lf 53332287234073) (lf 53332287234073)) (node (lf 1112522164304265398) (lf 8707754996888236507156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846101) (lf 112161125400640) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 14227767324) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 792708309462679560) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162391) (lf 129755660517446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 7969885253729721565240) (lf 13221666949)) (node (lf 57727112241189) (lf 756683906530738192) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 11274813480) (lf 13758980237) (lf 13758980237)) (node (lf 132506789404841) (lf 9076590792574226530312) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217707533) (lf 89620398440472) (lf 42334217707533) (lf 42334217707533)) (node (lf 61027123585063) (lf 711652306961285144) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704738771093) (lf 8264961095818015064110) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248952559) (lf 90169483231246) (lf 17248952559) (lf 17248952559))) (node (node (lf 46731190509573) (lf 11274838056) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 11274616860) (lf 101717107859607) (lf 101717107859607)) (node (lf 977398781112287384) (lf 954875276826345536) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304358887647) (lf 91270471270436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 972878684850667668) (lf 1008918477656555596) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125908377247941) (lf 783713199668428830) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 16509788278) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 135255768875116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 9076770970644182138950) (lf 11208302727)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 1958031) (lf 1080959575597105196) (lf 1958031) (lf 1958031)) (node (lf 59930564993069) (lf 8707836055084459556872) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 25840603766799) (lf 13086654492) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 10200907800) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 112161863598126) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395719213236274) (lf 7969786151448175050766) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30238650327059) (lf 548908) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638497305) (lf 1008901980485435420) (lf 31339638497305) (lf 31339638497305)) (node (lf 122060556353738) (lf 7896161336625625464904) (lf 122060556353738) (lf 122060556353738)) (node (lf 3187075) (lf 130853024677926) (lf 3187075) (lf 3187075))) (node (node (lf 122606218043535) (lf 14362001475) (lf 122606218043535) (lf 122606218043535)) (node (lf 14430036103) (lf 900806791724957726) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 9002650693891923230728) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 7969822192339821985828) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 9445705834526858215462) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 684626312492679184) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906183) (lf 116558836432926) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160329) (lf 9664200720) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101141137) (lf 117653516058668) (lf 15101141137) (lf 15101141137)) (node (lf 13503584176538450182190) (lf 118756651761676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10035244958226898321416) (lf 89620801290270) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 132503030849705) (lf 109961363914776) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061472918) (lf 1080976068271767604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798732086116386390070) (lf 134150351650836) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026205551489900690) (lf 123156241842228) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341879) (lf 131948912050204) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 9372026969911710318676) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 135252279214136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 9445615768031868780592) (lf 4630618117)) (node (lf 127005338443943) (lf 6198817656675055681552) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679563) (lf 11274649640) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 89619861700624) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 756688302966538264) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 14362001452) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202601) (lf 7305739392490930634764) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1543675923) (lf 1144003926154002462) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 86864371630108) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622509781) (lf 8855355989767643299894) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248985325) (lf 91269531746326) (lf 17248985325) (lf 17248985325))) (node (node (lf 84122774184073) (lf 131954482479168) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1144031961552699420) (lf 1614019) (lf 1614019)) (node (lf 15101321433) (lf 792710508485935116) (lf 15101321433) (lf 15101321433)) (node (lf 3326231) (lf 140750776959046) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 7969885260326791331908) (lf 1006706695)) (node (lf 31338833174537) (lf 8855193839290336739344) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738445) (lf 9371846801737359360040) (lf 14832738445) (lf 14832738445)) (node (lf 1080992019110461640) (lf 7969876220142187741192) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 80999653353768227677749252) (lf 918823944382414872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169870) (lf 86871619387416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406084) (lf 918829986595995694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 107761669537806) (lf 16175177961) (lf 16175177961))) (node (node (lf 117108257235091) (lf 10939170860) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252279746726) (lf 4295327772) (lf 135252279746726) (lf 135252279746726)) (node (lf 761931) (lf 14227767360) (lf 761931) (lf 761931)) (node (lf 140754603065566) (lf 108862657576996) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 237595) (lf 13690830915) (lf 237595) (lf 237595)) (node (lf 7822338331541218279556) (lf 900806791724892190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 6789032397843495747592) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 135256305746036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 9445795924111591833670) (lf 13355835527)) (node (lf 128104447402149) (lf 8855220860888101011472) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966907023) (lf 109955995041836) (lf 14966907023) (lf 14966907023)) (node (lf 110016382146554406048989228) (lf 9445705818034183798792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938927759) (lf 13086752796) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688745) (lf 918817891967991832) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 8265105211006091182126) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306770130) (lf 9076689875064563744782) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 84023517438318590189256710) (lf 819750800632234030) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717040758936) (lf 4295393308) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321693) (lf 123158724870216) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 107763951239216) (lf 3260675) (lf 3260675))) (node (node (lf 14899470478) (lf 15033172035) (lf 14899470478) (lf 14899470478)) (node (lf 57729259987013) (lf 10603626526) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 6124985639985762959368) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 8707755005684329529380) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 9445705833427346587684) (lf 548869)) (node (lf 352291) (lf 1144046257687216240) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 918821190502973470) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 82472499068936) (lf 6778560549) (lf 6778560549))) (node (node (lf 13745036271623) (lf 3211631) (lf 9445804941206451241048) (lf 13745036271623)) (node (lf 128105521160359) (lf 1080943082922737680) (lf 128105521160359) (lf 128105521160359)) (node (lf 1974477) (lf 426028) (lf 1974477) (lf 1974477)) (node (lf 16175177933) (lf 9076870015751124008968) (lf 16175177933) (lf 16175177933))) (node (node (lf 11745222795) (lf 116561319460892) (lf 11745222795) (lf 11745222795)) (node (lf 26941055115281) (lf 8264961083723387158552) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804250415303) (lf 131953073193006) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 82473304375316) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985504407) (lf 954858789453594670) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 426012) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 117661435084876) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 130853695766576) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3522881) (lf 7969822198936891752496) (lf 1597579)) (node (lf 125355399856260) (lf 711647907975233552) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 9371954882630858309662) (lf 13490495625) (lf 13490495625)) (node (lf 7986864231) (lf 140746616209416) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 8265060158517142978576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839167571) (lf 1080973869248479276) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 135249326424076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 131953274978448) (lf 8855392002071987912728) (lf 131953274978448) (lf 131953274978448)) (node (lf 48934106603545) (lf 1080987063388209204) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323415) (lf 7969732111551181389844) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759301653) (lf 100066497396790) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047669808) (lf 954875276826345500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14967038111) (lf 9372026971011221946454) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 129755526299716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 8707836077074692112432) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 711647910256951312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468997) (lf 1080956277062271016) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129453998121) (lf 7231916385199915925512) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 918841536031588368) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 83567178907672) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 16107044908) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084186161) (lf 8707836057283482812428) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220629) (lf 92369916002344) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 1080950779503951900) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493385) (lf 9371954895824997842998) (lf 123709622493385) (lf 123709622493385)) (node (lf 140753864851676) (lf 118757322850326) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 119309428007063) (lf 139646432993344) (lf 119309428007063) (lf 119309428007063)) (node (lf 46734412161093) (lf 1144046255204073500) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 11812167728) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 135254426697816) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 9002983993249698086980) (lf 2617368583)) (node (lf 57727649128485) (lf 79169132527632) (lf 57727649128485) (lf 57727649128485)) (node (lf 1958091) (lf 9371954888128416448552) (lf 1958091) (lf 1958091)) (node (lf 1080992018976014504) (lf 7969885227341442498568) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112159850864778) (lf 13087473688) (lf 112159850864778) (lf 112159850864778)) (node (lf 130853696299174) (lf 783709901133545496) (lf 130853696299174) (lf 130853696299174)) (node (lf 9003002018649834291348) (lf 11677466670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952553) (lf 130851414065166) (lf 17248952553) (lf 17248952553))) (node (node (lf 954846693886673028) (lf 112161125400620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558581) (lf 360476) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1080987063388209216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023611969) (lf 140748495257636) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1279072873654468620) (lf 1008922877850550356) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 47833655336967) (lf 1144001175226777630) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892515) (lf 6051171642093026263048) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 7969786164642314584102) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1080950779504230430) (lf 13490512069) (lf 13490512069)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 8855256889685120040976) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646737) (lf 963870381587218476) (lf 1646737) (lf 1646737)) (node (lf 69826572574827) (lf 82472767504396) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11745353871) (lf 1335324) (lf 11745353871) (lf 11745353871)) (node (lf 62125695672337) (lf 918817891968090136) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116164759) (lf 1144014369366392884) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547861) (lf 101165002326036) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532353863706) (lf 1008906378532012060) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 6510338135) (lf 131955086458956) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 107764488110136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3227973) (lf 7305793455477668479024) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 79169132396560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 783718697226567720) (lf 15638143177) (lf 15638143177)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131661) (lf 9371900831738748370960) (lf 26941055131661) (lf 26941055131661)) (node (lf 16309215443) (lf 1008918473160097836) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 7969732107153134878732) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 954870333990141982) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 9371909843336049639448) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 17046683700) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 7969822183543728963604) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 48932092846103) (lf 13087719478) (lf 48932092846103) (lf 48932092846103)) (node (lf 11806492703664705568816) (lf 13690830876) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1843297) (lf 139654083887216) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 140750642741316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 26940786663461) (lf 9371657637358869921808) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601153036) (lf 100066832859176) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282128667113555558440) (lf 8707655911099364409352) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957888523) (lf 13087408144) (lf 24740957888523) (lf 24740957888523)) (node (lf 25841409253391) (lf 1080947480969052184) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510599237781) (lf 1008901980485484590) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194349) (lf 82472901722126) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190542357) (lf 1008898686447255592) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 92363272028188) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905638600) (lf 1080973869248479296) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 115457138711704186634616894) (lf 135249997512726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007049) (lf 13422362691) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747322053) (lf 7527028273677414498334) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 13288562758) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 134155988795496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 8707836089169320017990) (lf 4765048839)) (node (lf 31339370061833) (lf 1080943082922672144) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630351) (lf 95661806960684) (lf 1630351) (lf 1630351)) (node (lf 16040943819) (lf 9002902895471056437256) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204107) (lf 10939105308) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 954846689523761176) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 9371846805035894243374) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 7305649321597894688782) (lf 1990771) (lf 1990771))) (node (node (lf 30238650343447) (lf 131952334995500) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 918829986595848220) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 17046683712) (lf 1827027) (lf 1827027)) (node (lf 141304358904033) (lf 108862791794726) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10551960982613777399830) (lf 1144030866671910996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504384708614) (lf 8855220868584682405918) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 7969633025762309292040) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 7305703376888051138596) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 7969885243834116915238) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 6420151563962208682000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14564270279) (lf 8855355976573503766558) (lf 14564270279) (lf 14564270279)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605864921497911300) (lf 3195253) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 954842291477413904) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758963857) (lf 1144014369366392876) (lf 13758963857) (lf 13758963857)) (node (lf 13503521126143666995246) (lf 101164465455116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175854093) (lf 139651063988252) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446929) (lf 10201071640) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 1008916274136809524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 127553281785876) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 10939269172) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 116553870213148) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 123159530176596) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 129754720993336) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 8781532981377116962864) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1080943082922541072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262138234951729288) (lf 963862685005742120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 9002749773083725561864) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793297612932) (lf 1597475) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 9372026932528314974224) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327403610181) (lf 14227767340) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 7969786150348663422988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879456909) (lf 1080971123556745246) (lf 11879456909) (lf 11879456909)) (node (lf 64325255864341) (lf 131951596797976) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691792317210438565912) (lf 8855337975369133785142) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1144050110474928310) (lf 8707836061681529323540) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 48932092846089) (lf 112163272884288) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 1144030862041055260) (lf 581699) (lf 581699)) (node (lf 1585337444088922204) (lf 891787501265010696) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3211543) (lf 130855172161606) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 8560181064089500958776) (lf 13221798021)) (node (lf 31339370061863) (lf 7379454313390888255504) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832738501) (lf 7896107275837910876200) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388457) (lf 9445525674049088651272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 24740957888517) (lf 734173610880778264) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049777679) (lf 711652308303462424) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 8855256906177794457646) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363505) (lf 91268994875406) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801187861) (lf 95660598984739) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 95660598984732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 1008918473160097856) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153061708850118878) (lf 96768029491236) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 7969822186296669536392) (lf 1008918479804039244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747289221) (lf 86864908615710) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 1153018270221033520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 140753327095916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 9445705852119044259910) (lf 13355786375)) (node (lf 97318121824421) (lf 783705504295010320) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040681671) (lf 11677319212) (lf 16040681671) (lf 16040681671)) (node (lf 62129722466349) (lf 8781623031379431981064) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603750407) (lf 100066497314844) (lf 25840603750407) (lf 25840603750407)) (node (lf 62125695688749) (lf 1143997876691894296) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 8855392014166615818286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 7969822180245194080270) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 1597484) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953443865) (lf 1080959575597105180) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 8855392028460266979400) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139))) (node (node (lf 10671538318) (lf 14362894422) (lf 10671538318) (lf 10671538318)) (node (lf 8486466154191170060422) (lf 918821190502875166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 9076437670186895654920) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 8560118002699601379364) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 8707908129171172032550) (lf 1335431)) (node (lf 92370051022980) (lf 7822104113566684741648) (lf 92370051022980) (lf 92370051022980)) (node (lf 119310502125705) (lf 8855401012569777553438) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 129751499767816) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325703) (lf 3309943) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 1143993478645547024) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174882961) (lf 123151745286188) (lf 16174882961) (lf 16174882961)) (node (lf 140203907735787) (lf 127552744914956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1224988445433233416) (lf 819744752982736926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318457376912) (lf 7896125281440327368728) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798001593970114710) (lf 13690830900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213249465437307715638) (lf 135249863294996) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 7896026202252887867526) (lf 131952334995508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 524316) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 139652204838996) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 140749837434936) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 7969885249331675054128) (lf 2483200005)) (node (lf 100616656707719) (lf 711647908914774032) (lf 100616656707719) (lf 100616656707719)) (node (lf 1925323) (lf 783718698434543656) (lf 1925323) (lf 1925323)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 783715955024183312) (lf 1006739467) (lf 1006739467)) (node (lf 11068262641749675245580) (lf 83565836730392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726248130400632900) (lf 1144031961552699436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 7969822179145682452492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 86864908501020) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 112162400469046) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105589) (lf 96767089967126) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462613) (lf 1335360) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 1080987063388209180) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 9530466318) (lf 15101305049) (lf 15101305049)) (node (lf 3408153) (lf 127557845188696) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 8560181070686570725444) (lf 1543577607)) (node (lf 57728185999399) (lf 92368640737296) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906480269) (lf 117659019165736) (lf 15906480269) (lf 15906480269)) (node (lf 1080992019110461608) (lf 8560172030501967134728) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000834017446539126980612) (lf 1008895936929988632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 9371657641756916432920) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117540287063797563540) (lf 954858784151830574) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 108861181181966) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108257235077) (lf 100066497314860) (lf 117108257235077) (lf 117108257235077)) (node (lf 135252279746710) (lf 112155286667292) (lf 135252279746710) (lf 135252279746710)) (node (lf 1007709) (lf 1144030862041055296) (lf 1007709) (lf 1007709)) (node (lf 140204243271902) (lf 118758262374436) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 253979) (lf 13691805772) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 918821190502809630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 8707493781512778776584) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 140753863966836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 8707908156658962727000) (lf 11208417415)) (node (lf 101716705222823) (lf 95667175669776) (lf 101716705222823) (lf 101716705222823)) (node (lf 16040648847) (lf 112155286732844) (lf 16040648847) (lf 16040648847)) (node (lf 13429720636300764741676) (lf 8707908112678497615880) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671497359) (lf 109964249595932) (lf 10671497359) (lf 10671497359)) (node (lf 35737416622097) (lf 1008889885857579032) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415315) (lf 117659421818926) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 8707836058382994440206) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 95668450885678) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416630952) (lf 112155286732828) (lf 12416630952) (lf 12416630952)) (node (lf 6241820701) (lf 131954818023496) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 108863462883376) (lf 3293443) (lf 3293443))) (node (node (lf 122056462221454) (lf 15033983072) (lf 122056462221454) (lf 122056462221454)) (node (lf 40136939708425) (lf 7527091324072197799966) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 6493920521460625080328) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 9002902910864219226148) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 8707908128071660404772) (lf 286727)) (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 954849988058808350) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 6493929528659879837704) (lf 15906709733) (lf 15906709733))) (node (node (lf 22541129293831) (lf 3244399) (lf 8781713156148537688168) (lf 22541129293831)) (node (lf 128104447402121) (lf 9664102416) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679505) (lf 139646432870444) (lf 1679505) (lf 1679505)) (node (lf 15906676941) (lf 78074720927756) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938911367) (lf 123156241842204) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695672361) (lf 100065759117336) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 139649654702126) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 90169885884436) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171548823) (lf 963865988708352046) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 139646432870428) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 9371909871923351961676) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 134152230699056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8560118009296671146032) (lf 1335443)) (node (lf 1368103) (lf 783705503086903312) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 131951999451166) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 112159850332176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430150867) (lf 13422362668) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 140746884644876) (lf 16175194287) (lf 16175194287))) (node (node (lf 97316511015053) (lf 918823944785068062) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 116558433779736) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 15033172020) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 8560027921910960783380) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48929945346069) (lf 1008906383028650038) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806492703664705568816) (lf 963882476215304220) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 2089183) (lf 139652339056726) (lf 2089183) (lf 2089183)) (node (lf 3440913) (lf 130855037943876) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 8781623053369664536624) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 7526983229984559317008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 11274715176) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 7305703361494888349704) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 111060205011083) (lf 1080953530431176720) (lf 111060205011083) (lf 111060205011083)) (node (lf 26941189316623) (lf 954846689523630104) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 17046683692) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084153393) (lf 8707908114877520871436) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 29139004465171) (lf 900812295390167080) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 10603446300) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493337) (lf 131953610063926) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089087) (lf 127553416003606) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 139651063988288) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 17046683676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 12348489755) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 140751984918616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 9445705851019532632132) (lf 4764852231)) (node (lf 31338833158153) (lf 900799095143497744) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663119) (lf 131952670539816) (lf 1663119) (lf 1663119)) (node (lf 1925227) (lf 8560181037701221892104) (lf 1925227) (lf 1925227))) (node (node (lf 112159649513604) (lf 89620801110044) (lf 112159649513604) (lf 112159649513604)) (node (lf 130853696299150) (lf 83566373732376) (lf 130853696299150) (lf 130853696299150)) (node (lf 1761367) (lf 1144009971319963694) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 134149948997646) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 116558232961156) (lf 116553870049315) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772813353) (lf 139646432804892) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 15033172032) (lf 1827037) (lf 1827037)) (node (lf 70926084087873) (lf 96768163708966) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 12027664485213765386246) (lf 783713200876404766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 6124958618387998687240) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8707610890496253411364) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8560081975002093977638) (lf 1106053)) (node (lf 29140078370853) (lf 684626310076760080) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 10603724830) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413))) (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 100065222246416) (lf 101716168319113) (lf 101716168319113)) (node (lf 1974497) (lf 1008906378532012076) (lf 1974497) (lf 1974497)) (node (lf 69826572574767) (lf 90169349013516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6420178585566483398790) (lf 548892) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416572945) (lf 954846689523925016) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804653068487) (lf 112155286831156) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706416615636) (lf 107762072190996) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 12214255644) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9372026965513663807564) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 108863999754296) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3260741) (lf 7969876242132420296752) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 900799095143366672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14564270217) (lf 92362466754600) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 7969732104954111623176) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 117657408552976) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 13690830892) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 8707601870102859120652) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 963859941058854942) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412517) (lf 8855446045267516456984) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332377) (lf 918834384642506806) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050111280365750) (lf 8560117993903508357140) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31337759285257) (lf 1144014371850010678) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865271344) (lf 1008922871206674460) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 12987084341976450695256) (lf 9127813128) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195157) (lf 118760544075846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 7969876246530466807864) (lf 13221601413)) (node (lf 31338833174565) (lf 756683905188560912) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601103884) (lf 1008898681950699560) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13282160193960348811304) (lf 8781442887394336833544) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 24740957921293) (lf 1144003925214478352) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 10200776728) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 11677368366) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194345) (lf 7231799294908138962958) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801155093) (lf 1080956280485314600) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 954855485616750620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265118743802991411352) (lf 13422362688) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 115457138711704186097745982) (lf 140747555733526) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 828746454143238280) (lf 13423370312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840344261) (lf 8264898036627138740254) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 14496522328) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 135255500439656) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 8781623065464292442182) (lf 9597689991)) (node (lf 57728186064937) (lf 9664036880) (lf 57728186064937) (lf 57728186064937)) (node (lf 1958111) (lf 918829986595848236) (lf 1958111) (lf 1958111)) (node (lf 130857723322570) (lf 9445624753240890982408) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 25839664226315) (lf 95668450738204) (lf 25839664226315) (lf 25839664226315)) (node (lf 26941189365801) (lf 963853888912719896) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426915254295) (lf 7896125293534955274286) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 7969741115451901263886) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 360483) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542185) (lf 954858784151683100) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 112163608428616) (lf 1827019) (lf 1827019)) (node (lf 141304291786976) (lf 118758396592166) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10551960982613777399822) (lf 1008923977362178134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14430052551) (lf 95668115193886) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 8707502788712033533960) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 7969786163542802956324) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8707836071577133973542) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 684626311687372816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 112160789856286) (lf 15638012103) (lf 15638012103)) (node (lf 16443547813) (lf 108860778528776) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 1008885487811166224) (lf 128105521225897) (lf 128105521225897)) (node (lf 16175079629) (lf 112155286831148) (lf 16175079629) (lf 16175079629)) (node (lf 13503584177088541573166) (lf 107761535320076) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 26939175854089) (lf 89620801224734) (lf 26939175854089) (lf 26939175854089)) (node (lf 91882494582086001678942224) (lf 1143997876692058136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 13422362676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 129752305074196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 109955995041827) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 117653516058652) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9371954912317672259668) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 130854232637496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 9002893910262034235440) (lf 1409392645)) (node (lf 100617059377319) (lf 9663905808) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1008898681950535720) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 9445471630853560107016) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793767399558) (lf 734173610343907344) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 139647641436176) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 1144030862041055276) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084202605) (lf 8707655913298387664908) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 11879456905) (lf 10603749406) (lf 11879456905) (lf 11879456905)) (node (lf 64324987297813) (lf 9372026936926361485336) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691760790363645214744) (lf 109963377180726) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 8707908119275567382548) (lf 1040507) (lf 1040507))) (node (node (lf 10330573028832560988168) (lf 123156241842240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 614467) (lf 1008923970718318620) (lf 614467) (lf 614467)) (node (lf 1585337444088922200) (lf 9395462156) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3277079) (lf 134153707094086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 8707836081472738623544) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 7822176171160722800656) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480325) (lf 8855337967672552390696) (lf 15906480325) (lf 15906480325)) (node (lf 128108474212521) (lf 7969822176946659196936) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143932933) (lf 89620398571544) (lf 42333143932933) (lf 42333143932933)) (node (lf 91276186993368266130636814) (lf 7895918115857467949080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510330671253) (lf 100067235512366) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194289) (lf 96766553096206) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980732527781374738436) (lf 95668450738220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 3490021404) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627771322520) (lf 13690830912) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 140754603131118) (lf 101166076067876) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 972878684850667656) (lf 1080976073842098252) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125908377182341) (lf 819741997224263710) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 76974940848136) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 135255903092846) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 9445777909713082318918) (lf 10134610055)) (node (lf 101716168335525) (lf 7527055287578597376016) (lf 101716168335525) (lf 101716168335525)) (node (lf 13624729743) (lf 1144009971319816236) (lf 13624729743) (lf 13624729743)) (node (lf 13429734148749317144652) (lf 9002983960264349253640) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9961448974183116652550) (lf 107214597963804) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622121) (lf 783709902341521432) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366625961301253300994070) (lf 116559910174766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 7969885230639977381902) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 139648916504620) (lf 47830836371463) (lf 47830836371463)) (node (lf 11511025036863824265240) (lf 11677319196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321749) (lf 116561655005256) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 140748629475366) (lf 3219847) (lf 3219847))) (node (node (lf 122056462221454) (lf 1144031966183538774) (lf 122056462221454) (lf 122056462221454)) (node (lf 1646665) (lf 1008893184392462366) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 81372987424776) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 8707691955289546227748) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8781713119864653971494) (lf 1597575)) (node (lf 125355601207458) (lf 8855121781696298680336) (lf 125355601207458) (lf 125355601207458)) (node (lf 128106595147913) (lf 117658348077086) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 130851011411976) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370119) (lf 3342711) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 7822320286348798918672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16175079569) (lf 131948912050220) (lf 16175079569) (lf 16175079569)) (node (lf 140203907735783) (lf 129751768203276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225005488064806924) (lf 89620801388574) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 131953275027624) (lf 112160387203096) (lf 131953275027624) (lf 131953275027624)) (node (lf 1777753) (lf 1008922871206674484) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 140747421515796) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551489900678) (lf 1335348) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341871) (lf 139646432968732) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 123159664394326) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 108864805060676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 8560181059691454447664) (lf 4630683653)) (node (lf 127005875314855) (lf 6420178585559972954128) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663115) (lf 8264925063722461151272) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 819744752043212816) (lf 2885804043) (lf 2885804043)) (node (lf 11068532859376786292772) (lf 783709901133414424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530437) (lf 1080987063388209196) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084202545) (lf 8707691942095406694412) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161191059) (lf 92369915838504) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 86865713807388) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441764505) (lf 116560447045686) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248919773) (lf 101165136543766) (lf 17248919773) (lf 17248919773))) (node (node (lf 119307280507029) (lf 548928) (lf 119307280507029) (lf 119307280507029)) (node (lf 1663171) (lf 15033171996) (lf 1663171) (lf 1663171)) (node (lf 141302345474265) (lf 11006861348) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 129756868477016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 57727112241161) (lf 783705503087034384) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 9371909852132142661672) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 8707745983091911983112) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79174300680324) (lf 1080953530968047640) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403519221927) (lf 7379454317788934766616) (lf 131403519221927) (lf 131403519221927)) (node (lf 9003002018649834406036) (lf 963865983540789294) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952557) (lf 118756785979406) (lf 17248952557) (lf 17248952557))) (node (node (lf 83572884127876) (lf 10939269164) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107986675685179542) (lf 117653515894812) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778315) (lf 1080981565829988416) (lf 778315) (lf 778315)) (node (lf 2105473) (lf 127554355527716) (lf 2105473) (lf 2105473))) (node (node (lf 1279038238836817932) (lf 1144026466477916236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 1008893184392396830) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 5460875831733246869512) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 140753998184566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 8781713147352444665944) (lf 13355901063)) (node (lf 97318121824393) (lf 9371729694952907980816) (lf 97318121824393) (lf 97318121824393)) (node (lf 1071978770662473870) (lf 116553870114860) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177963) (lf 8781713103371979554824) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 112161125400604) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446959) (lf 10200973336) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 8855446057362144362542) (lf 119311441748119) (lf 119311441748119)) (node (lf 64329148440629) (lf 8781623034677966864398) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 87421443301523) (lf 107214061174830) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416630936) (lf 116553870114844) (lf 12416630936) (lf 12416630936)) (node (lf 6241755165) (lf 139651399532616) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 118759067680816) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 16107462768) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 8264961087021922041886) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 7305577260705321746440) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 9445624768634053771300) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p30511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431a38cc5d50e3221a44528898a2eb108c305865aa2e7010c057801901c5067e0cf8f0d03623e420cfc1af036a3c4a0cdc19f0036066a8b8c36f22d545be104804d043945b61c985910ab545ae57f83751a2545a609e815ea2cf10bc2e247f191221fc23f9c8270fe54596310864ca2c718641125161898e15ca8afc0c301bd45762cf81faa2b7040c015515981a62ea28abc81910f14556311806d0c9a1dce3b9886e842f080401c82bb042d454e061810ea2a316842b9514f8186038a39ac6f50e1d1cc639885e10e690926105863f0491205e1c68827102d201e4508806a29b18dc3a8872e8df712a437d4895914a225223cc4790ae544b6030912ca2970d0c11951498f161dce3b9883507d1451e31683e9876a0fa28a2c3b500da0faa8a1c05f00da39b28a0c60304361c1e383913f8fbe225e4448896a27b082c31d85f0a27742a43c55139828213fc2585137850618ec0398244a26b02543edc7db226722943c647fd91361ff2898c64b046244be854886e8ff3228c3fc512d876a0fa404a912b906a228c3c55129877610a4893c04907bd44962f886f90ae5448e317865ca24300343ec88a30ee1447e1c883a6878f0ecc1e34e8b80720104745511d8fb2446e4518834a233446488d8f71049a3d7a88dc26504b23d4a88ccf551f02094c7b351178402085a88ac0710161444e3cd87dca2230cc42fd803d0431443e2fc84050c9920261bb87e51146202287ec13d02c103a62d5875a81cb039400880e88ab7156c2d950fb8b461ca43ac50e383ba0e640b681eca1b71c3438585f0a17b16d42adc3ab089f218443188228897112c2ad844e98b715dc29685ae84471e0c3e841698b4e1aa43ad416382c6004c0b440b98412011c30b828f044502de05c800f016d1f8e03880b68eef014c1ed4775801a1ddc3ba4453818a114c07147bf8b6a1d3c1abc8a910b1022645087be810f182c1ec408584160d4c1428246800f017402f806100b6044404480870232021476e8f431efa3db416e83570c3618fc31d8fb91f6a001c238875d06461bac2458fbb0e92316a30fc5fb042d001e02c91071f62001c00082751eb617ec3f1435780b2441c7d8820b000e0004122824904ea0d5c7ad8fb90bf6187c3f1c64d10e21ddc3ed821705763ecc3718320810b017402d808508da3b32042c08500b611b4285c46b1dc9021604380850112017c02d805921f6142c87e87e3220e11b477047e38416190416e8ee1082e0a0486d91048a1743ec04380850112017c02d850b21fa0ef402c8641219611b43f183f503162c6a285d0fb0a16021c042808900be016c87e82dd0c82082c1de80590fc60fd485e90dba1b6091a85ec2371a6d1f8e1058415081a3b7c76d87e3217a438c76984471d9609d477180510c260882886c4170cc5442e28283f4a213131426a8572a20f082c31a8281048944161de84170c660fd2881c05302c9202e875880aa203228c43750ffa11e2eb40698b64a1ef04f40ce50db83162b7a406c8891019142e08c805d00be016c02c833d21b6142c7668f3b1e7a0b7486550db867a0464043808900be018402d8059000e000476e8f7d1eda0b7410582490486175c2ef861b0c7618d413a8fb51f623d6c2fd87e30c9a436c43887770fb6085c15d90f71f65142e02f805b0a1643f62368ed4a1bf11542b9450b80b20cf4865820b0c82091c1de81190222017c030805b21fa437c20683f50b42142c8688463063615cc22a8585094143f619e80590416190412390cb010e022402d90fb05be0b7414082751dca3b843f18ed2a1f70464030805b21a143e62538572a1ef115c3718688a1eb161c2b950f3a1de19323d7c8a50f5d220e4518882a1e3118c234850b0ae543be8758870a1db186402a83dc9063215c41850eb914a1f6a874c31b0941439e0288164a1cb141439947e38c3a17e40038001217a19340698879042e1e063c087e2a1c712dc00480010bf21874326888f079121464448850a1ab11b423582e68f131f5c2da878910c91f3686a87cca1c31a2c17350df9db63dec16e8f6aa1bb092431d863f0eb9436e7cf90cb1ed543661058248a1af04f40cb50d591562162869c15b02ba00aa868ced708da3df2867c5a9021a07ea866c5a70d5e1d6a865c20b0c820922416c82d0f37226c3cd50bd8c3a42f23d8c8890f6121fe44d887ea193229441550c78c82091a424c8ab1091212e3e1885a8fdf229c3f747838f06212a862c83110ae1f82861c58b08c1430629b882b114a213a85fc80111421f1285ec009000217e41e3864d111f20ac45288708ccb18c432d46638cc6175c33247858f0a223a85dc2531ec542ce1c790b2a17320743e1c8a70f851ffe45387fea16f0efc1e08572a16b0c541d550b3864e0d42858c37903ad42be0c281f8a15b18541ef50ab8fb242a645187e4a13342641d748b191620e9c412c7891049219e3b988670ba91fd645587f4a14f04f401550a5894e137a851c1dd062a0e4c1d581ef2143206c84fc8ab0f99427645787d590c61f52454c8ab1151426e1d59099915222ac40d50978722076c17883ab019e208c0f287878f0e1f2284ac1db019e0794849c11f21231f0c45387a4a11f423c65780d114dd423e06780d9154d42360ed857b03c5422e0ee8591072607b22dcc0ad03b116de2dc85590b6d0eb61b6838f0759) (ReplayFast.packedGroup 6 0x218e1dd923a8c7f0ffc31f48618c5e480242bc6b923a9215602f91b490a701b48f3461f8402187a0f1c1db03c507be0ee81ee842b080410a421b8402086a109c20104250866100821883cb076c0f241df83b6077a0f0c1db03c10f2e1d983ca90870d9485941f183ba07c20f6c1dd03d907ae0ee81ea846b080c11a422d840608b21f5c3b507d508c61018230845f080c117474b8e6e1d2a3a6c7370e990fb61da83ec8e9f1cdc3a74827880a48c23ebc8270fad1f2e41387ca8f57209c3d5481990c621823bfc8190efd1e5640c87948efb215c3be483b90ae20ea3dcc8570f711e7642b879c9083224442147a991221ea2400c8a11001204e45388128ef7229c3bd483f914e21022b2c8ab0ac9200e45588028f3322943cc477191461dc2379c8930de5175643685d4902b21ac2ea456590a61592409c8550ac910e641f8438871b20541c6481190260e323bdc811071900363bd800c8ef31de400647718ee200323bec77d00191dfe3bf800ca397019c8e5518380fe460a8bdc1cd22f546e603691b8a3170ef48c551638412458a89bc20b226d085e2ff8216a2730f0489c514780da451a745c03d1d15444613491108eef0eec3bb40878776021a122c20b048908961048224843f082410f422184120882121c20b04850f6e1dd83da87c30eec1f043f5877a0fd2258c3c109610876104821c87bb0eec1ee43d987760f62904c5a72411480e31e9202810b01f4042510780f2441a865c081219543b61dd90eca47711641ee5239894e144a3f1c27f02561f8a8e3c405238d48de14190c68467188c101922b04651356039820b04fe0b7412244c580920ef430a851b07ba1354262889aa46b1ad4323519b880a466a919c12b235d48c601f919aa45f057c916c02101bd44c612c9130a20310741de850523151f9631087e5220245928e7c611239d1f263e4838d10c620523f6c8190fd9476612e91d8906b15a428947e584060ed43f2883504660fac19e84e70339486e31b921aa263080c16486bd226144be897864aa31b0124214918c8ee718843b951c7807e443c447919a9113097444447bba38e1eea915d12f0c9948a63ba883686ab082c1aa4847914e211a8cdc3b30bf2466a913c27d218d482e02f864d24164852912d0b9074948461da9210a44704fc2b945e78bce1cb28b0c4d722c1488610182d504610f261d983c8a43f17dc326521d840608ca8ecc2030c4647628d3c20323960b548d351498c42452290dc7510e5948660898094a42f18841f450c78416431a90ac0310362025a909c1050055484627683eaa347080c8d150c786a6431a907c5f90c3a1af4325520d8232025231fc5f722c90d5631f8354a2af1e548ab864aa417455c3ca52098d5e1d72903c82b012d481609d81a702f947e60e391f8a39b44ec048450f8a1e47328c0c07f2301130e261857288f711ec2b95203877a01fc28883f4a4030a648fe47bf8b1e1efa8ffc52d164d47f6368865e90fb229443e489b887615ca3cfc8a30f3d221e44d8886a3ab0ae42fe844723a91fe63fc8316a3eb18b40368203059247d28fdc1c923f3011405a51f7899e154a8fac66904621a543f68819111946de30591b6a3e7169c85b51b789a246da407c8ab101e0e328e1c633238547c609d81a7096e00fc0ac51b58406095c8da51ef8dea1cb28f6c839239547ae303866b0d961a228f4c795103220f41f3c3b507cd479e1a091b8a3cb07248f1c0450161478641a88a3109a14da8d8c06d236246e28efc20b218d13960dd80b489c313842b484e4a36346c43f643df87760f7a8eec3e9107303dc3d188388ff31fe43f251278c5a01b489351c58c6a0a1c21591c4a3b700fc25b813b079205f441487b391461eca8ecc3410465473e1dd804f239d475e03091b3a366025a04dc20301354756334867aa3a704ec0be51818c660ef420d9180a3a312ac2b9510785ba441a8e7c45f07b9470e30591c2a39b14242b9510b877a18c420d910aa397189c1f451c98822197a8e3c819113d21a645288690ba9091e1058246a38b182c330514b8406017c04dc62b22950266335868880030264000809aa387104432d435586aa091a8e0c3b3006a0f2287bc1bd21ed46de1dd91b6a37f18b489651338f861f3a415d133105546f601a91a0a377080c315834d046546de02991b6a373080c3168232810b18d404251b7884e0f7a8dac2c70461469e41d91a7046146ce3ca91b1903220f48a351af839a0a5405b51ad8b5607e28d5c8770c9921e643c87ec91130d0419a8809111146a6007801f0c2a133c1ef5127a24e1fb28d3c8570fd5179e2f386b08a0717d432644ff8a0613fc2b951a58c9a446c43751a3859208c28d0c3b30c0212d41e45127903220f41f4451b877a104c89345198a3215b428d519f8a7e46762538516a33712dc1e451998aae0fbc2a851978c2a133c89450ad877642b28cac34d111121e640c88790c91464e8b28061232321dc8c7c0970f27215c3c9518d838601c405a518b8c7a01d41fa5189808604948a751878c121982888c201222122261018888833706740cd801301fa02c28c2c7e90f47226c3d151838bda17848c0c50707e945fe009800f032d45f600781989113188c03482328f6f22243db517b853610cc05b517983ba1cdc2c783a10e9a42740f651778b420fbc28950c78102)) (q (ReplayFast.packedGroup 6 0x146428e84a70aad4e8e341867f0be14e86182808b02454e7e2d2819503f14e762c6858f1ac54e6e2f085d70e1d4e662bd937aa72f06140fa53958b4a061c0fb53938b4a061c0fc53918d0a11829c7c57b26f6212c2d9538d8af64dec9c5c84b0b694e263e685b6a70f16dc08f87ab8f5621929c2c305011e048a9c1c5710ade145a9c0c1ef26ff1f342d9537786364dda9bec8a9213e0e849af81ef0d1645e6075847ea2ef129c2d083ef0a7a45dc28a871102d645e29bdc0cf03c94de63668098a6ef08dc17453758b4e1d629b7c2f126dd3f9e718900704be3f9a9b9c379047a0a729b8c6af05d14dbe15482c0a6db08dc1af536b8eda4da6352875aa6cf08dc172536585ce09f41754143895e050a9b1c04501654d86347935f8742165c3a740c7887e031a9aec61304414d6e37c84b0a1af0d4c03e90d6a1c303ac87053598c26087a999c58126654d5e15482f5058120563be8814a6ab0e543a643a786de0c441d353538d1e1d3a9a8c61107bd4d3e2ce876b0b894d3630a83dca69722a43a753498956050a9a3c251201d4d162538514a68716642a085c4a683166c2e25331851e4cc299fc59f215d4cf638b8da2a677052c0f153398abe1132260c4c10ae54cde38b874ca66b0c9c40753338b324cd2224d3330891457607d915ca66b14ec2e2533390821f1a998c04701694cbe30b821e8f7b1f0c3de532d82d61c441ae532b846e0b8a994c0d301e60bcc0f79327823e4c963d487d2a647017c200862d012e44ac1f553218c0a4a7a98ac26126294c7e0238220a63b098494f5201883e48028e4c60b23914c6e95f833310154c6602d811701214c5e0d7929d0fb6000298ac041257e43148d050a780ee429a989c62d04614c4694f811922694c3e0198119226a4b92003c097000e0002986c59d0eb14c2e317860d26131b3c32f5307806a06d4982d20723414c0e306865ca33700c490a882b2335180625d860085c301e417053018c46193297fc623221d4bf60188407250d4bee40d83aaa5f30cc410952d98c324b628bac6cf22e94bde1318603066e024497ac7db04314bce02892c2a4bf181492f52f18096059a977c61900aa0882976c05125294bae02783daa5d3045c89652e7806206bc45052e58bf64a7a971c61900aa0f82970c621080600cc2fd9156a5bf00d404b528d8bf6187435e928d253d4866017805b2431431e13b90c6a5bb141c20788a6a5b70a2411052d980aa0f7a8abd15701294b5e228845525a54b5623192d38a0213ec2b95265a4ca08628d5c79323554b4616a925ca59f13443bb52cd899212fc23384710ae54b2e305842310c54b2602a92c4a477014c91d4863809e218a963c603253d4b1613d927c88f7182c955447788ee11ea8d1c62923454b0e148927ca57f0ccc95f46998c12196a34bc6970b9a1a62960c605078d4ad6314802f02264ad295fc603043131061988c40a57b1ba4211865ea5771ba433152b987ee198a405c80b06ed49969328158a56f18a411852b585aa025489d8230a56704d43748324a56310b4331441b8c66106c33052af817a0b5407b52ad8c6a1982955c41107b94aa63208244a54f00bc089805b239644ac04952a580e602d2951c1c322294a863d987d8a52f019494b529f80720ad488b529d807e0cc410c529b89ce0fb294cc0690682487294bc0bd022a450294ac617044149a69348870a527159c28b529180e2070405a528f8526011c93e528da1d621c43255151894e4542945c0410c0a4a1c198928990661e0410c5287896e0f22942d2490fb14a0e925864aa5030994202927f8c0a445c86283c8a4fb1834110527b8c32088293cc6e90cbd49de02484250165478690884ed23c148a609d80bd006e48a293ac071038202ba914c3b524524842939c047043943ce88885fb21e549c63bf926f907a0fb2936c07304fe02ba935c5a10a2549a68758218a4cf01d420f80b2a4cb1ec43ef5263809210ac0594c4986c60d7c1a08c48a4c317ec32652458c46491292fc041079212cc0b2525d8c46097c118525b8ef620141a850b380be097c90a44cd8c764362170c2e12165130e26684c2a42301ac90848118fe2204292cc5b31026216a92bc06723960b2c41c46678cce1a5292ac529155d494e26c83e0a4a30954429482d8bfa02f401d82b901ba20b41e346cb8c5e181c365865c8da31b44891524f8b0a1d12926c7c32119476603491d8a49721bc924d11b228d469631083e90bf24692923c5ab03f549162fc864c8c0318041e4524382e20faa920c2c704611de63bc80f6a47f012491ec60b07b945061639140a3df18c433051b1868246c27fac28700e602ca7f2c63123dd3f8e7f28ff51fc609647f547798f461de2328c27f00e64372327c6510b8e193a79ccf5b1eba13b479c523b89b242b2918c6e70cc5480603a88a4a3cf16a40fb51db80e206628dac88f2369475603282c70c4608c28dac5f90c9518e631c83f4a263019c89851a78c220f728c9c13d03310c7e36a831ea263451c31682c72261450607b9185046144c641e87ed04613f968988ff104aa3f92898c25d04de3f8286ec2df216718ec1224199833222ae2d481fa914f19041fa48a58c660fd2451c1a723b5131620984c4833701dc0cd48a18806464a449c2012281224631191308bcf18dc2f3486d8c4e469a435c20b21b9) (ReplayFast.packedGroup 6 0x491a8adc10922b5533e2d3875aa99b07640e980710165484e1ce81ee820f042c9094101820e0402a65c0f3073a52629b7d36f29931fc43e354c7a2a6003c8a754c580fa0912a61c5ab215d53061848cc0a97f42e41d554bd830a18f2a4ed0a10755196632c831b29392fae1c8839317d521ae4358079248d33fe17e831519fd15d62ba90b68203040401554bb8f0a20824b5c96912d617c2a4fc43d0cdd1c9e393949ea9730e4c1c78bfe98e30bf41848c70a96f013493e54b3872252caa5ad0b9075d52ce1c78cd2a96303cc0f754af8bb2175c39954ada7ea438a348c8830d2152ae85083a487c3013c1f054a98b4e1d52a53c073048552963af90cca9470c541848cbea94316ac3ae549f8e4217c2a4ec237015a0a92a4dc21921564872a4cc59503dd525e1c981eea92b1f0ca2b5493809a0882a48c1790b2a07b29d0c0d327414ca61ce9328a623098c98852f7807a4bda10ec27704391efe39b87bea89f00f4a2754438862510a8e6c2572399504e02f9412a7f7188c9fd53d580be4f529e9c40127a5001e01c8006a61f0994987519b880a466a940c041250147b603391eca56b019495a51a587f646929a9c39f26a548d630e9234a87f180ca1f53eb85fa4faa1f4c06107d14dce04e937283d716540f553c780624f1a416c11510594e462c59390a5ff097497f50b3881642ca97cc03d25f14a36132928ca57b182c95e52e184d64b82968c05f25a149fe020927ea50f00fc943524180ca4902379c7390de510e61db843891130694444547f8b2e51fa99bc39b266d513603a944ca83b04d4a0e52c180824b02989c06d2625472631991c8a37b101c8de4601807e180286bc1bd21ad4d3e2c2934ea91f0a2410e52dd80fe4b728eac25923a9523635c8627059619a434a463d8b5218f2a45c61328a5494e30a9252a47f10ac91f48a78102229a8b1c05522c552261d0909f1152165ca3f81ed0e2205ac28b54878af216d29d9c57f276552162bf92252765520e2cf85470b8952062bf83a921724ecaa3fc3a10e9951f611b8358a66f164c99b547b86120e92a3cc57d26f551de2cb909f115207b41a2874ca8af15fca2b463d821a07f2284c63d0a120fd2a3ac7650b1e16caa39c16d211551c62c6857b0b651d3e0ca81f48e9722a43a7874b0ac60d24407532583de4c94090546f8b2a05bc0f6546d8a5216daa35c30d212951a62d480fd03f5519e2d9946586ae1d32a31c5ab0eb1518622785b4a8bf06141ac545d8d4603a2a2dc07904915166029916126a1515e06881e4a8ab01cc13f80b2a6bb011c145935ca8a70134112466b8876437a307c60f0cd5514601985fb1141513e25c833702b1497602f925ca89b1064a03544ba192497a929c05324a548d62fa92348a3748042d0841f0c16146c91f8587094e226aa24c0410c0a0f22955c60b08224aac04083df114a511e2c3944588764542a21c635050e3fd424c865ea88301c409e81bb033950fe19b8218a7c318449f0512fa25e08c2a1ec341046550ee23582eaa87317e42028890a51318140209288a86f02c405981cd053d21b6036886ca513180419b9288a86b01043029116a84309eca1053d988464f62974c62725d1463e94e81af231e1f8298bc605262d4a76302929ca86750cc50b814d145150ce0aa814f141d50c631986070db6105c32d53d18c66181c9e8542f8fb21ecc0be542d822e0252a15c14f043150a6394851ca84f10349ec5425881a508e22b90eca84301349ae541f80a24d72a0ec45d01c9506e0c581d2a83306ec05753ef8c6a4fbaa0bc82b2429505630b92daa4cb180c19b926488370a4420d541384ae0b1c0d48341263244ec11654118c1a1ba4146865ea81f1f6c88853df8c2a4f7aa06d0ab222d0fa61fe83e8a8171ba414b92b0a813133c38754078266010c05954058c0a010489ad135222d500e306841aa803094404a53ff86a6090a9fec59703dd4fee2fa825f0c954fe655893f7956e1d9454d53f5a1420ea2954c08125514fce40e83a4a11f423c51b47fba5ca0c5e3fd8316a7e3111c63747f985921fe48d15323835613b499153ef8db619728a0c06522814f5e3088049084a4f5a9f6d3c925f146fe12b91bea39b017c8e691a2a7bf10849ef53e98c6a4fa253dca7b27d6299417a8a98a7d70bc417f8a6c94f7297c53d830b14e94fa6142865ca7cf181c34485df0cb5444e88980dca7cb42ac8d153e384c64c8289ec4e722794f6e30893daa7c3108422b93df899e0f62970c06125c14f760368890a4af02f408a9256a3bb019c8ee52e584ca4b929edc45726f144f603083ea8cd719ac89e53d98c224f5e22b83dca7a7018413393d2a7ab096c9e9c1b5012d4f4636d865aa79f1b6c95853cd8c0e1b6c216865aa55b182c21392aca7971ad432453c98fb60242003c007042d4f1e02e81a301214f1605e811501b9455e03086c30bea09c4201862122ad001e3f08793000d45d63179174905b111c41653c3910220c41e347fba1d61fea9e0c59127014efe3ee887f0cf1474e273833d00ba068c8e953bd8596045418b53bb8c6a09129dcc50506b94ede1c983a8a76b43ac438864883d705bc0f553b381b207929d8c23706f20a929d7c52d15414eb6308860f09b5207e403881e8cdb19b42b953ab8af64cea9d4c18f032600aa9d3c58f0e6e076c2bd8812a74b))) (q (q (ReplayFast.packedGroup 6 0x2efa381c11116c10abe16b811103b6033c384870301ca433c6dc8dbb1d26528c1848c0b1a223554698839927660c9c3e0909f101e0abc1558e9f1d1e43343418d69044a4ff402381171bad36ee18d90cd019e044407295271d4d1c0e16b8dbb090a528c3818f8a9b771c2416b881106360bb486695271b562ede6b38395075620743e19479176d1c2606782d7022208dc6dd80e50e123f744088e930612302c6aa93b30f82427c81593fd219a35a2815c0eb2a353f7608880e529463a4a6ddc4850e12528c6dd8f8a8e131c24a6b82d69bab359c1b88b309b77549c86682d68e13204416b831b05da08dc3848d1117ee34941ca85970ec60eac40d909f115207b4a3f8ccd82d61c441b047098e8e044440882d7063608dc06795271d4e33343848c231b760cd41988fdd0c2e3d926ddcea703be3c7c3e0804b1152457c9af8d658d160baa666c379245e55cc78f4beb853207625dec14b1e15185e30b9452976f308c6a18d9529ba511c6cf4811a19e0b5a3fbd0bf03bd0b5e66082d71a010b663b78f8a85af2efc16b881118e20b643a5c769299d0b665db8d272aee0aa43fb82d91ad21f3c3a54bb7aaee2fdc3fb8c0a902304441908bbf18e204446e28dc30552033c74991531dae03cc5fb8c0b17d655c440e947b07162eda16bccc1177e340469382d710222c463b4945c902331c4abb8d670fef0aa416c881d019e076c1d28bb707161cdc6d542d7977e349c68080cf02220c8463882d7115603ac3fb8391072e313c698837916223a4c0a595648fef0aa40678c7105b21e9408f42d9819e1f0cab8855d26f50b5e16c8111064231c43fb875f10220aa406781db02223de45db87c3103a0eac62782d7248d2ede06781db26f6077c2ae82bc85af0aa43e0838b0fea36ec075915f05ae0134021952a8fef1fdc408c3911acd1fde074868b0552033c408937b0aba55c43fb82dba9a20b6a408c2a90f821fd4a7e42d998e20b645c08d111a4a34a466683910ec60eac84b881b0ab222a49a942d998e220441b18bb716e62f045de8b992a3a0aa4abb87370ec60b641d24bb79a0255dc15480cf06c62edc9bd85590aba55c4456881d28f635946b4952726a52edeabb82a906c61f043e187f5103a51ec6b28d690d1e0b6c2c9c0eb11550b6640d88a90fea0b642c982db171a2edc075874e90231dbc088832118e220445e08bbd29922e62408cd0102220c8463882a92aee3754abb82a9019e076c9bd81df0aba40ac15ec3310656204415e502baa4e40aa6eac0cf03b6549c6ea522d809648b49784dd59baa0e2c815557787220e7c6b454c98ec63e2a9abd35729924ecaabac7c903bd55ce0a58b30aae3076c3e187ef0ef6077cab7c32d057955b611b8360aad703ac99555698ebe533a917c04b245d559e1c7947aaacb5594785438b8f821f1c40787f107160ca415e55658096457a3bfc14702a21dfaab1c2ab071955860c585a1233d557e2be815503c555761c783a8a1c30e84870555b808a057aa48c39929210dae3e181e286cf0d9c684836f1a610d9e1b3836b1a215566009801b015d4a560269294aaaf106428a5521aa423e4aaaac76929a91c263b78708aaa71c5c6cf4709aa4e3e72381d0cd2a4d172638485c90e0555461e28e96aa9f16a485b554d88fe0fbc250554b8032003c0715549804a005c06f5477873651dc3e055478b2e0e840f65545874251daaa1c04328a94ff61d093fca22b45fc88a554187524284a80553f8b56043431e86af241254f6a8a8481240554ee1c783a4aa730434a8d54a3a94632741868d64aa6f1a2c07582e8847740a47f582bb1d61064611d82e8831b06440c6802a86970e6c2cb947f069607b287cc58721f1456670d8e0f04a638325b0c0e51d2645645b080d1195945660679158aa6b4e7c2a849d593a62754015532d8b2e0e8484f88a9265954ce388851c98e331c467082fd05e63272a98d4c905810b661cf87f505b1065e03b8196aa4f549c6b3552f81e642528a9d153001e457aa96c5a9215d54ae113829caa53532415e500f84d2403aa93d4f31b5554962d590b6aa2718bca895347a1720ea27f8d09102451ef63de81b89c5338a47f893471c953f86075811e9c5338a412f826b1fc1548e2be814d03c554861298f689c5338a41298e38aa3f169c3ad87590d521c9aa6fc71102d6537aa8ecbbd0d1e2dcaa8dc6a705d1546635782eaaa2f3d9c76b82d51f0907d68ad81f48acf159c2b5847eaa2b10ec23f55138c621d72a88c0430161543e03780b32a1b0044087550b8862198aa6ec59507424cdc0bc94dca13b0e7484e417f8b5207e40bf81faaa1309a47a9550780f201f4766550580e6091a124c0730491133603984cca13b1a3c3a5909d26bd164e2c99352aa0705b41a854f98b421ca4a7c55018b2e438aa7fc38f06da0ea2435c5ab10d553f607492470d1603ac16d54fb8e521d72a7cc6a30eb953de91281dea9eb1dbc7ce54f38ec636a2a78c18703a553be2d088a682ff05fc8ad54ed81d253ae2d5847303f553a6a5f9456a9cf033c74954e581a2424aa67c6a3299d538e3b490cc8d231a4443d54e1838a07e2a6fd47f29bb42740f6532da8fe4cb40f654db8f860c24a6cc81d0755535e8668daaa9ab1a9407450e1a6be43849fe54b1830e18f23a5c59729610b663a582d8a9a701bc05954d181d6) (ReplayFast.packedGroup 6 0x113c2db41f1874207c2816d0310812100c816543f8eca53ca32cc3790cb14fa61359450a7a700cc9e9537d8262550a9a5c581290548a601e943e820b18249f440c7820a031a355c6ab293d1f9603687e4a08f165c9be4d4b80ce48a2624c16b1891228e1d988a29617411c6a5852f1615411e299852d161d33461cd8cd09dff163c6154ef38b1e4d2c2d94cd9872a0e441c78cd89ddf2bcc2948cba985b30b47778eff05923bca616cc2d208e4032adfc7c303c9278e293852d13c556f65f193b3168d56ee9d98c88a68f4d1c0f255b98b1e16442c68c20ab6f0e4ca37521381e6484aa8dc5a10a2915b62b6951aab6b01fc1fa55b38032003c06f55b1a6fe16d2ad7c591271556b642d85b4821f043cabb8de302323a1aad5c3a10f7d40fe2998d7e87c3117c1f05031a0620ff481f4e4b8b1e42f25e5ce5b179639c2723ce4b1c8a0fec72355a98bae0fd2ad3d0cf06395196a3285b4a6974d2c42c55a585e6328a63bc2fd061231daac7c5b7089e0ebaa90c3950f7d41aeac78aa0a0c7163c2da451d878217b42f1872f0a3929de53b906307fa41aa82dca771cb62f2e1fd8e6494ef100c204905a94772f2c51d830f2a4128ee53b8a3aab4701848d255a1ab422d6c17e8b54ab430c241798b68a75f1f0c42d85b694d329a45494a9fa75e563c54f559f8c160f7aacec7171ac1566e5388a7f05e22a72accc57b0af215dc5d2559786065212a33c58f28cd56560b58d92a9fb169ca7e81f8ab27082410582a2aaff0824abf559194de28949d98a46ab0f034459d54fd8b4e52849c990af2b0e53f2ac7c533144122f6ac688bd05e222eaac6c30905fa255a98fcbd927662cfa309c613263d562e1c983aaaa4328f41818bca98770c2461d5255aa423d5a265d2551441130626584c0ab13169ca50920303f1561e2f785e50e65561641593d4ab07216c3e195819aae32849d98b9caaff082c14e557d8f864ecaabdcf5705763e52abcc61107b10f8630883e08e431c841ad5577822e04546eb54df80ea011c059537f8f9a07b26c9c59126fe07b2595cd93165614845934a3f947e537aa8ed51d1ac135de1fa85e109612f2629785331aed29de1848bc894d329dc1788a68aae7034c0688b5aa033129c8a884630a29294652890189ee70b2c1638f72aa7316442da54df97b22f9c1798a44a0334064a6f9539186140666368c3d060a29d2616c2cb058e4062528cc2d14a1411e16a9046aae32b6c2978c1a947f28fc5e982fd147928fe1788309147d559675a82bb1fdd554e2c883932a552f2e5e58bd9060a2912aa6cd5b0a5a353aaa0cb150a5e356aa9cc2ef05e6294aa95c78903dd54762908d5aa70316441c99380aa3715c423f5503903216da6c9c5290a5e364a528d50314be0c0c5284c2d86120bf41878c2c89eb163427a550d8a523582a81c2f105ee293aa7ec18702fe17b42f18732a9bf0be41778a64a72b03f49ca54dd8036003c0b354d7a97e4eca0b4c5890b4e05a43a290db0d5a1d6a612c395072630929abc0d90cea4d5aa64c4871b11528e1578ab0a48f0c9c97d518f81921182892c399248d313e01a918e9897025c3ed9116832f01bca8680b0804300840cb436786ce312c6218365189d22c61bf8f9c821f3a4c70881131dad0086010801b021d1c0e85b9124855f0444157824b064a528c381858b1a4e22c47aa932f26b21d12458c20f1981042e08582e88717083c62742bd91624cda0f0c1db07160af40f0548986de359a7f8c0d11fe2515a992c0f3264920460a5881098c331841078cbea8fb03ac8af54538b4252229b2d54b2a214cd611b831b2a71491e3e88807248d4bee154877aa48f0c9c1b49502a33f10bc8f2515f8b4255320b2c36906750046008802102c9438611b83a10b2e51f4a6f835aa17f1fbc3bd832f057d207e1b894b526750d3e193838f2aba207c1a750a386ca52aa815c23706f2517a35dc6bb1f013f7635194a09bab008c00e810e86a30da41a84dbb872e4cd26d0c729233d3596025815e9007359c4018d429a8b0e84aa04d21aaa6350a5dbc021002603825d7d09f11524382599c36906712c16180811e9023053c5d74709a172557a2acc371268e4cea173c20904160a7a16bc04301c10abe6608bbf18c60abc3af82d70e12204459987692946359ca5c83ab10362074410909f0f520b9c40192090d5e1c442ac480386ca349a2acc7c328f2515c84f855917ee346468f9491288e34822acc0cf10060c9c1a782271fc20baa173c0cf0f86077c0a2937b0ab252e46848d4117fe052c35790a303da2c14075816b05ce0bac9b2827f039d2cce3af8d67061252e41d5881b103a427c3e194790ede0c6c3818b33176e30946cb9491288e3682599cbb71a892b661c783951a891c26157875f05ae08dc4088d650ed20c6c6dd83090e120de46118dab07264cb497d47098222033c1848e93245e3c2c6938dd502960ebc56c8b330e12206a6ddc31b046e302c8158d6927fa1f54457935f0d160b926b2c2d7055e1d7c11b88112946359c3b78d6506f2308c1c983ab1036207484f87c326f615640f781ed01d605ac175875126d935966b28bf715fa0e4c1d5881b213e4824a3787291a4135960678dd5075e20743e1937b03be15640a58b2f15b2428c075951896c31ca49044709a13e22a49fe935f01d63592157cc63055e)) (q (ReplayFast.packedGroup 6 0xeec7dd83f91f5926ee04d8225077a26ec7c783bb07f23e3253bc5ff2bc526ee1d189bb13df27bc1de8a77179710147d84a77877a0eec7cf49ef87760fe41ff8fa29377178c2ed83bb24f226ec1fc8f7a93770ef47be409b979629dc1258225077627bc72d8293050e0a6c04d89bb209e404482b8ff31cc6397403687d91dea42a48d18e709377026c7338a77044a396c14989ef1796092c8068f012002401436283a313761b3c8fa90029e032f2c806806d0136399c53b89ef04960eec7f790672106398c72e87d91e0242a48d190849fdf3fbc04d500d8136399c1128a771cb60a1c80d8fef87462702738c47320b1026e53b82251cb60a6c14382991796092c812900d00da39c43ec90a9223646e404d833d20964034316806d0bc617b494d87329ce329dc1128e5b05320a4c7f789ef208a092c10b8eb502665522733d6371cb5398e15b94349cbb0adcaf249ef93de397436d8fbc9cbb27bcb188fbc9cb73ef44f7cbcb077627ba72cc46f0ae5395e30e93ca97970ef47d74a77877a3ebc1fb85e30bb619841dd8fbd13df0fec7d049e5856a3b12112c2252c6921ee11a89bb0eca281a11ac76713dd08961dd83bd044a21ec1fb85e30bb6196c11283bd077621ec3728e632c7208d243dca770802102c203905c844b279411286e51cb22f2a112d63907760ef47318225046b0efc1e089fd0a4e14b44fa89eb0b1227042b987650b462832112c3bb13ca1acc1fb85e30bb6005c72d8bcb0db61ba436786611ce6392473a8669046a395c43d82251c5d21ee2fe8041056e4efcb0642358cd20eec72d85fd077a39942ed83b1050a0a4471e8e2f046a0adc43d86789cb30ef41dd8e6707f20ffc72e4bcb877a0eec5e549ef8ec2271a4f2c5db0bc60fdc4f283bb077a416c32d8e7093cb176c2f183f7077a27941fc963a93cb0eec1de83f70bc6176c72c8e5b07fe196c72e49e393c627bc29189e4a4d70ef41e0926aac7358d4b1c83f908020eec1ff8e5d07ee176c2f1848f0cb5399e72c84051ccd58e6247963507760ef41fb85e30bb658e472c963b880a196c7335639ac6a0eec1de83f70bc6176c20584070cb64172b1ac3bd07763e847d783fd1c3156c62398e74a7cb16441cc95b0a36346c47cd53cd8b3615ca7ecc3f70bc6176c1de8fd92c663eea7ecd63507ee0ff41fc96371f8e38942ed85e324f23e2c330865b279a092c14d8293050e1b3c7ea8f9d1eca3ddc7ec85fd27c958de1fb85e30bb658ca9f2c04100da4f94b06563587ee178c2ed83bb1f5a58ce372865aac630fdc2f185db0cb558be10282070ef558b624689ce88930344224562b872a0ea2b14c59d216d589e2dd96258b7a42dab11c4bb0795312e2ff8c4aac4310c495d45df8bae177c344561f86860b24117561d80e647e2921c11301211c5602e8714a3db42a488d9243243944d60308033226939e62fd864a8e2b00cc0d48267012d1a4e05e811323d908d644190a90c4e080c03682c910ce468c11a869304961c548f78e789057017c906882b2bd1586e2cf85c4a05b3dfc70c81171dbd391e8168e46a15b012485655e98bfa57a2b0cd6191e8613bc7dc561989da13ac7a64f1bac323c3c25a8f1aac3312e425b8fa8a69b13749a684dea24304ec89056178bfe5832b0ac645184d584e215860b10c158466318da90c8a35eab07c0410791583615b8261222d506602f82570ff146860e680b4a21f01c4a0c488fa342223c887560b883204dca6f55e9807657a2b04c1ad23c1510619e84e72881581e437911b07d318841f4560580c200c40d78096ac0704dcaf05601839a57f2affc051044157f609b80b6a297096c8a555fb905257e688d83e8a61318bc98455f78db6197aafac87923a9175610186ef069a1754af9c7ed04694ee68ef93b9114d57c602e81a925bd47a68f48096abdf014487e47738ee618faaf6c5f9081247029fdc6c327f51fe635c87f8a55f017c08992ae824f049c8a75207a40e4702af5c5f5114157a622383c6a5bf102496f53cb8bea4f2a20eccc51a0a0bc46b5419b883a141c0e1819aabcf4f5c7e955e58c5a093492090ab2869578e15b9116a25f019412c82c7225d3ab615b8eacabc301cc02382790165577e2de92d2abbb185485253558eca4d52aedc5f907f6459210fc60d051a087aaecca6d14b60c0c54c512f8c4644ba7a9d15904d6097c7a955d7914e575623191508d1f1a3c3df50f58726164485e4e7b887643d210dc03d0c06086a625c2b704c6312a272c071008a1392731ce631cf639baae9d0eb257d57463ed92bea10b11cc84247058b9e1c123cdd241278a1e6c3f44809901246e273dd061080e41d2731ce631cf60ff48334e6387f2100473155cf928625141b28940ab9b01bc058520d805e095c90654b7851a52daa00c0332801572e02f8257012949e62189278a28b18b48a253c3888e00ec9e18856a4f30a6493c55c9867a54122e4c041096a0ccc2e492beab8f189c43354bfa2360fb2692d4bf211931866308d248e131c241d2467d8cd219f2a32c59926892c96a6e936296332c94597852d163144fe2c794648b9344fc2e455c5909616c2ae1c16d0732364a852c5810a764292ae0d13303d9550e18583aaa9e71b243c2885ea93f15ec51b54838a4e16da381c43b0b5605a407494630d0e1a043568702a8a31a143b48744a063) (ReplayFast.packedGroup 6 0xec64e08a0d098227f43b2890b0183270426089fd141a005c27487650b6a2164454846f003e147c2178543085a08d44fa89c1098227f4506876527020e546c9806303ba16bc312876f0e6e005c27483bd07620eec389817509e613c445a8a0320c241dc73792590d1a17e401a80c1102908d600b8938830f13cc7d740c993820e5426089fd0eca009618483aa802f005c2c4954e802f007c3e989250b52007c8578235030e270400b83bb004a42dc2c580e1019221ec3b289ed0bb627842719550819324143a989c1122216d442c885b11521f0c0f284e308864d5200fc01f098212544fe401f924a007c4884029862a563a00fc6b1005216dc00f89c1124225fa014c51f0052005c0af8eb2803f26442bd885b0f864dec4b0857b1322007c42d87c326f6219441286b103ca03244bc893d12424edc1d783151269032606483bf077617b49c884e29323007c466497f8af62396a3a844f2c551ac647286b1029a27aa358c6b1275e42324b1d24d10b524f62c49524846b16a411a492986e20ea211ac235077a0efc07e847e86af163c1ab9352803f007c492c9fd0983589c4f1401f891a24942d684952c5a007c8208555003e412c3b785a30981249624689cf091a127c00f8555208216241df9150924323944e083711345125624a9066922b099c627490b8ede3f1a468c0eb11a124062798f7c91fb0e84a37852927111a3e3b0868e91f7163c9a9468f873e1a3a474cf751fae0b5477448d19ee6545a3d5c7ab0b6117a61d0946e8bb717b42ed42619fc617a41308265049a404a2f4c5e9049e403a462c9eb0a4227d23e9c235002e53f23a9c58f0b1a27da39fc5fd27851ac6472852f13d5110e4d68a0d0e2e27d211ac44313fa123c11a45e9a012094c81344e393c2245406888d088df1d94a904443846a17b436984e30886122c82589d0888711bc11a8fef09c61a2ca9084430f7d176e24589d08aeb4ebc9d544e3846a12562f689c10eca2832237c4850469110e1cf86a712fd08d611a84e30d6211bc2ed84430a3e1a2c4fe897520ce16dc42d87c3077615d439f858b092a3eb472d85e88aeb0efc1dd88fb11d215ec2ba81e48b7f0e4caa1446f846a110c28f868b0ebe1d4c85b85bf13fa162c3e985b710b61f0c474897508de4e649d9946911891f4e4fe85b710b61f0c47489750e7f16dc42d87c308de4ecc4eb830b0fa511be485873f08dd23a647d8961276626d23e9c90120ae24a22edc2350bb647ca237c30b08dd17a647e8963124a24b44e445db8bd2176c2c586888e7f242c33a8900892b005c1df83bb004a118424a80de8d6353ac11a45e387220eaa2bac0c92185138e2c2962888df419ca7985b6846b110c2379625046913061df83bb0782130c26084e2846b27f4237868b0bc612043b785750469178e43d87d30bd2178c23786b108861a2c24889fd091a121c867873e846b21ec82582348e7f21ec7f7851f046a42dc7ec85891fde0eec2db904b11d2216439f8921140e271c4f0893d078a45b47d186c31f4924861de83bf0f7e411c1ca8920846b27244e889b1046a5482496c30b20ad23a64f695ab125913a62c785911279110e2f485e308861ac486789e313fa007c34584e9090227444e4892511fa1d841d0857b0f7d13a62f485e308861ac486789e313fa1a2c7f784e9091a21ec3e9c5e90bc61ac4867868b0fa624f448a89e111a222e62c894871027525442d47d39fde163c3df85b50742216c45c88e9292a24a2274c9e313fa007c4e889c9124a1d84ad54443803e273c2408473115624e435789e313fa3fbc8428991216a0e744f189fd0b2207741de88ab1fde0eec1129083091a3b7476d8dbd03de1f3c3e987a9140627744fa88cd09d22c142218812a16b169c3578991073a278c4fe8591077a0f0428a816b03da427c42c90670b694216357847311563b7c841c225091a264449c80f31199419e4e08767140541761c990b4a0b703ec4554121862a0482801c57b20054166adb90a1276d415e2bd90f4a09f5714aaf504b8776396c7d649058af615dc482504187ee155c00f501b889e0ea2808d57d10b540362d183bd0782062ca1445ed8bda1da41dd848b1f5a396c4e745eda01a24444e0857b0ebe122c4e7801f0a3e169c9b48991072217b449c85910f9a24e41de83bf03de1a8c8bc45eda8c642bc2f6500d8b5a122c4e7801f0aaa155c2d18589216d40162bd9094a00716c442593aa8f9b1f342d84fef8af615e4480451d873a4c920c3c3bd0b4a061c9cf851c8bdb178c2f693930e65138e2c484e29fdb3e7c2798faa9e033e3c70984031f253bd63b782ae9d670eec1e08e718b121372733d0b903c5396e1de8fbb1fb20fec7e84bcb9f863e441998f5c8b5f163c9aa435786ae16ba24dc49b0cb527be74f86c11d39278e2448224937758647a24225803e273a04dd0411fda0aec759401f9382026c4dd83ff044a007c1fb85e30bb60eecb198fa293770eec11283bd1f3d089600f875f01360fe420283bd1fb23ec200fc09b044a0fdc1de801f002e0eec4dd80b3026e27bc4f18e5b17960fe47c783a31ef92f2e7c683a31ef5278e1fb8225003e47e400b92910166026c2f185db077a0eec32f918723de127c270851913c526ee04d8225077a26ec14d8e6707f22f2a733c3bd07763e8c1ff8f9e937726ec72dc09b077a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c4918111003a084410585b9002a02c4a2f892b01d613644fe92a30376062c404835b0bca17bc396820b0b72020c057867f0d5e4334172875f05da0c6c08d89ff0f5225c44de88210b7d24ae108820b09b216e40888015003a02c4a2f89fd254606ec0c5880905d61abc105821106b617942f7872c9013082437e8bcb0222177400a8dd5101226040798923924624bc291852712563a2c49849818bba00544c089870a46149c4c289891d17138424183dc93fb0844105835890133b641998ed28b7308441058359041202bc105821105461364125867f003a0cf48338e8f1d223a546eb8603066600cc10c87d90fc242a43c991b922963a64752910b24063a6c1fb93d489b327f410880af049619fc08885dd041600542f7820900460cf41ad835901be3a3c7488e950e1e12cc26c84d3099e3a2474b8e8b0c0a4a743ec87e1215220c48dc83c91d320fdc90144d98cfe044400a802313fa037c2f785dd067a02bc108820b06b60d643878e951d220824747824b1d3613647448331036623840c585b903b2462c4048e9889b312cc26c91691d2e06ec02086051bae101cac291c090170cc488881b3101527f633f8111002a008c06f8ea292070cc44cf48bd917a0b1c4be48d3802a008c24080e28423044400a8023067a19fc057837901be082c74882091d1e092c2ee8015004e17bc0af8e89007a235c481833704223a8c46988d90e1e05541848e93052e0a5474e8dd70c46017c90e87e70fd643243c995ed21663a5c2678e9a9207082c74882091d1e092c4ca83091d260a5c14a8e9d1bae17ec311805f293508461058e9104123a3c1258211066e052c0a78ea311f2240c1848e93052e0a5474e8dd70c46017c0d8808d243a3a6c3f384cf13fa3a5a46bc95b11ae052c47640af8cfe0444057893f21060d8c80990272082245a841d083127d02be4a880af0cfe0444841c0150046037c83bc20b04123a3c748824f1d2902be33f81110bca17741058209067a419c7478e9112a20c14057825304a23a7493c8dd6a0cf0444830c0150046037a82cced305763b8a7b0d04b1ec20ad47c1504b85760ae47aa504185da0444105831d064a257c1c983a51036427c35382eb01d64ff40f789770b2243343b68968a04f092c08895a6a027044419e9013204e02be1058f6704123d5410591190496005400e82511c2249d48bd80b3015e499c9318f3d1efe0fdc0e38f7d1ef601a42768f0b0c0a228a813c30f12bd404e10582091eae3da41268f788cff2434067897086a30c9c1a8466f8cfe1d6c2b7866e8eaf1c9c3ab500fa7ea07b2806c57f01a24d1a804c39105e2535a7f7c39305fa52749094cd58722416c66a4fe38af243d27ecc16f0a52364a38fc5290b6517c6392871f0be13dce29494709dbb15eca3a4eb38b22484a737c0cf29b60792733c7651251396e1f7951a9b7b11cc0744d459cce58aa356d09f21151aa635686a90be1313e1a994a695c700cc128805f281a4872506c2572345037615c80dc802f030c0258016940f0c24a5a937a9407052c1b894b503bd1c2e385860e93fb00f486490eb2856583a4fbc05b285927d60d188f693db475489d931893d7016c017924293c7166491c49e18b224dfc2d849dd8ece364a4ebc62504aa587a4e8c6072bed273e094914e802f005c8534703802e1c0a0b4c01702d1063600b818c83eb005c0fa417f802e05fa4e4c0172a3d041e00b8106938f005c8ad4101802e0402393c0170e4d183e00b860e9383005c9d449b5802e434a4d8c017274526b600b90da8be3005c2f8402b802e00aa4d1c05d035202424c8c3b52b8d25e6311805f0bf6099c0198979243a264404b836924d24c024c8c5fb235525e631185fb04ce48aa4bac12d29a51c162fb8705243d25860df8507081e13442a9493d80a24b1249cc27525dd24d6145960a924b505c97e44ff838a10849ef91f708aa114427f4921abf21e2a488c4d12205242e039827f23f5241602483da91ef00cc02e809691e704f40dd80452895233630e90ef279523168779110916b209443dc3652ab9210e1b68d44902b01cc14391fa900f18d414395048ff709fc95247d380be50023e8c40b18b11d4e16e93fe8e2704c48d746b1a5f620722f6c2832341176e3108e788b5f1b943314543a97e1f62274c117056e5012271c2952bf913060999510877704541dd44958bae1cb2221c57b2b5e07921e0c37120b10efe253853b09b50ef618a90bc8777099415a87fa87632b8c623837118a5000e8ee800322590326009917c818336443b28d56803f0dbc18183ae802f007c26089fd092a40c426089fd018217b45018495002e24e44e085bf12e9007e00b8939122213044fe801f118a164424a857b019208d60a2938b2119032628f8eb2803f147c26089fd13820f041de80c10b4614540b5908b0fa2201c2898711003e403406484c113fa27041e083bd0182168c28a816b2116427c42c8591092a08962bd85b481932704479884311ed030606080c90a3e0892064c0c9119a13044fe80c1139e2704506876509261dbc82540c99382283426089fd0eca16dc4328825019225d2060c48b018212042608fef13f9030626089fd138228343b2801709d216d442c88a90b5e1c44060926b138213044fe8a0d002e13a43b285b510b222a42d7909f046a422c1d884ef13e9) (ReplayFast.packedGroup 6 0x3e6c7b18f75123a4a2c97f8f4d1c973c7447988709bab06c40d58f1d002e3d326a6cf9b1f123f7c1d18d4c9b8712a473d4da187ba0f7c22a8451189312fc2b94a0d806a481a2a7c57325a616ec2a74a05806a101c98249e3880e4c1a4eac013001e06724ccc13b068a06940be49938c5e183414691fc93070b549579185262525ee9d5884b1ee518f61c98928831b063431e494d8b4625324bbc81b103a427c3e1908b034e078a227c5b7089e550a4b6c27325cd2476034891c92d315bc725495d807e588a4adc2732be1255e02f920c929b062c6d049458b224ca247dc76111f5250e02f8a0c8cdf1da43374941808a443a40ac53b13c50efe2c083be886710cc40a493b85065872498c1bd2bdd24be14c962084370cdc10d434f86ca0d3a48ec25d2879244e1138c489213034c9c248f580724c42478c267262d1d662d185f10eb114f6253853d1cb523be1c9802491db406c2d948eb933e0dc4470401d802a00740138023268e16e42bd89d4893717942ee849f093523469fe82cb26bd231e01c9113222d22ce46895171dca0b2476a4809845212443b746cd80d2468c7eb91951f9516e62bf93468b273ddc7b2824d1f1502ae2f285dd05ce55fc055865a868f26f419fc9ff0ece0aac4fc42cd8726428ca4842ab892208a2115c2ff21324d82114c0cb119107c685d8f748197032c86780cb126207c4115890d137a032c155811103e2231c2bd82cd0886079411487c3103a216c1d585b51d1616345b0892e859b26f4155811103e2231c0679057122d08ae3af90cd12b9032e15581f1019608ac47c90b5140908ae08880cb1baa0aac0f8822b0ece418440489091d0e033c4b6422b81960aac08881f1118e08ac1c882ab019607c408888c704560b34473857b1cde245a166c5911fdd08ae4779057123108a6473893b03ff15ec4ef40cb819623e415581f112121d9c47783910222231c1d58321015e23b4478881d1b863714923904a81970aac08881f1118e082c00a81ff004615ec45580eb0642037c0578f671d2623d406780cb12ae25b4459895f12b60e5c11582290ece42f4692877f21a2163493742ab926227e20f8c9310222005401182cd01be0cfc24285b903e23a4c18d859283e3082408880150046037c2dc8e8f1b7236dc1058e91015e0bb446188eb06120adc15589b3134a23e44e18e9f28ae163c1cd87c1213e203c36690cf068e03ac0f8891e91d723b44b2895f12ee15fca2b87650b1e4e2a461c20b1331164e1048111002a008c06f8e8f1b7202bc2c9837d20ed164e4a288eb127e250c4a095cf0af60e3c19390852acd0cfe08880150046037c10489b7120e266c4b48309019e3a4c747831b041e2532166c111002a008c06f82cd0b260cfa45ec36529090cfe05782cd126212142dc833f1622230c45e898912fa23bc4bd89932b1a0e3c3b294d69187260c4e948bd85e63a4c45e890711f215e44ef86eb28ba244a45ec2f30afe425219fc5b912ae23b44b2895f05fa424ca2b42cd859a12142dc42cd822241840578dd51262082c7488e871b6e36e445e848511860b34079898912fa23bc4ab897b0b22515c745948506825702166c111117a247c48c88e7122e2474a2b8e8b059a521419f87c8a16f15ec9a34e4b8ae211d42894a0592fa247c4dc830121b525763af82af12ba28144dc495d8ece1d844e148f591ea033c4ae4809901224ca4efc3951c95260e4b289b313be23fc4c187650af6425a725c7651c9542d6067895e8b7342d42dc50a7872a0e444c949cba9ca515a498c93121de123c85385c3088217942ee80150912196c1ee890d01a2272c74d8e97080a3a724f3c9a5072e25f24ecc54129e124c62c2859b0b8a440c2a381a1002a120c2ee848907ba43bc088801d126202cc48689d9216e279c06895509263179424785dd0b361614244865b002a120c1ee8111118e00742e291030a820fd449885ef004e151c258820b0ae6119423382eb0641440e24785e50bba122432d8111002a007405891032b2602bc1bf51038412082c0888015003a02c42f285dd0cb624ac4a846cd8d9a1b8c17450ef82220054011848301c1436e75980f3264d434e0e081cd0a2d42de47080ad13951cb63968360a16b033c06889649187260c49380f31185429e24189d8a10b076c40d881d101e1f0c15881e4a10716749b5504b802a008c06f88f5117e539c4ae5041a0964102833c38f07223a2c4c0897aa0833a3c15b8e92a0530ad49404a098eca2822813c2f10749404e9fe953726bd3fde4b482f113113fa62c594509ea71644751c57b28c20ea2745c393071e24724ccc6a505c92606105898091b723fc46d93ab133128163b28a048f0f1e1cab14e478ece27fa463ce47124622ec18588c69c8f23044dc830d12bd0bbe4b882ef131938de12589fd8bca177432e498b9c6e095c7f449879e160adc7834985856e25c24c0c0fb05c5251e7fb9029056a3afa498c20b04120a847148e47128d24ae7a991591ee209447af492386120c544b648d3814e55fa404c8c701e6262a3bdc38f072225ea33fc393072a24ea2dcc8ed01a623fa26cc31507490d6e3bd93f284230bf4384411b8af6266a057c99f0222082433f821109b2046c46980ae82373a3c1998e94815f16e426c86fd042204442ee820b002a007410480b128be27f495181bb0316)) (q (ReplayFast.packedGroup 6 0x3d34a09910e81b7146c71181170062016c04092ab2226013c7b18ea504c60ad405e80db01ee0b1495482851f36428c97c87db2631036e05e80310f421e8c3cc90eb0f1e036c109814b13d5024603d8f8900de3ba478e92cb08463a9401b879b1eea218491f90ed1c463d8c86f80911f8921863cd8f7525963a9405e81150846182c22084571fa603743cb879d11061f84a468fd72612092c13d82171ec51e6e9658ea5017a0454211860b0c5a199c7b1942321da3f4c22082b901ba1e6c3cb824b11064c24a468fd680f701bc78e807b084e3ba4965940b1d4a3e6c01b892f1c46428c430824b051a0a044ea4861a5963a94374860b257a4c248e486351fae3ee47ba825b130501ee0378ee90c163c747e2807b1c46146c024842b053248fc4308fb91fae0ed403386272596510c09b8ea51eea02cc01b80bd040601c47a69619027649c203dcfc500de3c7401881b100f6092c14b828d05023e6c4eacf630662171e7ba8ee900b64b2c75292430f1a1e2c87590a90432085c2e38fd304624f6c474407b9dd2182c37492cb08464c248e48ea51fae3ee420092a680f318d495e406f9e3a2754007806f00f2388c7ba807b1ec6445c007914f221f4b0c7cd49d59e3a27547b192c91eea443c7e2842721da44ec7c4914b05260a447118f9b229f00c485192cb1d4a04648e691751fad452e4ea8f6300aa49f28a0d1a11f3544ee14684850cc5443e4ea8f6322263ee402a910f222f3e24146927ca227015420888a508f6511c96c510f93aa3d8c8878e2325923dd412b8f1d036200c402f84012365443e02a8293085625d24eacf1d13aa3dd48838f89259611b42118ea51f72437c7e280911c460a1c024897481230ad401e8263023206c4030840125ee02440038fdb0f1a3f4c87586db25f204147cd50df856a00f48e28e2304c6046403092ad050a3e6c85193ec93ab436c3338f890256388c128805f007a080430583b50c5a1ba409792cb08463a942398fd7221e444c2008fc528163e6c88b8fd30bfe0aec10b866915c61f64433833d0682446c3768f4d08e2119c1f68da109ce275489d83d92272437a89dc3d50a8e128288bc42308ae4b34043511384a2475a887c1af03623e6ca058fc480f7199c7c4812b1c460944019860b001e01dc03d8f4d1f724c8c7e28427236e46a41ef8f1d1fb612cc0d1910b82764992877d2491f71428e0da81af1f8a46dc78e5099a4523f6a095c06f02560a649314a6783763c723fcc2b71fa5199e5338e230ff23ee43338fab0a363f3c31185fb049a11ac7eb86bd21de57d477446678cce43bc774466780821fe47dc8a671c4601d412682ed041a089c163806521323a9402190a3022210642358fd70c52468c3f387e921d6221c53b94351fa60c3422e86671f9e50dca1c8fc48ccf181c36d86670d11428e0208a671c464264752804300ca1fe47dc824d08d604cc7eb862923461f9c8758a771fa6117407180bb2281426603287f91f72093484c932094cf299c7d580330ff23ee485190baa1a322448204a6780be1fe47dc824d14ce3f3c31190d1234647547eb847d1dd1434601987e7215243ac86892e514ee0fdc881cea5239e3f4a877c7f921b711b47dc50bb88da3ba2851c2c70ff23ee412690a314ee3f4c86d90bb1f9d436e02f824d0c46102492e90a921a142ee3fc94311f71428e02f90998fb242a48d1904094cf1fe47dc846d1dd209349658ea514ce41062358fd694cf18a494b47f9849a01b485d8a672082388c1fe84011f563f149658ea5056a04648ba8fd723461fe43f38fd321d64f849638fdaa083299c1fb90bb0c5a01b412690411f56010430283f91f8a428c8bd8f9b21321f9c875929f14ee4afc7528fd31fb61b6c22e85df0d3142668d192411fae11cc7745041a17648fc220862d00da0934176820d27ae4b2c7e98ea52082085c01c879b0fb23ba485491a318ab11cc7eb4a67a17618b4036824d05da083486d8e23214610c462a8fab27ae4b2c7e98ea52082085c53387d92152468c1188fd706021b3c6524c55a176436c711843121460f8c1268c5521323e6c14d81c1016d436e01990db1d4a04648df50db806642ec12692cb1f5649243c5882913ee4b047748441025142ee7e790bb1f9e18b412682ed041a089c1fb840307f60ffc7118fab1f8a428c86d8049286e4b9403787d91dd242a492050db9f9e0bb410682271d4a42ec1fb840307f60ffc7118fab1f8a428c02184592a9650da868c0330bf61e2c3ec886f012a445c186864aa17717ec1269154a16b475477450a38c5a0934099812d1d4a3ba415a803924821e6caf287e708823eac875923f0c3e3f3a84cd0991e3a4a7494587d90fc23f1488d8831228a512427384b30386154a84cc62d00da23cc3f38837243a51048a24c559f72093484c829b22f63f1428c961918a942667a6824d236104a609480e4a12b141c7e2507784e6388a627c42f084a0b767e2824b07ee3eac20c8fb90c4204dc80d8f750ca23f5c16e8f9b04d23d8c9ae8fd3246a21c443790c92236209c9088f1d12823d3216ec6511fae188483b80451e3a209c414911b2422472c7a68ee905ba313a83bd26d24ea06840e38f4d23c212dc78e5061808e087280dc24b04a63b969398f629cb7396c745c6212bb6471c4378f1d223625049088f4c9cb717e414a828b04fe) (ReplayFast.packedGroup 6 0x3f3c01880031f1209f41f08e2304d63c7418b87b521d6116491493df1fb502060018f89009e3dd413e803107c2388c04090dd1fae01bc7e7826b00b23a948e78fd30cd21ad42fd8f1d0402252473c887121d621a491486ed1fb61854a04408180de3f3c1358f1d0062020403e8fb91e9a100c4fa878d084243ac8d4909887c3012421481cd254901660018f89009e3dd413e80311e3a01647ed91971c460f8431d89f524323d3477495070ea50f860018f8900de3f3c78e83170c221ed202cc0031f12013c7ba827d006201bc7e78f1d24521f643d98059062e0f84711431787ee09f42018fb9244e477c45391d31e99016678e922921d621c403792611f9d013e0378fcf1e3a080c18b8f6304a6186c02c8e230bb6013c75284ff1fb648a43ec87e10f264864774924921b513fe2ed804f1d4a080c18b8f6300de3f3c129861b00b2388c0188f1d0c7627d427f8f4c8c771e34308d0eb0c21176e10183171ec601bc7e782530c36016471180310bb63f6c30a84cf08420f7a2edc05f00de3f3c1298f1d006248a43ec84210bb643ba02ccf1d007a00c40018f89009210a48cb8295246607348c680b50e2625247ed8ee91e9a01647529229017a448230dc3171ec600c40018f890a06388c14a83e08a070fdc0378fcf04a6089c02f84031f72176c027846b1d4a18443ec90a90a0608c2308c0311e3a48a410b8fdb27c23f4a2edc03100063e24a138fd30bb60aec752886308b204d42eb92eb2a96114c26492d307e9176e0378fcf04a63c7401e82270c3e1f64854823108d6140e23688e887c30fdcb00431780063e2402ac0550c324b6a018c0031f1201bc7e78f1d1f8a0c5c711840b00623ee41f08f9b098a140c7b18055282a24e47ed8f750bee097c905450380de3f3c0018f8900623ee41f08f9b098a3f1418b8e2308163c742fd826b0a06482c7ba450380de3f3c18b8e2304d6000c7c480311f720f847cd8f1d1f8a06c4205922704fa07442068ade898b188c30e8f751fae020422fc27d21b90f860188fb900de3f3c7e283171c46102c0018f891e3a09cc1f08f6312f243cc4058f750c3a0cf47eb82df21950f860378fcf1f8a0c5c711827300623ee420580031f123c7449c8f750c4642cc3c988770a0650947e940319e3a3f1418b8e2300de3f3c205806100623e6c13983bba2925812018c06f1f9e3c747e283171c4606c401880031f120eec7b18055282a3f6c2fb88a104be08747ba43bb83624fa218bcfc5062e3d8c22f8fb900de3f3c31083bb0bf6000c7c48f1d07c213147cd85db107621dc32682531eea19447eb92352bcd176e0378fcf0c4201249088f4d084a4a42262c26921e50f86125829507c1117e7e283171ec63c740378fcf00063e2402483bb082601d409b846b01663f5c12582950c3a0f868798f9a877701240018f8900de3f3c78e83f707fe3ee403a93d7026e11ac7e980b31fae092c14a8f9b119a444218bcfc500063e240378fcf062e0ffc1dd43179f8a000c7c48317077724d47dc431780de3f3c310861900063e2414594931d4a012478e8425026e25d4af080b31dd23dd403882031a963d32153c0b91f350916125826f2281084e8a38f748007000c06ed1631ec501ee26792d88007000c774806f1f9e3c7401e807b04263f4c06e887121d64b94752804f08be273a06ece231f9e09942368fb901ba1af462a42139c463f3c132803d0d8629dc875887121b6037620185da80f73f3c132807b21d621c49eb8fd30d86037418b8fb881bb3f4c7e7847d042501ee13292e514ee3a947e9845f2311000e03d8003084a388a001c07b07ee000c7b186671eea01bc7e782651e3a00f402d811713ee4c3c122878d0f263a947e990eb10ee0f849148fdb0e163f5c30e86bd1cf101ee0018f630cce3dd40378fcf04ca3c7401e807b058a0b2c7eb80dd1fa61b0c53b90eb10e20a9c711811704890a9e78e803d00de3f3c89b84cd1f360cf418b8fb929de0a9c2628f4d1fb6069498d43178bf6188432442a79f3601bc7e78f1d25ba202c7e2424580de3f3c0018f6304ca3c7401e8a770fc21e4c36186671eea27dc9e392e108163d347dc92dd1f8903760018f630cce3dd40378fcf1e3a00f403d82cb1fae18ec16282650bf60bb430891cf1d4a045405e92e5056a231c3f084410f260f740078049048a436471182a7278e0d4c7a6407b80f6388c02d811701ba3f4c8e78ea507764c3c35e8403048f3f5c110c46b1f71037613286c314ee0adc18b407b84ca012406e8ea5239e01ec7e98fb914ee43ac438846b0427395c7eb40dd84ca17ec08a80bd07760ad446386c30882469c7e9407b8c4209942fd91cf1fa61b0c9da8a7680073c7430c8003006e00c47528e23084a218a001c61900aa000c711807b012309e4110407b8006388c30c806f1f9e3dd48ea87e70f3210949eb90ed10c63f4c2208ea5022a02f406e40038c3201540378fcf1e3a045c138807b035e068c0d88f9b1e9a3f140018f7523aa1fac3c995cb07ee100c6d084691f71000e1a98277218e01f412182471f720b1430d8403000501ee03d809101b710347dc409180f60fdc13893190f16446c02d921680f709c44f68f75022e4b64876807b1f72455c22b8fd280f7511c453406f9e3a01bc774807b1f1202447dc851b1c4600c406d8f750cce3d8c02a911300fe))) (q (q (ReplayFast.packedGroup 6 0x6d400084590f26494c43b921f1fb501de13b95fe80b3000c029805904e609ac7cd821d1ec501660278fb9006201dc7eb845f1f3601642108fc480ef013c7dc8621041600c41fb800300a601bc7e280591f3609f410e8f6300ee3a9403d8f4d0356484489588f680f7082c0018053027a435c1a98243058a04043498ee880ef01bc7e2803107ee000c22c92531fb618fc9f4886f1baa446c8e58ee880df10840184059800606d49f48f630c3209d4a49941f1d4a3f4c01795ea809f10340184039802e3a92018c00300a648ec7ed85f70062013c01c8e2322c63d8c01992bf21d621c402c93511fa6395c7eb806f22ca0882037c403044101668b18f63009e000c91d8fdb006200e47118033257e43ac43887df112e0ccc25984d10e0a102c7e2403980b2000c02980391ec61864048403980de3f1402c804f0062000c91d8fdb0bee01dc26b803921d621c431f95d71f7100e6001923b1fb60ccc95f821500723a949be91cf0ff23e2203bc00324763f6c027833300b200c42fb805326a23f4c03b8217042a3a9415b937d1f1101de001805326a23f4c0378fc524763f6c01890eb10e218fc72b824680df0164001923b1fb6013c01885f700a61344485877725b24d447c484411ec63f4c36182b7066608543ee90eb10fe21c433d85cd0c910166001923b1fb6013c2fb8f7500b2134496c8f6300de24744bc8f4d1c4606ec03d406f8006016426892d91ec63dd4027803124763f6c0378e23080600cc7dc92bf12c21f647a690a923b101be7ba800300b2134402781c900f63d348ec87e721d6000c02c84d125b23d8c02993511fa61ddc018821708b23a9202ccf75000648ec7ed804f0062014c7e2805908160ffc7118fb900ea4f5c2358fd31fae395c35a887110de21cc87590a90ffa47647a684e5037602c4260806f025a3a947c48ee905724ef202cc04f0c86000c91d8f750c463f6c01885f700a6487c48e8c5910e221bc7a690eb215204f402c8e2300e206ec3f280b100f63ee426b84c700de3e248ea84771dd101be14581311ec63a9401c92be80b30d8c62c808322c60a8a027c031000648ec7ed85f71f3601647b1820925b2013c25984d105120a3c13b8fc51f12388c7ba840b00be4c04448886f10ea21dc7eb90a910a21e4c8ea89571dd23a9423e80171baa586429b40599f3600c4001923b1fb617dc029805900de01dc7ba827d05063e247118033026a13443bb935108823f4c53b86c3056e1f74875887f10e219ec2e6864a826b01641418e23006609f47c4806f00063f1409a8f4d00ba06ac9878c4b220504d61058053027a435c0de807d06a6067401585a500f6020621f916080f7014c87e40779f3601bc02c8031000648ec7ed85f71ba2374c31186671f120a54711803300be01dc7e29301046621c4437887721d642a43c9861f043208c404b832f072e0aa40d5925a80ef01643338f89052a388c02f862300de00c40018053039613443bb93511fa6244422c845108aa04fc09e8ea50a9e3d3410b80071f7247b43ec406f80b2000c0378f750cce3e2414a8e230816100c7e28fb9039613444888777027e114422a854e80df000c141807b1c45016600180591c4601bc7ba807700f7102c2018fc51f721344a7788a709f619ac3bb407780623162037c0591c4600cc018800324763f6c2fb805f00de06840e58fc508164644980406f80b2388c018806f0fa23f12037c06f00b2388c001805309a21ddc1ef85d700ee100c7dc92d707e901de001805309a24d447e9877700b2388c02f862300622b7c488845908a2115409f8ea50a9e085c7dc87d923da04f47a6406f80b2388c0188003003601bc7dc807f1e9a01ec20581ab15bd01be00d8031000648ec7ed85f708062b7c0378ee900ee3d340d5807b92223f12037c6671f12000c4368fd70dae01bc52a81131d4a119422c92eb0942166c8b0406f822204d489a8ea505764f6c7e94059800624ec0e38f750cce57f47c440318006092c0188f9b009e3d8c13582531c4624ec7ba404f8c3257fa001c06f1f9e013c7cd80030063092c13982691c463d8c024927a800701647dc831701023d3403d804f1f36000c7c4806f1f9e3c740188fdb12da22247118f75009204dca2a4031862e01647dc804f1f3600c40378fcf1e3a465c2678e2325b2100cb02940f1ec50c5e02c8fb9009e3e6c018806f1f9e3c741fb84291c4609cc03083ba8103020403dc03100de3f3c2fd85f71ec601ec7ed4081809e3e6c0378fcf1e3a01647dc803100063e244b68e230092020202cc031081e01647b192d921da12fc2348e7a80b300c4207804f1f36000c7c4806f1f9e3c7401e826900b2388c02491971fb602047a68889034a3dd498d864104fe5722040c1372545016602c804f1f3601bc7e780811eea140c4bc4081809e3e6c78e81af00de3f3c88887e10f261f643d982690062103c0018f8925ba53bc4538f4d09ce13ec02e813b278e05f4088833d08c6577c8ef90cb0cd643a202cc04f1f3600c40018f8900de3f3c78e86210c4618747dc8f751fae103c49c92dd114e194416f8f631e9a139c71190cb222201740d1813b067a50ba027c0031f1201bc7e7804f00ab18842628fb8809f000c7c4804f00aa3d8a027c031009e3dd40018f8904fa0f84711806f1f9e09ac02c8ea5062e1084040431780de) (ReplayFast.packedGroup 6 0x3ba40898ea4809f00e40188e2300023eac0038f1d007e18d402c91070dd23ba402d80670f1a4324875804f1f3601ec9818f6280f7099c94e40678dd24ae40494059807200c471180011f56001c78e803f1f120164774805b00ce20cc3ca93190126098c1fe84071ec63ee4a018fc480cf3e2402c80390062388c0038f1d0c6a00047d5807b1fa6274403383f7085a3e6c0ec88f104da28447b19421027101ee0188e2300b23ba402d8039000e3c7431a80011f5617f497e8fc5085a461c7ed895d25ee111c03d4059807200c471180011f56001c78e803f05c211b47eb8fb907fa0184049878d219218047ed80591fa6312c39f807b9ec601de752804d2589016630493ee807300c471180071e3a06bc0d18f9b010a3d32018c0071e3a18d49478f6300623a9401c8ee9086227447e9892f1f120aec0008fab088e00fc9e2879d0fc2461c10d8fda807300c475280011f564a3c7b186050c6a001c78e910705c23e247eb843113a23f4c2238857110220c48c3895d1fb500c60398431280d001e018863500023eac03d8e23006a001c1fb842d082e3f147dc961900c202147cd893d00b206d47b189e3012e3f6c3c6860921d601e432e400780f6388c01884e70c6a00047d588a71f720ff40038fc5230e3f6c01c8f4d00ee24f47b1407780023eac01a80771f364ac403790c500f101de38a82672ba100e603d8e2300023eac01884e7114e3ee41fe80851f36016462c400780f6388c0008fab0062139c4538fb907fa18d44e88fd30416586404294c51f3624f403b8059036a3d8c7748007007101ee01884e7086610c49008fc509ca5862018c03125e63d8c03d8e23086224ea03dc0011f5602147a6806f105e20cc428878100f24ac40828fc51fb6101c0d584b50a6d01e60008fab0dd21b6c7c48fd304c6398a037c0011f561814033804f1fa61acc36786e91fae3e243348263056e4efc731404f80023eac958804e80cf00047d586db279e013e0828fc5237a3f6a018c0671dd2013c0188e231f3618d44e88fd300ee4aa47dc806f04ce09b47b194111f1101be03792bb1f1101de31a8f9b00023eac02c80771f7211ac49e8fd71ec601e42038fc523024ee203cc9d11fa6016c0008fab00f213a47c4407993a23f4c3748c570d6e48c47ef40778c6a27447e980011f5600d41fe806f1f120b7c37494111fae197c7b191cb0c1220dcae98fda80df00047d583fd006a27dc3c6878b21d6446c73191cb1ec64c2c7eb4067809e00c47118f9b0c6a00047d5910705c224f47c48fd700b23d8c23689d11f723f4c1fe80610c4e398c88e83ea809f013c20b8fb880b3099c7b1805124f9013e0188e2300c20fdc7cd80011f5610b47e283e7106e20f48648795237a4f4c7ed92ed1ec500c61058073008a4eec162803109ca04f44a083f7083e00ac08880f91f7202ec774806710720f9a018c63506ba5412000c0011c4600c47e7804f238a3dd2027c00300623f3c8db8fc50002388c215804f1f72089c036862d00b213947a6961900de3e24095961311d257f40e383ed1f3620f41a095f280df013c00180311f9e46dc7e280011c4610ac02c84e52c3214647a686671ec64bcc7cd8255122501660188fcf0002388c14c82931f12199c7b140318002388c2128030809f0004711851b082600c47e7400181ba000c0008fcf236e3f14305805300b2013c7dc841107be135c26380771e9a06ac23b806e80ef18cca2395b480df000c02980011f9e013c7dc92ab1eea199c7c48251082248ec7ed863300664af42e3829706663e6a027c0011f9e013c125826304a23e2403c8f74809f000c0008fcf236e3f14200806107c600cc0278f4d2c3206ac8f4404f80de3dd400180011f9e46dc7e280851f36013c7ed8423247501be00180011f9e46dc7e2840100b200cc3058053264618b47a692cb08464f642288ea507be3f4c8b085ff042e0aec00387d915c644d40d090a9067a044408993131dd20b140f9802080b3000c0008fcf0c16014c21183dc809f180c01993d30666099c97a4001800600c41fb80591eea013c7dc862100de494c7ed84211f8a00047b1826b27d218fc0da81ab10de3e6c7a6911b00fa0d4c89e90f68003000c037803108423f1402c8f75009e3ee431083f70c32000403b92e300fa3e6c25996091e9901be01883f70006108422c84571f8a3a947e9806f1ec609ac00381a1035601ec7a6406f806210841e783cd00b23dd4041800300a6000403b801b00fa075c0b0405980620fdc001862304be0164037878d0f1643ac88d8091079a1084206845908ae3f147dc8ea51fa6484410b8f4d12623d8a048c06f0f2621dc12f803107ee000c9298fdb0bee4c02037c05f04be00c41fb800300de3d8c0198097034210842068fc51f7206ac7a6807b24a61dcc7ed407b80a60f3487e406f80b200c41fb80030c3257fc1448f8912ae3a9422c820900060164a458fd30bea00c41fb86192bfe0a247c486c3225e3ba400b8f4d27f621bc88d862325c613447e2921101b5016601883f71f3625e406e402f9e9a005c774400180b23e24138804f1f721884105803107ee000c30c80771f360004752802f023244b2000cfb90c4200c41fb80011e9a01bc7e284592c1212cc971400184e2000c02980171dd2045c0008fc509a206fc87e40019f72188401883f70006)) (q (ReplayFast.packedGroup 6 0x47d585f9005e3d8c9ae8f8900723ee49ee8c54807300bc7b180311fa64d747c4805100723ba2028c0011f56001c7e785f900ca434201cc075005e3d8c0188fd326ba3e2402380071f9e188c0008fab0bf211f47eb8891241e0b24034887110de3d3486490a9045e0cf40cd8fc5025a4a1c53380b0806300bc7b180470412001c7e7862300023eac2fc80310c9621c443790c9215257a475280391f725134145828f1f123e6c8ea91d91dd23d34092801725463c744138fc4807300047d580071f9e188c2fc9283006300bc7b18047000e3f3c0008fab0d863e241458935026e3ee40598031219257a4ad98ea4806301b441b9216805f00bc7dc80071f9e094c018886f2152089c235846d1dd2019402c4031800e3f3c00092451f5500be0008fab000e3f3c129802f107621dcaed402f800e3f3c0369216800f00bc7118007251e3d8a003c02f1c46001c7ba8667125e3e22017c0071eea00047d5802f1f3600c41fe84071f723f14a058f890cce3d8c306841a806300bc7cd80071eea00047d580310072014478e80671ec61834148806f04ae1b447c4406f805e3e6c0008fab000e3dd401880511e3a019c7b182910072017c49285fd00dd019e02f860504a22492028c039006200bc7cd80071eea4bcc7b186671f120a5c033805100df1b2c7e94067852e1824368405184a200047d5805f1fb612d4502927f034206ac15d8f4d1d4a04f46b24039806200bc7cd80071eea017c0008fab00723f4c2fe806f1f12014403392f30bba18247b18fdb04a212d48de8a0524fe20a40d582bb21523d34752801700b101be018802f1f36001c7ba805f00023eac12b8667124a3d8c9798f1c80cf3f5c01c8fd30cd200047d585fd000e3dd43148031005e3e6c02f803504060ecc6e88dd300a24bcc7b1825100ce3f6c25a91bd140a49fc4148833035642a4433878104624874378821905a64bec402835080cf001c7ba802f1f3601449798f6304a20a5c01c8fd300023eac2fe805f00ce1784374865c80cf0a5c38784b3141a06841c14051800e3dd401880011f5600e47e985fd1e3a4bf4414911b00be24941288f63296e3a9401a81b110661e54049811300ee3ba201cc0071eea00e4128825700a23d8a01ccfd7006200bc7cd80071eea017c01c8f6325e63c7490a878b2152250c028c21f1f1100e60038f751fae00bc7cd86671f120a5c36e92b31d4a4ad4774812f064900c60178f9b000e3dd47e280311ec6199ca058f88806300c47a6802f1f363f140038f7500be00047d5803525e60a4478e81a300a23e2412b80970f1a1e2c86490a90c02250c7ed8fd7252a1b2c752882b1fa500c60178f9b1f8a001c7ba803100723d8c306829100a23e244a18fd70d9e448a028c02f28163e6a01cc0071eea46047dc802f1f36071433382511f1246e414b833d070100c67e291811f72001c8938f74805f001c7ba805f00023eac01a825b005e00c43f5879310764f5404b8fc503523d348c0806e805f00bc7b180011f5600d40038f7507ee0ff42038fb91f8a18cc8c0846d28223d347c494131dd100c60188fb9000e3dd412d805f007211ac02c4039a1b600c60178f630412001c7ba825b00be00047d5803510a64c4c8dc8f4d058a0cf401c883d0f2a4f540188097012a3f1478e81a10222014409e8067138e0082033c02f1ec6001c7ba825b00be3ba402c8117085a264c7c44039800e084a017c0071eea096c02f80011f5600d4302802f00721e343c590c921d6446ca1a8219257e0ca4033807788da01be8a38fb880cf3f6c30480011f564b042209449223642a40038f750c0a080c1d98dd11ba63ba402c93791fa60acc339846b1f7218b4989914510ce0b4425288170de501667ba8fd711d24ada01cc0071eea017c0008fab005e245478e825b006a4f5438a8fc51e9a46047dc80071eea199c7c486e9085a4a1495f8fdb0d32134c9cd402f800e3dd43338f8904b6017c0008fab006a0fdc1fe84071f723f14319918108da1ba47a6869906823f6c95f87d9215208b423588e8800f00047d58635000e092c143827b05020a147118f631f123e6c01a802f07ee0ff42038fb91f8a46042368f4d1dd206a498c878d21d64afc03c86991fb500be01c8f1d00023eac003827b1ec618141438e23050a3e6c1408f890496082c02c8fb900c223d4752802f0f1a43ac033402f80023eac01a89f70e2a00ba033c0011f56001c13d8f630c0a0a047c482871c4601647dc806111ea3a9401a82851f36092cb0b8fd308ba47ac0948fd725d23ba202cc0011f56001c1438e23006a0a147cd82811f1209ec7b1824b00b21e3486490eb2582585c95f84411fa63f6c39d91eb1fbe3f5c35f841700f2353202cc0011f56001c1438e23006a0a047c4824b009f27dc85d403980023eac00382871c4600d41428f9b05023e2413d8f63049606bc03d87e10f264c6477490db00630ff4b02400780023eac0038f1d0062388c02c8f63009e3e2488386e91dd2016c01c8f9b2572245201cc04f1f121ba402c8f63007200c471180071e3a0214037940b020a3d344178fc51fb604ec3d8944e809f01647b1804f007200c471180011f56001c78e803f022e098c774846d1f720ff40308c4b122a4a247e98f9b1fb61b6c0824059809e00c471180591f12046403b4059809e00c47119107296e) (q (ReplayFast.packedGroup 6 0x1c7e780011f5600ac2048e2307f63ee40178f63126a3e2423584051f8a00e42838f4d0d9a3dd413c92728073001c7e780011f5600ac1fd8fb907ee229c7ba846d216900be01c8f9b00560fdc0008fab000e3f3c1fd8fb900a210147e284091c460ecc10080410076070c0e48f4d1e3a04ec88887d921524a647ba88a7006211b42318f891dd24b4c01780631d4a1dc4021813308b602ec070403b80723e6c01583f700023eac0038fcf07f63ee402884091c4601d42028fc509823a940178f89006204dc7ba91e501623c7400991110fb242a494c8f4d0a0e11b40cc402f800e3f3c0008fab00560fec7dc846b1fae17e435e802e8073001c7e780011f5600ac2048e2307f63ee42358fd700ea10147e283f70bf2073427184c11f123a9435e93311ec600be94f82b50fba1ff49de90ba805700e4711802f00023eac0038fcf0bf200ac3c58793223621dc1f4805c805700e4711802f0056001c7e780011f5600ec20a846d07de0fc47e28ee900b6466c96f8f1d034206ac8c98f4c807700047d580391c4600bc00380791f9d00e6017802b000e3f3c0008fab00723e2401d8f750cce3d8c21784191f8a3ee4026863f25fe0a9c7ed404d805610647dc803b24963dd201dc02b000e3f3c01d8621009900ee01c8f89005e00ac0008fab000e3f3c01d804f0d861b1c7e98fdf085e3f14447873b1fb5013e01d802f00023eac0038fcf0bf2192c0008fab000e3f3c2fc887121920f24259886f223600ac21784191f8a3ee494392111e3a3d340dd88f3027a439c7b1403b805e00ac0038fcf00023eac01d80411d4a3d8c13c842f083204cc7e28e8b1f7100e6017802b000e3f3c0008fab085e04dc20c8fc51cb63ee2017c02f1fa6013c01c8e22809f092c0038fcf04d64d647b140398056001c7e78001009e3d8c13280391f11013e0178fd30496184a017c24b000e3f3c0008fab005e3e2412c82651eea3d8c8b78ea5105a1cfc77482e11fad013620c8fb8805f00ac00080071f9e00bc7ba825f009900be0158001000e3f3c0178f6304d601367118039885e0b72017c02b0072092c0008fab000e3f3c2fc802f21ba3f5c30e86b5009900e60038fcf1f36313c83b402f800e3f3c00780731c4609cca478f9a805700047d580071f9e17e40158e230072092c138827304be09ac7c48f9b1eea3d8c01793591fa6013c026c64710e24324af48ea5009a0872027c24b000e3f3c1388f8904be3dd41358f6326b23f4c36086b51fbe3f5c16f831e807301bc0038fcf0056388c43790a900f63ee403b80551fa6013c7c4803908da01f42358fd700b21ad413e8c5680fb00ac711807b1f72013c7c48077007211b443790a90dae016413e8c58809f21dc3c9807b1f7200040278faa80ab01f475280011f5600ac711803510ee1e4c03d8fb9283a015203ec02b1c4621dc3c9807b1f72486485d407b80023eac0158e23000e568c7e74079ab463ee203bcf9b00023eac0158e23000e3f3c037886f10ee581c8548fb90f26256c7a6846b08da3ba402d92df00b206d484a88a680df00047d580071f9e17e48b2805d8c9a01447dc404f8056388c01a804e80ab11b47c489f71dd101460038fcf0c3a410201cc05f00ba3dd49138f4c805f001c02a8fce805700ac01c8c58805700e40038fcf00563ee4310802f1eea00047d5827905063d8c7cd80512bb643cc72540519e9a01ac0038fcf000246947d54039800e3f3c12580391ec609941348f891f360144b008fc480a300bc7ba80071f9e00e47b182691f3624ec78e82651f1219447eb802b1f7218840008fab104e20a488d921123963d3477481c10fc500e6125802b005e3dd403980071f9e000402396031f1209bc1228f9b1f8a02e4948893b2c32138478d85191ae500ae0178f7500e6001c7e780391f1200ac028806784ca09140238f6280a3019c772802b005e3dd4039806723f63c7401c8f8900a23a9402185ed18823e6a033c0391f1200bc7ba82791ec6014475282831f3600ac03980071f9e00047d5846b02663f5c8f2920f118a3c72028c00700a23f3a015c0391f1200bc7ba80071f9e019c13c8f6300563a94028d28d208100ae7e280011f56019c125802f1eea09e47b182831f364a2c78e80391f121904a7788a700e600ac0dd84c0805700047d58fc504f23d8c1418f9b262a3f6c125928b1e3a010402884e700e6082c7a693830a2e06b425784ad0056030c037887110ea4324875944b10a24b04b0b80a70a7211047e985ad0c1e26c48af406f800e3f3c0008fab241e193c7eb86c30c1e3f4a033c0391f123f14028802f1eea229c27394ef00e6082c0008fab000e3f3c2fc91df25520cf405a80b30316558407f8f4d0a2e3ba403184af114600ac78e92f1018d01460038fcf00023eac0218045008e3a9478e8f63096e40a201cc02f1eea229c273864129de01cc10580011f56001c7e785f904fe4df426a91df25523ba419e80c700623f1401c8f1d104e20cc3c08051008e3d8c8888f9b246e3d3403188a280a301cc10587fb0056062c0a14039808a1394015813f0a2d00c613f92a9058a190426a8ee9114e242c2838f1d1e9a04ec03193b926fa3a9405e80011f5600ec1d99061235e3d8c08882010ef100be0038fcf203600bc7b180311fa64d747c480391f7201448988ee880a300c47e980071f9e) (ReplayFast.packedGroup 6 0x8c4aaf89e88463243c0da857b0ba60ecc00580050772172c0ac8701097904b62a4812c845f06d42c7820b121e15ec1dc83b7274e56b2105c9bf036a082c3af8765299e282a116c58900a21d12114c4a728a507ce0bc8595201d02be34e866e81230f4c1ea80af03e60244a9e94a082630e4409841fd8b4a019c0fe422387e6546a110c8e30a5e27a210fc8190425087681883aa843751a4465421587720edc0ee859124b1084e3b385b6830b0ee41da8184841726fc3b38a0083e707cc73d420987720edc4768387071249620fac78310ba16da0f9c4ab00ed07c68e88076837f1d941d441b5826627ea0d7c3a9137d06a63b590cc833b03749ef8744833703cc582418d915611f4ac440318b3200c20c2c1792922088c27b417f89de51fa099c1330906276a09bc747067a04da0b4c731000105861ed83d9001e56a20a1c3d92af218543a24133921e04cc24888ca827f0c2c40f413d862a53a209cc13313b504de3988717000104d62b4951a82670ecc1db94570afe1122098c2fd29d104b605481d48257022c1b981b882530e5439b82a906b504968b883b08237427c45488d082170bfc3b39056820f204c06541059f1a3e4c1fd8f8e820304041b4836d1a25040657f8365162903e6316892111ed039e36d866481bf161406e87450c2a1cd498640dd88ae55e206dc2fd2179032e2bc9062818f0b1c032822c81870cdc3838218802b00543ac40b9802a063200bc015002d02d600a8756815f005435440ab802a17c204ac0150e05024e00a8168812300540fa407d802a05fa03dc015139101e600a810680ef00544e34073802a1c9a033c0151381017600a89b480b300544d84051802a26b201dc0692375005601d80150496014437289fc8077016400a803b041608241a3859280b326f402c80cb119200ec00a824b041225c44cf830306de083c7f58383002a092c01d85e50bba082c10480a90cc2446202cc0cb119217942ee80150412082c01d80591c52092c24e866080b3032c02e849f00b200541058067049a098c7214067802a082c104898a80bb005446083031175016601d801500ba230c1774051802a0824105803b2231013e25c8027807a442a011c7db245100762618552802b24344de8051003a0aac011804f00b2082401d8f55002a009c0af89031e150166027803b1f160054013820902be3c2c46b87411ec24d1c033811a809f23ac00a802702be25c4039803b04120ea4a40881d0f860164027899b133a15ec3428f6103c9013e4b880730076082403382b51ec23c1c342804e80cf0ea440e87c3268e077c2bd814b11b9013e0a588de80470aac027801d002a009c0af8023133e052c4704023807608247858f0700463a2415a897080470824783803b1e16005401180e70d0a261478b401d92a20074114803b04160824053849b054100764de801d00a2254401d806711a608a2033c90d00ce0d8c4cf832713f215ec01d8209019623244b88077067e0174461898d05e23d546e29085074901de7a989172902121c493406786f226a200ec051003a26f49c9804f121a27e44ff89f10af61634a3483bd119100760288951137a24342f285ef00ee019c397800100ba25c403c81db0076082c1048091003a01ec7aa8dc51ece3e0c1d582b31036207440787c3069207942bd89a680f701e4048807d00f5024601d82090dbe3d8203dc03b002a0824011807b1d1d01f603c803b002a008c15a82b7003a3a7c03dc0df11a626041b190b71fed007601d86850db200741b182e680f300ec00a820900463e2c7b28971056a0adc7538fd50d0a039a03bc5e50bde16ac9c990af0e663f72028c9510076014403b8079071e0e5483389af209622fc461892280f301dc4d2839900f2247a03bc77b13cd014601d80af00ee0144460807b118625f41ce9469123d01ee01d80af118223e44af8015004e0824055837911b226540af814b068e261c78f87411e2d014601d80af00ee0054013839300f6245c4738051116e230c055893306f20c2c46a815f177a246a03dc391131a01e682d822880ef00ec03b83950cfe429c4c088ce80ef00ec46089c307420e7c48f898112f901ce185897080df3f9c037901d04a239f2037c26b04a638fa033c5e5041617bc9c981850e59013e02789bc80bb01744de403b8452124c01d405d941227e202ac36f2b2d00ee1a3803a809f391c4fc404d81b24dbc9d9403b80de00ec02682091eca015411482ed0bd6177400a802328d21a240738fd51d4e017415d831912ca019c248804e807700ec037c487045100ee114806f00761dac02682ed28d2013c03389271366415c47f40678af2019c02890f5122e535c47340679372019c47c403b81fe00ea037c04d1011019e4af935712f901764a7894b0cea24fa02ac229026e013402a405991b6274a02ac20b041238dc495405187220e4c48c404f8bd617942ee85ef136e25ac4e989892012241a026c493045100ee1059518807305aca994031894e14ec28b402f8472042a015c7370e721c72003c063017a1de2000c0011f56001c7e7802b07ee0fec20484051f72388c7e2802f00723e24018893503e100e601780071f9e00047d5802b0812388c1fd8fb900ea10147e283f700cd00be0038fcf00023eac01584091c460fec7dc846b1fae01442fc802f1ec624d47c486bd10f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eea1a0d59906b60d044ef897f05fa2daa1c3cd2d070e36721e9c60d0cb50f3e2bd857917590f36ab98d5686531da419443bb9556557c51b43518b5a0d421dcc37f02023e721c3d55f178d0d06acc834106b6163c2da885b0f86277c17e8ce928ae2dda1a0c52d06820e1a1dbc3d108690ed62c4843d087e014402e84de8767511c2504389945a557c5404387aa9a14b44ef8d9c8703012402981d086b735446768d7102622e8a1a8c55706a10d4e1bf810129e90d460b18350820b3c04024810486a32a7c789834ba86628c450e814b15050d266c98393068f0e7453a432f8b2254aa194d0fb065e040619481011a650d0617e8cf6867f0c5417e8d0486530404194432fa1f622c2194cb0706e2342a18fccd706da2be218bca212b86292a177c39510b22194aa28825037d0b9e2b4929285c3129ca8d42df955614bc51042dd872a399a169c395073e3342168c2b316120d9458042c18b5a1282159c36d06e23432155cb390a5e3672136c5791b21099659c89291a59096e2bc8d5684ab0dc429788ec848f16443c48eb2848b091c2478244849b0dc40a594f6848b09142418246848b368c6c28aaf048e35841268245072a1d8c09e8bb8848b09b43af876b177604f48678244849b368c6c28bb919fa4d5c65d4247848e367a11ac2350fd5091e1328485155e0994126824701ca35843b2875f055609548668d87177632f4a2b83090f8e3a4c24587a90636096c09142ab84ca09346b087651622369a136d0cd1b4d093613284851ac20aac557824d072a2194412826d07550aae1328aaf055603941238ea685571da46d342a78fde0e44154956f25f509ce1398d5f0ec2358a150c7671b450a3e8668cde84df1edc00642659b3e35845578265051e368c3b3826e851f2abc13288ab01d632ec8028bb884f715e40698675051e521c2af844d108a20943f9827a851f216c43287ef104a09ee13b83852a8509de0698675058109d637c8141096109ce3b387651b4909c62bc868e84df307c82b8bb884cf45a4786426584ce0992136c3091975099e184830d1abd099664d83151971098e02481d884b735e40478c5e84631bbc118409189c216ac73d84ab1b86024212cd35b0ae5095e899939884ab33f465d8c1f128a3612126c0cb1b09091e12380d301a22d7a123ccab019e2e9a122c39507263082009c23d0fb1001e00983de8007000c00342438006175211fc0030efd0036001800c847b000c3b84239800621a211ac0030ef908ce00187748463000c38c422f85520bcc1604225811a048a110cfad043f170c7d0421b8722156210ac36d2959082e1748c8d046e30d2104c44320ae07f608a9552836b44cc9d541af82da278209cd12521c5004e00984b0825b535c33a80ab81b24ecc1c2953080570e5417f909b26a5002e1d0873703ba427c454834b101d00268089486800b15fc1d085b928ee0792001c0050006082c48781b5137e0024005822113d24e54a58852d1196263c4e681310902276a005c009000a147c001812d121e129ca23800b0e4a162409c9151119610f421f80fd00a202ac0fe83d709b5002e00480050a3e000c09694a10b1225a48a84009836a27cc2c6812d000651a4465800916222802004c90f137e04b4001820b036a15ec1de8139072254fc4c740058006243c0028139043500160028a01137e04b4001820b036a54fc4c7839105fe0eac10f8822800b000c588812c800724dc48781b50af6082c00482151b9e0014004890f036a15ec10582150b2216cc42d87c303c605141c48d9309ce0ecc1da8dcb1b9a1414001802b041226fa004c0050012129c2c4851f001604b409993ad002b168c00a41338b46129c2c487450e1a005600a866d0eb5002e1178a0b137e1da40da820b121e15ec50090f5061625ca004c009072626fa004c9bf036a1644105890f0af600243c4908a801300244df851f036a1644105890f0af605ac0058363035e08d40e9400b836a16441058ea3121d002600284e7036a1644105890f0af604cc1d983b5042a16cc9e08d9310b61f0c0f281e31b9e372c6e685010a0a103c27d8dd325b236fc112855709ce374c0158dc9076a3734117800b001206848698daf022608c40be833d069a37048659209138908c61da8dcd045e174c2e887b90f6e22743c8871d278e0cf41a6824b23be3702015c0090ba20d144cc87bb0055089648781b50af6082c2d9885b0f86078c0f280090b9608242ad899925424c72053c0a703a906be11081b4830b18541ec412d845e282a002c1b50b22082c487857b03b60ee41db89f3000a05140f189a10f821f0c84f8565103a52441c489ab03de03ac4df83a907560dbc17689532656263c1788972800b06d42c8800510ca04b2002c1b5000a27cc29488e30a3e1644487857b03b60ee41db87d7104a04b442c8565071207b40b581d304160d8c0d7412d8416243c11281b4800b27cc11884b3121e06d42bd820b042a16442d9885b0f86078c0a281e50712364c0b5885910924f0411785d3001600141dc85d1076a3f640c284f50e221c6c44c889f0f5e1e540ac88e3135626fc104855b06c60dbc08a835f12a6268c465823d047e029c6da812d07e908c648781b50af6082c10a85910b66216c3e181e30712211c42c8849045e174c1dc85d1076a27cc7ec818509ea1c6c44c87af112a) (ReplayFast.packedGroup 6 0xbf405240e78c0e039a09bc4e7026d10fe3b2897e887b168480c442b8726403a121c62b0485107e31691ec883709a440543ad807a49921a0c39313b906d62bd85b0812b162404a41af8ece363209cc36d1a79019e1c8839514fd00861c78cd4802b00840da8765002a341c010875f036a1d9c00a94cf1a0900560108067036a1d9c3b2875f002a30ac2c883910eca030459c8579027234b4663837105e20e9440d8823213e20640f685b102d614f481f41398af21d9c3b28dad0b5a0aac21583ac802b0d041c8841b035e129c2c4813302721a0c00a41398b2243ec2d18d8d1a8e34ac2bc816d02722784388851f0a66144c1f78d7c835f0d0420d90fb07225664a678d47035e366220dd4cf16690d06a678c26836b00841a081b506922c521d6c49327f10d260608579082e1644ac183e70b610ca69d98ca2836b00841a08b150ebe43ec2c88d33173a438c0da8d12804300841d6841b06520d241c98591004216d443288251252333a20dc02115f10eb62bd857916d90d26010806717dd0ca60108ce484cb42340d293b680430f3c010425b8af62eb20c9c579182d00860c983910042163c2da8865104a092442c825b023642f212dc06717c500860338021032630ac2c885b510ca20941c882648327096c1a082470326124c54d41938042064a152c579163d00861a48cf306520d2401082a51b1a042c5d64349854a00842c885790b6a216484f834928e60eb420d876921f6335a20dc3ad004216442bc85b5054a0d2443288251a0a0e4c49485bf18d50eb61528349004216442bc85b510ca20941248393125232121a4caf9054a00842c885790b6a2194412824915e5063e8ff8b1a8043019c60b806717de0ca40338349147e0a942d183211f16063c0104349854a019c19485a30692063ea7d868b184e2f8c12494bb031d0d261d68c2705fe0d2441188190b6e14cc2468c12875b2b4c8048ab886930eb46014347961a438c697400d8f6200321a0c067181d0a9667282a529f235ac03382a5181e168ca7d8d570b221a2ca43885f0f0a063c650431fa90e355a152c06704b6303c2c885b510b2427c58a90e31a6503f659f933b17e1019e1a382a50682019c3b28d0680cf0d04152834701fa019c53e40fd81fa1d3c683858f16ee0c7c2bd94612c550d061a38341054a16b420d834880cf4e7c033441b8eca1d9c2498dac8683106c1a38341273e019c20f8579154d107e2c78391217a0bc4537434188360a941a38cc705e209246c888210f522adc1a0806688370a941a3841b083e124c5e38bc304e22eb220fc493072215ec2ac8d2b0d1e34b220dcacf092615ec23e43518a5e2eca1a3c3470ebe51a4a7685ad06934e7c03393f8868f33945ce834706920d441f3c5330773122c6a74351ab0616da1a4c57b054a064a1a3c2a5161a2c5c57585790b1e16d442d87c327662b121a0c0d3083d0c5e9d9933b18f10a96a34939f115600846de429fab762e22124c39105e20eaa0f4cb9b0d1e2e7a0c9cd6b0d1e35b20c7c67505ea1b22033c18f1942019c1798ce480cf019c0c78ca10326034c58a95810f8e122c3d482251a9d064e6ab818f8042063c66c83b90eca03046a48d071672331c17e836d290a2f1a0c7c0670042533a033c0671aae063c6728ca126ae2e720c7c1050642327c06980e51d25019e033832100423e2c3b38d47198a363459a838f06da52145e14105814a338c1868c6c814b0c041798c9e80ef56946734067862a4fac1848c728043019c24f85ad02020dfc03b8f79147e029407580210a7a122c2c8875f14f65684acc9553271a091c63640a594a2092c1bf83ef02023e3c1fb841b22623da42458a5114f6045c08a8e131d2a0294266845322bd01de033848b11560dfc0808067093e03947bc8e95087a29ec52880a50232384a033c067093e1d7c080837f1ef228fc03b80eb032e531c7098e95023241ac534857927824e041a3407780ce0dfc2d681010ebe127c7bc80771e7e29441258a3f0582106c0f4810501ca3a5408a906b2b36527c7798317059629ca082cf3f00c61acc2d084e70e8e1a8c7cb82cb0d2e223444587ed1076468c7b490cb274a1b947c782491e020f9a03bca3f06fe04040b58021222a106c709811720d629a42bc834880cf0b04372807702120dfc08080670b5a127c2d0846d274a516c14f407780ce16840fb4067831e019c03b82c10ebe04041bf846d0dca119c3b4849b06a204141a08d4e80cf064c160849f0b4204041bf86d30dca0a9423f843f00ce03947bc8ed91d2a04147cb92571f1d0a96865829f853e29447bc429f853e0a9402380b0893f1bac19041af8a5e06ba22ec45d0a31094e7b782531eb90fb631683ec893716248a8447d96722be43478b3488bf129c738445d895a1cba22dc049008a137222ac07100ea4d121e9c2a507a60a72224c1171db5110e7738f87022e388221ec5a103f2063c03b4435a4aa10d412e9508886b3d7c1278f70833f067c6fb8e1303663862219c52f1ae910ae2c887cd1d65107e7f0874e883704041bf8ed882cb0c9c0a5816488332a6c3b38ab2882f35b43b08d6a86b70d6c7e8441399c63acc60644118d1651f2207c5a326d11036319851887e30e3c1c88cd687d712041f4cba10a5a2eca1f0c2fd0bc508f611e8796841315ec10443d78af615dc5ca435b87f6)) (q (ReplayFast.packedGroup 6 0x14a47e3849d0aa90d4e5cb8c090b22144c2bc950d0b650d1e1228a2d12f62a0201cc58d0a5216cc42d87c301fa0d1c01c93ab16d10d1e5f8803919910ace15983af2aba0c2464a421586e20c241d741e986e200a209cc139178e04e400a8da70af2163429485b310b61f0c09c93b3198d04e609c801503d20854294857928ea216c3e184df1709085669181e98af2163ca3082dc827335b41a38015042a09142bc80cb10b61f0c18b87c30af204e40f480fc868f005410a824506a64e741a3841101962164454933710be1ea46998ca127424cd462944118af2328467280d305e610421a3c579002a0d1a20aca65276628b21a9c215153507a62bc81e906a5022e7e385550aa21054210842f085a0fdc2598fbb1f5a38947e88621011646d4af64347868e091215fcb5b169a140c15f4215a8d215e400a95b9042a358c29485b310b61f0c1944215802a56e42bc849f027208540048bd8893f56e42bc82150012326a226d59d1a650d4e8678b68868f04e46074215973e2e5c59f813987423f6201cc39d1fb1005601c8015163d00861c7839317f9005601c8bad0072005409c80390042085400a81ad219e15ec5238bdd1cde0e541c78c1916c22ff210ac021007200545c98a93192e15ec9bd87c1213e08541a390cf18090d1e3af80390b220d1c87d80c0842b2e4c2bd937b0f86216c86784d3180906b62bd8591072606b42d988ed093e364a0d7c2291035008601c8015004204e63af80c10b464da407dc1af1aad008600a80390926085407d874f1aae04e401084bd10450086aae8c8b075200841d742158926005401c8353089a2d8460b80390b2212ac269857b17262e2c1c9821489572164432909f104a0d1c87184ab0b7e34ea1a9c5ad092600e43a38c1706a6124c01c84db10362164269857b0a6e2e4a26dc0150b5a124c3a3876f0742163c84f88a903da51fc0b587112ada13d2269c5910b662eb40d68d5689572f748718c8a889b00e46c842bf841e0afa21bcbad26763472207c76716690dce2c493ad02650996184827a815719d418580aa80430c2c010418f8616535a01cc015219e00e2055c0ab29ad00e61328adb002a00e4a528265031e15e42c885b510ca209458a8b350b7e2bca1a4c7c3086d063e00a840f0073099459c80390eca099458a40398b2209942bc834906e616441328039162e2cdca438865104a16fc57a403986e6137442c85ad0ede16b401c848d08c6126c8cc818e886f2bcc9d98ace86eb05440a3800286e7099424985910af20d262da8865104a216c3e183492766283c4778ac48693284c55e820915d50996132875f002a43341a484f704c90d26132875f002a4334132841709560dd4132801507de034c1b9831b069210da0c8c31b032110de1f780e51d260c246b641918d4206421a4c2650eca0d221b9c3ef01a610dc634838301160dcc70991731d2910de06985910af21d9462983050823134c1dc43ef998e1d94650437584ca12ac9fb42c182c63a22132c265002a0b041ba840f17c6309c186827b181d0dd61ba82c184ca12ac2bc80150b220b042da8859213e438c2268411086e15e42c885b510be1e143d4885b107e16b41f7444d881e005221bcb61192510462bc85910b6a2d8427442c18b2215e42da8859213e438c13284ab002a2d84547426584ca137428042658822217c3c287a910b620fc13284ab0af216b421b83ef05822f8a21bc2650582309a208c2c106eb12ac52542c186ea099425582c110b6217c3c287a9107e15e42d68dad198e0fbe0698675061a113408f86c9086e1042160c2c110b10dd642c826509562adc160c3ef058109962bc8265290e164426d42658956216c3e182652b22515c5a3426590ca209442d87c310b2427c00a9583211609945e3885b0f8621944128859213e422c13284ff05da0c6c1d7837516a513fe5d7885889cb124c20b44db9dfe16d2257c395185511f61818c44836716fc5ac41ad836611f49db87c1035a1ab20d9d08d08fa06cc9db44ab802a124c25584ad8ebe433420bc5ad082e50fc3b38dac895712ac27284ff0b6e123425744ab8926005426d8b610a02216c43287c3104a12b4255931f072a550c5f144db802a2d8426d4537872624a428dcb570b7e2e0a289c865104a216c3e18859213e15e418b82652115136e00a85ad092615e43b784dd10b2216c432909f11521f0c41284da8a072d6c5a683071735136e27a84db046e0c6480945019dfe521a27fc85b0f8656f2207c769081d13962c885790b6a164442c84e5213e2e74a398b8e89ef30ac3b28c0e86530ca45cf44db89b62e7c31e8b8689eb0e0c7ce83b187620dce1b9916a89d3216484f90e31a8d139642c885b213e1f0c87193b31925137e99d93b3190913762c8948689b74cec9d98c8689af57149d944d590b61f0c9d98af289a714cc3d5822489a30e7c39b9246899b034c0688b64898b42746c644c1a75e4dea25ec8190b6e14cc2468d6e8963034cac343ef87de00e2257cc130a662b6a219c5ad163214cc21944ad97ca4ecc5a440399152427c2d090472a8e51fc2b8803889572f849d98b44894b1644004418f9f8e2f240c7449f834a258a13bc30d04ed06fe1ca81be80531d9c014402b8ec600aa115c763045507ce1cc81f288fb15ec4bb424380d2090a20fc06b083d041619f8104814b) (ReplayFast.packedGroup 6 0xde49b6467386ca2e3a15ec365057917be3378bc6853f0a7c2f7466f8e2e2e3a336d0cf0abd19ae1248a6e84af095ca6546678756550c1818b508cc3149c5d0465d8b6a15ec5b241cf83b2073c28f95948bef17dc6444651a76602ac3e18c2910b63b72325cc19182a0c2c325464f984e02ac60b4205948e02ac5244173a71a2a6a005c57b04120e4c0b98205001503de104857b0726164418595431a4a206c40e909f0f86422c0f781e500c604ec06a80cd02b203dc3cf87ac8c9b15ec8b6830b1b310bbe42c82ef265a2d62325c58f072a156a324d54700064ff21f4c3e909022eb2323c30f06122d2a1a9c353145519065038be28c7f23bc51b43298652356220ac41515250c1e185830714a518f65818ac327662ba231dd467199a364a31bc4811a9d187e85085be8c23163430f4571802a18442b88ac88bcb4e3456744d38a52134a0dac5e503690dae1b5885a8c430c2461c45158eca2ce2269c4e70e6200042698b3886a30d44567445d88ba145230fd487163d186e2d3889a881f103c58a4619984e1d9c60746139b3214b46be461185422c72307c57b0aee2d0a301c27315ad1806246954c85eb0bd417f82f117c10bd660682f517b117ee0048a92896312c460b423d847a4f120b9c591213e551484581ef268e35140b985fa8bfb15ec2bb8b6e85b30d1c16c45fb806e000a2fbc17927c917c6185857722d917be5aa830b16e917b642d87c30bd72ddc9cc8c748bcb212c9cc45e399fa1cc40008d070e2e335a2eec57b28d5176ea5794a08bab15eca68946a8ba74e34642455f8abe344a2e8ca9b200a32822e5c5291629171e6b085271a9d16e638b8a8e8b4b23ec5e1455fa8d2157a2c9c7651a5915c69d98aee853f0bc414f455f999e157c3af87670eca34aca2e8d2c85b30c8416c455f970a2a1c2bd9097190915761398a208a9f32cc5d885031b3514f62bd8577176514e62798fba8a6f15ec85e45138aee42f2281c57b0eca0e5473745018ece15ec1de44ff8af6156a27bc5330b6d10be1c9842e89eb3efc70e81b11e2d06ae7898f05035637da274c05307b9097e739907d04be405a0afc00f02bd137e2bf855882b7056c9a444dda266551a057c769015e518c0748637045902d63b4813280a31da405780b500a1136e84f956b27f90cee249833a885736ac3988d2100010ac61c783a5103a076c0a5832705610cee21594c8867304ec0a98002854f1f0c0f281df0aba0a9a158c7ff0f86078c0ef83390676157415d82b1217d135e26e8d2680e71a04343807280a302bc3b4822d00a21a0c26b805886330c64995442b9ace10ac26d42bd872a0af2215cda908562efa06bc1dd0ec60e5439b962b103a58bc06b442b8ec602ac66040d78b2e15fc1ca962b268e10ac6a2881b01ae04ec84f800303dd136e26d8d6689bb522463144db9b52136c5df84dd1986549c05544dd998243343af80aa89b7136c5df43738a7e129c1b944db99824d5c68044d780e61bea103c205040e203a269c717160d12f650e830915d9127e55d836f1581046e1ca87c10f86046ca6c412d9662123c096442faabe0dbc912441381b254a49d9428f87220d9419386b1051d07862bf80d903c25212094c2f106ca0c9c094412d825a2cc21a4c3490d7e1aea1a4cf850d8e3f2a096cb35163e2bcc096841315f104b60968b1483e70d94561418f86ca07ca096c1a9163e063c255818f085e04b41ca849e831f063c1858af2831f10bc8ae818f2b160d2440e44ab86160c54509412d95ea04b4568418f95ba2ae45698395031d127e58a8acf29d2288221bcf0b096e3dfa092c125162910be58a87631671104e9ab8ace862f0344582909128ad0a86139803901f609cc3af94cf04b5030e30180c2816b175c05a4273807200545d6857b04e502d634f80b484e70a846c2425b8072096c1398039018109ce01c82730543104c42d87c3086d09ce00a8d85007300e413983170ece0a84294858d1786400c69542a1807200541398317054110b61b883a4862f127c01c82730eca00545e38da70b1a14a48018d2c851f0e448134273885a00e400a84ab0ec21d7c1398b9d0af20a3c2c685290b62216c3e1831684e715e4139939d085d12ae2168579002a2e6c6af8c9f0b1a14a426b428f99364d5c14742738a5209ca216c42d093f55a401c449d82020dfc79f442d802a12746d3858d0a5215e42168cc6893b00542bc858f1ac214a4ae29580885f5714194442d89ae2f1a209c58d0e3d104618590f486a700a46a34347820a29ea09ccbed06162f4a01cc139007215e400a8b651772163429485b310b2219484f88252b6e09245a390cf16ed04e601c8139002a0d1c7b9885b0f8615e426f43478af20d1c5888cbb276603643e388411b4603f607e8008868f06b460f429f85fe2d8a045c24916c900e609c829f00720054a8685ad1156022c86780eb020a55cc9c342bf861a328214fcc0f007204442bc829f0a5216342d8885b0fde1f0c42c909f0272532c7ec838528ae0afca718b5b04ee2e6a15fcc6d04ee1d2c209408b8d661da4045429f802a09120f5c0ff085900e600a834728d200e207ec675267100e609c8579002a10441a9858d0a5200e42d9885910b6427c3e187ef01fa0c5c7ec81eb2b862dec5ad8b9b070a03ac14f8675057e10b618c823726e110462d6876906a6))) (q (q (ReplayFast.packedGroup 6 0x4e60c78d46825315846d140379786003617a801f014e12cc0d08487006e15ec496800d125a15ec2c88129027232ec2da8b6110ca22d46494139825224b4162851f198e002c2bd83930b22415c2da87bf05da0c4442c868b0452082a094c92d0a4e1234653400d8b2231f4a43955310b2216c432909f0f862094006908a806f16440948b5d16ae00dca4341298b2216fc4118819290e2eb2010c09117c5007e0538487003e008409481390af615e45d541398b22064c2d9885b0f8607ac6624129879e0e4c2c884b3032604a427f80ab05fe31d2010c091027202440108bd307220872010c09103e240c41db401f890e029c00f80210af615e45d5815916f9008600f83930b2216cc42d88650f8620940108193276e06cc43d836f03d6324418c8c3883d74ecc6c641b38a02320a0c9c1b309c1008600f85910b662194412885b0f860e4c6c99381058a12cc08881a12a8600340d9908d03ca05440a3896f0005007e04881f5032607c400f8be1182a19449d987c3103a216c43d94711802253460e401f81222f8c0f8809103ea02ac32590312a86007c01081eb1799056601b85b6825316440d09381068216cc031885b10ca1f0c41285bf001a06cc8b6908d03ca0bfc0a88147017a255411e403787262194412887b074e0fa2006c0630a36256484681e5006e04ec0ac80bd0019046e2bd8b46814f046c05386008237029c08d81830b220f5c2d9885b0f8604a45ca8c9909320a7a094c0a70492060c2c883d70b66216c3e181288493121408d41838122303a0bfcb3f17b23034602935717cd046e0538091090e046c6038b95193212946a9411b87ae2e7408d87c70f86210442d80fd0b220c7a07ecbd9181a301406c80fc82532e7408dc29f067103d684f88a902fe551a053c493014d033608487370af60e4c2c881dd04920bc408d881b1a4a079484f88a9040e05440a380cd211607bc3a684ef01ea09bc902410983ba04a4005c87b0016206a053c3d10b22060c24395990212029c23e83751966557c3e1885b18b6123465243758b2204442518ca912ce521c42c885b2aa6042c84f87c306ea422a251c3930b22557c0aa87c31a4a207442d82ff062221eca438c6f18660c64645447d83060f442438109125a3664084959908fa029a084d5990b2213842518b5d16c6521c43290f5104a0c4443d81088947566427084a32b3254e2270cb8308222d5a268c2f120ad0dd60f1837503c911f62c8856282a715ec053c591014e16d20a4c57b072616442df830b10362074692909f0f8605240a9908b03de07940018481132d029e2bd839310b2216c432909f0f86209484581e3276e0eac0b5814506c6029c23e8c83062230ba23ec30b08f9128e1c98865104a21ec00f83e982120eaa1e8c49305eb121c0f880910c9e2f8a0facbf917aa2fd40558b3c82730bd409c41838122147c2439599030607d460785910b66216c3e1829f19320ce6aaf8c78853f4ecc8468d5302aa343a0fac1831739022e0458b768307124c24395990a3e07d42c88393270216cc6c9885b0f86060c0d9955f0c9a32d20c1c51f2b3216cc432882510b61f0c08880910306140427f908d03ca31fc4ac8c8305fe0ce20fac4870a3e02440fa829e876f09245f480ab17d90a7e5fc818317aa02ac5fa41f583e216dc42d87c32abe306a0f8c091168d06ce1c9859122da16cc476886506ca0dbc412810883072e0c5bf8b570be22cf20b3cb3f2abe301a084c393053e042418c81b31a8d04263338b4a8207488c0b3409182d22c44a3483e902d202440fa88ab01ca16ac2d6858908ce07c4084810300ba128423683d101460edc02b81d90522060a0fac09128d216b41f485490941060e1e884e1265e015a04ad0ff211d02461f4944702d20fa40fa91ad29d6528404a85ab030654f4081873d00ba02420fac16928d20fa42c3861b0946091428f88ab08e652848d687110b1a05ac0fa84f8815f1a14057416982d251a49c98244876b129c29f83b509350b66a23824482d313440b482d90b1a51a42e88a6f020e32ba2e8c57b0ba229c22f5c8130b690b6624282d889a32d940b4c4d10b1a4e342f5952d09ce19bc0b445eb89a216349c68bc689a31344a348a6e89a351a455b866d28d228dc2f581db28d24cdc45684d1219e29f22f5d52d151d17462da8813196116a60838c9685b351a486785ad05b115862938d7c8a03550c9d98d1a87d30fa46ad90cf07d251a45558cb5176615ec84b8cf687d351a445580eb07d214048678a9b19ca328417985d08a030fa4a348501115603ac867855f2abe1f0c40e856107c231d42ee8b111a0915863358a7c8a270c2480243e9973a2d9486794690a0228dcad0851316222f0c2db827b07d1144e42d88650f8620941f085ea8a03144c2b0857b219e16a433f858f020e14049c68c988a03163c1ca85030a0232a42a7c4850a9d19fe6ae8cb7212e33e22d4c51328d22aaa2b0cbb30a2715dc28985611ada163c3368563a716557a2b0c5130aee51a4867855f2abe1f0c42d90630abe557c3e1881d02aa15841f08d068ac3019cacd8d248a272e742d490af219e157c28985610ac6163c5b38b91051e2de2289d0cf0abe1a04a34867f2b42144a33fc6810aee28e4513858f005619fc51a852d091628ba340c391072a2de233fc55b11da56841b28a2a8cf7) (ReplayFast.packedGroup 6 0xb320c1c4930b5a03f40c184930ebe33945ce94690c320624699807b1a26063c049868719424d5c6ab418f8af616342738d5b2a3a413a0c4c4e7072e05e45ce857b13c212342e34183892635aa0c0c515162904260848d6c82ff2bfc2d685511656058c59381551e2505ce0a5814f1729032e0658b6882b71d94634415981f600e4207415389022e8a0a8cacd00562afa0a4c97b0251051e5ce8bc702730dc44724129968e0f045ce411f890e047600180df162a000c06f8b1f092615e408e8003002a037c08f8b2908222bba08fc003023a15e406f811f157a1044566411d800651a408e411f8006037c26a8610823b037c56d410b802a180a084c4e7089901de63b807681ff0c544e540fd882e549a07cc0d5054903de0d0825a81bf06841394039888200e206ac1a1054103361fe80f8818710840ce40a78ed6037a048c4211b4101e63b383bc80e700f40614021ac2a304a009c57702aa004a00fc01f2aca0ae4756401fa002279482240138b220dac2d9400d9ab60f146a7400b831642c2004c03f0402004c94e400380160084004800d0122007c039800301ca1da404a8ea680e715ecad78415065216a49bd8414801b124c0014009890a000e001809100160084039800d01fe05fc2c880eb00120e742bd832e8013336c0048c6c80e7002c6b5858b087600842bd800b000603ac04880cd288e03545ec8c9b0b22121c53285f7048e029c19785b518da0e8442d807919461f0c1ea920903ca01cc8c740d58042000c07585dd0016121c54d40cd80163284010800b000603ac2ee8a9b0122000c005802101d6344c07f8c0f0b2203343e0909f03de0e7467240cdaabe356a065cccf2abe3372045c579048d00865ce800b800603ac04580cb001616441c9820903de1f3c3e180cd2766008455340cd8116002c10480cb14dd008600580cb011615ec2c8800301d60e4c0f7909f10364edc1b187cf0f8642340a281cf075608242df8485068e576454280a12abe21ec03c8aa9014e2a32005c0910196022c00180eb001603940108bdd17aa28f409880d128ae2f4c3e387c308da1ea440e885b1d32047c08e887b0b6e100451d831517ae2f6c32c8be08043024404580cb001615ec001802101aa1f0c40e80eb019903569bd9590819b03dc06a839510f615ec07e885b0b6a16341228513148653e4526402181220334102400b8042121400540d58af6035207ec57b0f864dec52540f78a26290206ace6f1495002e04880cb0116002c52540cb811615ec00180eb2aa60f42053c18102b5022e00180eb011607c42c8839303de427c40d863f16c9022e00181f10b2203ac1c981ef213e206c07f808a803f00340728a45180a12c40838ea70ed23042006c00d17b2299445c8c96801b00342c8938d0bf500362bd80fd148a21143e5937a8007000c650801f00060034053859102e5029e0018182803f2e74001c091001a032c2bd80030412029c25881e50f86207442d83e1003e03dc5ee8bd517a6041c43d85b501aa2f9207bc209012212c40728ea706121bac749401f8006024406580a7019a007a06acbd70b1a2d8412240cd84120c24613827b182d029e0658003001a1214048800b003f08245f1400b841215ec067937b061239bc50387c70f860e3c1b187a910b6309c9c682130b1a048c28f82450106075c0c58c028007000c06a8591019615ec00680a70b69000e24280d501960034001800b14c229b400f82ed068e0c449b89209149e089c3888237069e298a005c00d01960354001800b003e0bb41a3830306164dc49048a5b044e1c4411b834f1519007e065905701a9002e4968a84800716440018a7114c229b4015800b14be298c00f8311019a293a00fc59100560e4c2bd8d25075605440a3881b103a04a4adf40038342007c07b810900060d1c181830b14b62a34066c37921c1000e39b83930b2215ec0ed916d1a4a0eac0668151028e206c40e909f040e1f0c84581ef0006079207bc92d1569007e2c88a89150a00ac00f80f70a5a052206ac091001a292a065c091001a042c07280d502720e4c0a980cb0d4605645ab8b5d0af2091c7f1832f16aa0bb40fe86472aee4dc49bb82830ce63a52065c00d0122042c06a80e502720e4c0ac8b5d16ce15e41238fe3019611bc1978b5505da191cabb868b05d20a0c177415986123f8c5d6415382a60c241e790f482a72d8c5ae83151fc504e65a08b3b09620c247538e9304f61bac5a2410b801a03540f88591072612140858b63062a0eac41188190cb9042e4778823103216dc0858245288e0faa085c4810cc103560068a36814f15ec42d87c3012a0792006c4930019007e2c8857b0b660d5c06a400d8216007c2c8800d090e04e40538c96827316440048d5681ab216484f954710b61f0c2bd908d03ca035409d8129a13e077439b83a1040e1922085c00d1739029eac19486806f0624111401f8122303c006c01f198a0bd4006801f17861344682401f801a0bd400f8037021631d201bc2f5125a007e5b285910b7e208c40c9487090e2eb2006c2f5003e029c0068487006e331428f813902a605640c78129032625346d14193891a34d2094c3f7025225346a3418f87260d94a408d8c82b3147c0a982c5072605646a383191b1a0154633415987260d9400594811b1d04e669583931b1a04e402a831918cd)) (q (ReplayFast.packedGroup 6 0x2c52052c85b015e01ec15585b680ef15ec2ac403981aa00e40858111015e03f407b808b0abe04a416c4039821603f40d080390116157c057807b02c6052478f80a50d6601dc78586d50dce1b8478c8f151e2e17d430e86690d2219da052c111014a054e1908f0a8293053c0a58bb4825302bc03d897b0a522e7c0f48bc481ab035407e410b81fa022c2af80fb293e02bc03d8a3904362a7207ec0af027e2ce206dc13f01b601ec057811d03e22b445908a2303d617aa06dc0af04d9030603d839101b5022e07d80c100f6022c07e813f147e04a4242810a825304a40ff807b15aa25ec5f8412980f62ae40948b3c8183030407ec0fd14fa056467240fd8116052403d8003073a16440a98eb3213e2164a418fef01f9054e03d949f1fb2288207ec63701f9046ea2381f081e301ec12a40ed80f61572045c08b184e03b40458bef02361a3a076c08b018302bc615408b8182341403d80ed0006056c0a980c1011603c42bd8b71157e45dc5b585ed09ed03c603d815b018216442f685b48117022c0ad80c10bfa01ec0018ccf0b2216d442d87c302c603c49d5938d15c903c666785ad16de2afc240852f029e155c78940ed82a6056c060808b00f60e8439b8ccf088216440ee8b77090215ec67585b5227e0cbc3df852710b2216c07880ed0d1a364c0d684f1087215920d6c7c303c658bc11f419580f623f20a9c17f0183056c75987d5115e054c060857b0b490306060815a82a7056c759909f10b2022c03d82470af6000c057807b15a213dc0a94191815e2f1a0adca7d02b62acca4f868e82b702bc55b408b82b6022c03d80df027e2be20bfc0af1a0d022e03d808b098a01ec04580df015e000c590415b80f6037c0ad80031429056e0578ab7156609c455340fd80f603f454d4149848a12140f840af8e9602ba09fc07b000502be03d811f027e05240ad807b015e06445c2820902fd064603d8003015e28a450b81ad2a7e29020bfd53f17f5056e0578d2b027e02bc03d80df00062b9c50b826515f5052607d80af0abe2fec2c8807b027e02bc6678fef015e2a1a09fc0af1a2502d61b8807b078214a40fe40af815e01ec0d9817e815f01ec0bf80df0322056c1b8813f032a02d40578bc3198a15ec50340b582fe06440ad813f032a0dc403d80df029209141038309075e20743e193ab17861a1405a420780f62d940d68be2829301ec0a4419580f6037c55980af041504fe0bf815b06e201ec06f813f00520c5429983af103a1f0c9d5819389022e8209fc07b14de28dca4f813e82b701ec0ad80de832316b40bf81a100f6058c29e819506e2064c0a7852f1e3e081c1058769032200a45e1420b80f6292c0d68a36832b05fc0d0807b173a55042ba417f80f6047c03d820f02fe0654057800315e6288456785d51669065603d81f1048a16340018af30bca28820bfc20f00f614f4105800315e628845678a07235a05fc0ca810082ff05fc567420f80f6082c0018adb14420824567420b80f6000c58a401380f62e746078d5b2a3a004a103cf0d1e2654d41bf42058956287c1848af083fb28940148b4483eb2b14a2b8b0c83e301ec001801483df01ec0018aeb271e2b120dac389152906ce24380de832732d45d98a071555064603d81ad0c81056e5ce93ab0f86120442d84f71a9d056603d8bef04122dda07ecd570116303a07dc07b023d0306123807b82b203f4060807b01f62fea0acc0c11a561d9c689407b80f603f606085931a2501ee3af90cd0182333c03d8eb30f9e1f0c07e9399170903f60608c8480f7030403d8a8681f703043af94d50abd03062d680fb018203f2099c63506bd030607d815901f60fbc03d80fb27ee1214099815b0636030406980e5036a064c353802f09163a4c184954d09360ed42338190832701ec9fb80c10af206d40d993990f86216c12281930916171c3b28d7e836b01ec9fb81b3036a16442c790cf1855056e03d80fb27ee056c06081b3273201543e387a912120ee20f5c58d0b1e2cb20e7c48501ed06061b2953a826703ec0998d070eca3392099c0fb0266056624280f7030104ce0ac80fb07de06cc06782a905e615ec9bd87c1213e3acc0ed8485018204cc07581cf0e6e1d946dd8c0f272e34ca0e7c0fb18564e5c6b68d49072222f20d9cb9d0eca2f1a0adc15b18a506762f78bb88327163429385b083130aa46dd41838b722ada0acc07b01f64fda099d09303c903ee07d9569095903eeab480fb026605640c187670baa32820c1d5690ebe04cc0ac80e90d1603ec03d8347198a4e643e087f51a0a35ac154839105b504ce3af90cd2ad205642bd807b0c3203ec3af8133048a43ec19083471b8a060c3b38ce52a5e32820c1c1dd1ad6351c682828f198905665e18767173904ce07d81330ece328412b8ce4826703ec6828257198903ee03d841881ab121406a409986de0c3c1d2407b89ca121c24981830ece34ac0c1876709261d7c0ac8bc300f6368c9c9861901f615e42d1818902660dcc04c875a831316446cc955f0f86216c24686130b61060e243875f092603ec6b58b9d219a33949ab8ca080ab0c0c02a820f070a104a03dc5ad092603f4a5284930b5a03f40c1876709261d7c6828bc30312351c03d8d2b031e366404986710d0e331402680fa831f15ec2c68521209d062624981830ece51a46138d2b083a) (q (ReplayFast.packedGroup 6 0x108c097812b08ce11c422b80dd28b212842c08573097e067c0ec812c80c3044c9658e94802f18b41fe80172bf64b0200bc24b014a3b6431695f907fa181403080330f161f6441487d3012e50d410c83c901a6053c74a80171e1902961fe860500c200cc05283c9078e1104093878b0fb21f4c04b9219043204440d08e95029e2edc786804b24bd049e1fe9248814b18b4afd401780960ff4093801708823cfc96080a5083e20a2095cf571f2a17fc10092cb1d2a55ec10b87d902563e64305865b22ea18c47cb80010cd21bbc4c8412ba5963a5410b87dd10fe17fc709812b08023e449ef8699088218bc33e8f9682574a1410b4129ac32061c000411f8006124419d40c180060abc3af83ab004a030207ac0f5057e35aa08ec3211ef1046e22c92ea8217000ca514107800632741c58d108203000ca6040fb81f603f60018c7081f7000c54b8a6b05e229e207cc0031af503de0018cfe81eb0c541848cc481e308dc1bc867b0e42486c17540ed800610aa06fc00318c5036e0018d4281ab000c66040cd8d4a0c6c9b340cb81a619d416140c1862a32fa05ac003184502be0018d26814b0944066408b89062a9a03dc2fd072252aca6540798006340203bc003055e1d7c7f7403980063652015c003156100a60018daa802b359c001c07b023e00542c78029000601ec2e98003150d00a60018b84802b02bc6968003800600a400a802b027e04040df80a5103a1f0c01c8485018100e605784d280570054001813f020200e4052401581f604fc00a8029000600ac03b80790236091203cc4e70996140c777407780f60b7c5958209273e55c201cc3e7162900ae2e582450236550200ac0fb005200ac09f8245273e0054001807b173a0d4401c8533032500e628f8a0f157206bc03b402b800614a401c402981f600ac057808b032202d49d587c30052207403c90cf182102d604581910af602bc03d813f162e288c1688a0715e9022e057807b0322022c4bd8245273e00a4615408b811600ac0578c2b297a2ce2045c191005302bc03d8d6d04122ada009c5511e25000e07d80030026163c03d813f005215ec2d9885b10ca1f0c41293ab01164e3c0f7887b15d1022e50d887b143100a601480af039e00e609f8ace8053004c001813f0072163c014839b01160da4052c0af00f616b41bf94f4811702d40f74029971200a41a9403980f6527c50781391459000e09f80130b1e01ec001857b0b66216c43287c3104a4eac01c807703dd00e62bd858f00f616cc42d87c303c607949d58865104a20640ed87371426286c1ca843f07560cac156838c8007000c009813f090a0292001c013027e029404580030b1200e4a228244816b01ec55e844f159900e601580cb219e0e5403d80b5157a2ae401c80248197163c01581ef032a433c59f40a580f6037c07c80cb1589022ea4f80cb1459004e03d8191027e15d42bd80af00f6288c2608af4800701ec045858f000604fc0528013005240c40df402986e207ca009c3d7011604fc2c780a5159e01ec05781468007022c2c78013015e04fc0528003019615dca4f8ac706e200a42a740a5827e01ec2bd85b310b61f0c9d581e32abe0d2c9c78aec80070f5c001808b0b1e01ec2d980a50b1e01ec2d9885d0112216c3e1813f00560914562939f02e6059c09583a10c7608dc5a640a590b61f0c1dd40038116163c03d80a5072a000c06a897b031e12f427f40d580f6000c01580cb0aee2b1c1e090cf0c1d032e1ca858f005601ec4728ef30ab60dc424f868b05da4d9a052c07b027e02944bd818f161d029609f816309ce16b42a88bb3159e053c789408b827e022c3e180a4811702bc1c34013ab3201ec06f808b0b1e16cc42c885b10ca22a43e1882501824cdc009839511ca0eac77982ed0d16032c001863c81970dbc03d80df00564d9c09f849f15c2041c5084013ab3201ec045858f0b66216c3e18013018301ec06f813f0ae1004e045801303e20352009c08b2b3201ec2c785b310b61f0c0f880df005606d40fa94bd0025022e03d80df01b501e603d94ff015e01ec1598a9080ef0e540128af280cf04dc601403980f6206c41180f52a0500ae05780c101ee121405780c101ee00e4015808b0abe01ec033944700ee25ec294807916ea07a45b4407780f6337c5b8839500ed01e62af807b12f6047c5134067818200e42c7802b0116157c2fe806700f233d4671839501e1019e01585fd015e030407b808b0abe121c057807b14ea289c0338558818300e4060808b005602bc03d816915ca2afc2818af680f300ac2fe858f00f616d442d87c30196163c1ca8078818300ac03d811f14f900e60bf802b81da044405780c101ee01ec07e802b288e51b4122402b815e030407b8485015e030407b81a10072042c240858f161600ac219410b80f616dc07ec0af018203dc04580390abe216443288a9104a0b7424280fc81db02bc06080f7090a030401c839f0116157c03d80ed0af64eac2ac87c1115203f647d8d6a81db01ec08f8a3681ab02bc09b8731000219bc0c78d3e818303b409f80d5018201ec17e80390b1e0e7c29b848502a1030601c80ed027e030206ac0ed027e00e403d8ac50af6041c34780d5161903b609f80ed01fa121c01c858f0056121450f40fd890e286a076c07b023a03b206ac485162503062c782a50182) (ReplayFast.packedGroup 6 0x9cc3af94d481a7056406682b3020e2d942428371034203940f480d31d2a36e46db837b063608aa083c159019a0dc415880d4819b0684159824903ba06bc0ff832703b606cc067814b019a077c08387c10f8a0c6c4008167031205941cb81e101ca1bf439b8fe902a106fe0b6815901fa07f411d832703d6086c0ee81af2aaa076c067814b037e05420f5c30903d508ee0ff8309041d08ae14782b102e5089603290a9042907f6124830903dd07a60728e9301b3133406c81e883c3076c06782a92ae905b615981fd01b605b40f38159299e07840d0849d06fe45fc05780970342052c13341fd83ce05643af82b303fa0924138827b04aa24a440e87c3090a08aa0fec75f0ed200544218028839f076c06782a6837f0e6c06687370f0e077a0d9c14b019e3c2c9178e92832b36b499e8d468323176424a418f825a120c0f8406180c208ea0c3c58308764f3202ac19100aa073c0ff81932766565c182857f0f8e0e141c983950722281c3f88413043a07f4667875f04ee535415240558322005404b83090afe01545039485030e0e4c1ca83910366063caaa81be8323044403b40d981a609b406c819081a7034c0678194842b18a491040ff891e03fa103cab3040e2a6a109c2f51a9d08462c09150840f1d8c55b4017802e3e3a0d6c8350b8903fe5508d6f1742353c07f8d7c82a70b54682414995360db45474147828e059c1cf8150828f0e541c88146821b0bac9c9810d0292064c0f98195090a511c0b18003219e06bc07b815282930bac0a4815b819e03520a4c0d5021a09bc0a481ad02b507d60a68206835b0baca23830d035a081ca3c87c70f52089424082ae835b0bac186814b03be1f1c3d48225090203e20add39303e1054e1758111219e054a0a4d39303ea0bac0a48485054634ac3af814b03be1f0c40e82151ad5052608682eb1b1a082c588814b0292077c3e1881d219e4e7c10982d304a251ea086c1ad015e4e7c4559393088204b417580eb021a056c1b482a30ebe0dfc3b78dc9002a21ac13980f709be05cc23982ce82b7095c0ad831704b506b605781ad04224e7c22082eb02220394a2b87c101a2076c86781898492059c0ee8db9031106d617981b4842306bc0d6d393088204b41758111219e4e7c139821104ae05cc58881ad0e6e2d94072828f01a636da108c0d1049a0bf403c41f5825a12140fa417f80ee08f41ca817f201a01e410880ae82ff01dc11e839502fe091c105821105fa42e488f42d1896e0b42108c07704224fe218cc81d0f8602bcaaf803886171214123c30b0afa091a108c211007108f60a381fd047a0bf41c88708845708ac12b430ba8ae078c1058155048d0946109820b06ca09420eac77707b601240ea42cf86ca06046e38f691f2e206c1678dba8457515c12840d78456035a181c2f51af9068e7a48e1d03463c5a0d8d2d31aed06ae0d58303034606c47a243039c32069c70242ff98d2317409b8c4c800f178400342fb956612440ac4109889a04246b142f7892203e217ac7631afd0bc61c9949d29310bbe1c7836d09b107ae86781ea819b052c3fb80cc857f048c84881de85073c3470995592ab506d617c81b4819b0c9c0a58b3281830bbc0f8407785de07c403b81e10506005401582bf019a01e417883e110361da406042f180ee55a40f040c183c20a0c87d824500ee00ac15f80cd00f2427ca6594c3016901de0f0828305e20bd43948245002a0a0c0f0802b057e02d415183930b2a01dc03c80c11036427ca4c81ed01d605ac07842f583c24824178801503c200ac03c80f7016a03cc17a83211dad0bd62d384730eb90bc614194c303c30a0c17781f1002a00a41ca802b012e1cdc15682bf015e035418482f100f20aa40f082de85e303540678309063640ac74980b509b61f040ef833506623e1c30b8f5485df00541b880ae85d70acc01542df890a09ba0c3c75f05460acc0c342dd84f60a0c1d442db88c615ca16ccf9527ae3e32168c4052182209a161cfbd09da3ec2001c00310210afe00184d68567000c19d412d800604b2157c0031a290ab60018ef48557000cb0842a580063182151c003055d0a860018366853f000c612429d80062b62141c003100509ee00194b884e7000ca59427180062a2a137c0031b1109b60018aa484cb000c29a425b8006334a12bc003171909560018d0884a3000c69c4249800634c2123c0031b0108fe0018b22847b000c6cb422780062ffa10ec00317ed086e0018c0a8427000c6aa420f80063202105c0031a3108260018afc840f000c68f41ff800634420fec0031a5107d60018b2e83e7000c56541f180062cc20f7c003191d07ae0018bde83d3000c65641dd800632720e7c003188506fe0018c3e836b000c61b41b380062f3a0d7c003173106b60018bc0832b000c5d4419380062e020c8c0031465063e0018c64830f000c52c417f800633c20b9c00316e505a60018cfa82cf000c670415b800635020acc0031b5105460018d688293000c6c541478006340a09fc003198504e6aa59406825f120c3bb412ba44a548a093c2fb05ee2a6206ec3d30cc5029603a83f4812f000c5df406185da251c15b82b91d51005e7098f570066092c7b4829d054618b400b8f8d012e3b64030912d0dd2108c965840102563a547c880dd130612fc2648f9708ca396204bc0030dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x18a416a80650cd233dc3f390eb04721bfc10c40bf88d611b40428493091e1214015810d010e023c05a8ef101be03cc14282e900f102168e186631de240d4819903b050a1adc17481532015018e2d0808500c639143058087090a196a042ce4f1bd21684108808505d205cc71c4085810a0a141aa919c80c7393472786690bfe139c10080631bfa02fc0ab8e51096a02f414285af06aa395472987490c4a08c205ece4f017a37a20abd1870c120a140f0870f0dee145a05fce4f1bd202140de82e91c720b5467b81ff15f1018e7278de91c9a36c46d984b700c6381c04280bd85d205d471c4063896e01042ff820100c604ec0d38265109e213486487af04661ecc1e591f102ae02f405f920502f6111419681e507321f220f0ce391bd219943678e4f05d20b5403c8cf7092e03e467941c7a7a205de7be8249047639140bb86db08ae4f9a0bbcf7d04923d547268249047639149658dd90576182c8ba8e4f0c4e05dc332865b0cc6394c31a824b09d638e410b806d0a8505de24780d482eb0b5467b417385aa01e20aac487005504e6453835e81d30acc250407ba69601ea06bc6b3019902a61c893f280f746b407494631156086c23c402d84ea008605481ef2a1600b403d81c1039a071c0108f151f7a035c09c8c1f013209cc8c580008273160421e40d78042306c25c84b71f9a42b47d1402180422f42067cfc302e63d2a016c1ef019e00b406b804900f607040e681c70b36120c48283dd0b0205542ec84910b8a09144ba8129243615b206bc04900f601d424880b2805b07bc0e680d701a6513401640d784ea07bc331402d819e07bc03d81c1039a1244069918b00020914139846d005a13bc1338f40805b01d4059802d231600044538f451dbe3dbc1298e9b02ea05dc05e8203046a00ea069c27d1f623ef411d8fa2819f035c08881a1038e0734273827503de198c03d848305120d8c22f8139051e09f423680d3064a033c7448e9b05a23a5a067c11503c2033a147c1110272117c78a8fbd1f463a7425b80ce81af071c03d81ef039a120c14482750cc60d8c9a7845f09222acc1478f151f7a3e8c25b8aad14622a5406b8aa2851f09c452e4289809205b213ec27d048e099c7cf427d9f5e08f47d04275891e01ea139cfbd09de3d1a0f7c48900f505562c0934c824f15ac0aa4107820e07bc529812714e907be0f783011879041e62881ef156502a60e0807b0b3e07e203dc37d2a5a01ec054802b06c6037c00a8097016a0c3c1c983a5103a1f0ca2b810681330b0c7a3407b86fa0acc015807b273e037c00a80af012e02d41878393085e026401c881d0f86515ca23826e80f70acc01581c106c6091406f8015015e025c13991ad016a0e4c03d8595013201e440d881d213e1f0ca4b945701d609bc21d92090b4e1abc8c5847e84e70acc015801501be025c05782ad00520e5404c881d0f86515c16f4253914e537c1294005880e0012138c645000909b6204800484cf1014002408f811e001212ec52b0009095e291800484a3100c002424988020012123c3ff000908fe1fe8004847b0fec002423b87f20012115c3e50009089e205800482a3188c0a841f5884e07d210ac1a10761032e18680ca824f0be4093406580ca085210dc50d04e9084e02983dd07be131c73d420f80ca08543f4888705aa18a4334869a8417182c274415f8036057a104c11f064507fe298800483fb1c3c3a24129825226ea0fac12d0a8e021a0d6c59903590236046800483e7081458941ef861e0c4c17c8ce283d722cc2f1419f83b2067c096417f83a205fa0f0c4371ef5077e60787631855076e0a68d5a837f43b496c845121f106ce03a846304220fd20d7c00506b63eb20c4c75f03070a8c175418183062aba04dc09b03023aac15b8ec283030ad415c8ffa82934cec0a587bc81ff052451040f9878a0012012cbb71ac9001607f8025174203e46bf8d4f031200146b740ff85ee2a8207ccd4f004a0bdc55080ff01f235bc6538ba11a2e0c24a2b87c70f861fc440e81811a6e4cfc58d842d070a0e4413b8ceb210635f207fc02518260bdc07f8d4e804b120c07c4005a8ae1f0c40e839507520d8c01283e10f8222a4068857f0222001469b8c7b0ab204b403b933f265a304a002d337000a53fc43d824517e604b4a588cca81ff03fc55041abaad652620c9d02f185a007c9f89044819f13345d280cf195105fe0d5812c82ab15bc2e24003800607cc1048155047d000e00181f5032503fe1c98d6f174203fc0bf8d7d027a5294109418981f21d1c247830282ff123c07c40ff822203e467580f301fd05ce2768fb682db0f74aee83da82a3476412e8878820f120413740d383423b6476f8edb1dc2071c1688eca819b03340f882eb00be041c150837d01a5041e242815880bf0564242805f0e96056202fc2eb022205640b2805f063607a202fc159019a0bac0a88165022203b412580e503d2036414b8289052a09f474e8e8f1bae3a4402f862302e6102c74d86d702da14fc7508e87002a0b5408341738066464473c416d891611b474c840301f10596080801482a3054417540d9822203620a8c11100ee034a083c11102fe05ca069c11101ca036474a40cd85d606fc0b68159019a034c0c9820f04aa0db41c79485090a082a069c159019a034c113825703de033c1268a03053a) (ReplayFast.packedGroup 6 0x92c04583cb105220cc85487812452389c036862d2482468c6f284731c65022e045829b0c1a3832045c4410caa195c08f84a104760074142829b0c1a181c12592290fb242a40bb81051c7a0adc03691a32b6205c2031c06d07d900763068297050a0a6c30586550cae0074236806301160624070847308ce11c430586070ede0acc25080a921860dfc17294e122a5022e32b860b0c1a0a6c14b801d08da05dc031c063018a40f2013c08d1c21007630682971eaa0a6c30586090caa092c04581830ede0acc00e802b01520dfc0d081c50396110c7bd8f3d1e1612ec013408b8c0e1824248808b003905de30386090117170c927401d8c1a0a5c14d860b0cae018c724902f047e40f400e8177205a022a0bbd02d0055007632a86570882007425041719bda38f471795e51cc9007608f8441050a0a5c14d86550cae11b42358585003a0394174860d0c16181c1a3806303263ad200ec46d050a0a5c23582e90cae19542cd811f08820a6c30385c323020d1c072801d025a0de42a094af0eaa07aa00ec1a102e2118c96a801c82e3068c2238e92820b0414734823b1ce5055e3b5924e82a33ff411f8e3481cf05c4073413b8b86034a09cd18b0271002e2a0800a822b38747d2823f1f65043e7128fad047e3eea082c005047e41b207ec5e10bae177c0fe40f79c32091c70b40859c36021470c40f183b62e72077ce9b1d2e099c74e40df9f1e3e3411e8f9281ab0acc054c015012e00ac03b8165015202bc03c8391074a2074060c1cf01a902a606080a9129a0914015816500ee169c04b8015219a482435794bd0ebe0ebc40d881d213e1f0ca2b80b504de0e4c2ca81ed05e205ac07584852a2a03c424080df0cc60aac8c5808f1c3502a6015816500ee005404b80a9219a1d7c18c83ae815300ac0b28077012e005405780392abe01e43e180a8818303bca5280ef219e0acc0778015016a03049db881b213e2d8412295b703e103be3a58097002a0acc01580f703e20acc0158189015e056c50140ed829602ba073c25d011a06da001c15900060acc01581f101b6025c01c857d03c61f0c40e82ef0029038681d9043047e395206ec4fd295d026e7688ecf047e378200fc01f0492026a062ce49047e40ba05fc1e9005502f68cf9556817707cc1028a1b061a2baa042c2671c29014670b823b1c290026004854b022203f400a831502b2021432c805080d706d403c4069843a524412a405f817e017a004c165091e0022006d4af0cc900260b28541001a0024176810500d20de411b93b101ba18bc9b340698b8643340ab405f9c2a386c11e8e1680b30c3418a81dc807b044407280d9021e375c250846d1d3202f411f86530db61b9474b86ab045a021a006c00d1876314a006c30f060a3282004c00d0012123c0a9400d8012044404240098222002401e8077001900f6088807709ce092c0e681c30392068479f8f0d00a204ec19e805f0e56141439187291f1e0ab4035805902fa3e543da87b921d61fac8dc8f6904f23d5c01e8a7680bf044433d80fa80a3005418a805e801b07340e48f0d03863cfc09d8009022202740d0824500a20004279800d114e18e41af8f691f2e03b41a682c92412096a028c54d0966092c8c58f8f00d23e4c14986311eae0eb47cc86f50d323f94028873280d308f416c8f8d0d86465c0ac8f99075a3d5c24290ec801b002408881cd00ee3e3a004c0a1013a07340e181c90222151c2a0824502ee16f42e185bb02f6120c0738009022a3b6477583a307990026125800d1fea48041498f6d1e223d0c7c78e991eb601a409d80e101760022006c00d1d4e3a6474a8e9d114e1b1c2fc8e9102a23a32006c0e1176e03140068d770ae500367c78fbb074600346ab40e7822208f40d3811501ce3a747a380e1176e13cc06282590001039e08a824b02223fd414980e701ca3a32073c22b09e6000407380ef1f2a3da472e8f5681df045408881b101de3c5c72e8f0881df04ec07741b181ca3a3a077c11100124a7405d80ef0fb20b5c85493131d21069e11e824b1d9a3b2c76c8ee11fea0a4c76a8ed324a242ac94e417b813a05dc2dd85bd0222150412285470142070c2418111120a3b6c7a081151d2e03845db80c50ae606c49ad8fec82ef123c2a081770b864334176815708e64d9a0bbc48f020905d6880813882e71cc42f1800105fa04220b4d0cf068d059e2cf9513091211cc2ed865a81ef03dc0ac830102cd055e398800102120c540ca415382a60c3c1898305193d054e0a9830d062a30c20a9c62118a10436069805304c502fe05f8fa3047e3ec205fc25104da3e7a05ece9904a23a72042c0df00560c3c00a406382ee18cc0e3846d00c6229445395b5001e11a4231846b05d202146f48e4f1c72381c16a80bd00f2123c2418581092215cc12284a904ba13bc0968e530e664dcc33140bd9bd2393c71c82d505d2567c05e8e4504ae03e40b4848319dd0216002808508d618ccada88a708da16bc37286990496196c8e190370be63bc481a903320163d4433482d5041e090c3a3819120710216002846b08da229c17488a5001e0214247848500f211ec778903505aa402a031c17708da071c3198f5507e6118c2358063000a02fc231849a817f00cc235846d0c66080405f85af0dca1a6412582850cb6470c81b82e9201617cc77890352066)) (q (ReplayFast.packedGroup 6 0xe32a80350066000c304860702ad00469c994c302ce22aa001c6550566195c250858b0caa0acc32b84a1087600ac01d815900660044305860708c201dc02c80d52b660074a23922d00062fac7bc401d8c1652bc45292090642007201dc65502b200cc0088657056600ac03b84a101521d0c30d805901ba482408e403380660044306860b0c0e182432a824b0ede170c241849101ca02547608eaf1d8a3b242e48ebe8067195401985c30edd00ce01d875f00b601842418033190a19d468e403389220044306860b0c12195432b806d05320a04190808b006611b4a1d406d8caa182430684910c16195c036809b068e4354031409b9eaa0ccc8248e51000a40da036c6550c121834143806d068e3d541998f8680db01b4172408b8666031470640618caa1dba02dc6550ede00ec24184910022183430586070caa195c072805b00c2022c04d8ebd000a376a04dc447057632ba045cff3000a38aa030c0e5012a3ae202dc48309220a641438061195e016c81086b9068e4144036c47305c5016e223806d1d620b8c1a3403b8caa016c695865502b2170c32a865700221834305860900760a641438159090636342eb8f8d01f2111c036808b1ed22f2c76c823b058e3e3c23581b305d233d2045c1590bae022c00e406d88da462475d823b1d79016e32a80110c1a182c304865700da0a6404d81590b86031c706833300b5031e02d8333018b2f2c0028f5881371954695406d8caa34ac32b86550c12182c306801100da05643af85d70906363424885c11566026c1e980c506663d6407c80632bae3662062c03308da110a04dc6550c161834036809b06663d6432a81590906363432b860d0bae03e47ae823b01163d6a04dc6550cae1824305801100da3ea40ac84831b1a183430485d701f22f2c11d8fb7011706cc6cc406d8b860562031c0511c32088411f8fae80a3014400282491f3d016e7d48e21000a3f0a01dcf911c2600147c64033807600ca025c343000101060e180c9254500fe02083ca807700ec730823b1cd900ee124800520bd00ce8329071047e39da00ed021204608ec81240118c0e0a6c00e80630066004408b8e1c802300cc0318011003a0a14303846b00760b2c163901e807700442368285052e11ac174811f14f900ce031803f00220074142829b0c1a092c03680331c1a383c73190ab011500ce0368063003a183432a8657022e00ec0198f650b860554074403380c6007408b803b00b600fc036824b1cc600cc3ec81a12152018c008801d050a092c0458f770b86012a045c5d70bb24904063862b067a4394000406d80c600fc008801d050a183432b806d000a045c7ae8f6f056e50642358fc080db0044031803f003a0a1414d860d049638347078e630fb242a4032846b1c3d018e008808b00da018c236801d050a18347698ed5056e5064285408b88da181c771406d807e0044236801d050a0a6c30686070496379c6f28def1cc61f64441846b018a37c2031c01108da0a6c6f18657011a00fc002801108da007414b829b0c0e1954771902d00122cd4362804b0b863baa01fc01108da0074305803f089200fc008801d050a183430586071f4a3d647b582b7283211ac7d3403380664f2453b403f8536182c70a403b803a195436282fa802300ec30580111f3d00ee305829b0022385432b82490076182c008821f003a19540ac82b300b200aa01dc655006b060c3038609249d004632b803f047e0a147b68657007e08fc00e860700223ed44a187e9110e03147d9401180c600fc01a8657047e0074306824b08e600ec3f387eb21d61e4c00885c30116398c0368eec8117018c01f80350cae08fc00e860704963be4036c04b03424c62008c063007e00d432b823f003a183430386090caa092c0368189011641e477c8ffb26324f8c91481a11d860044799408b9cc63d6a036cfff1cc641ea01dc4730c0e182432a803b249e060a01dc063007e195c11f801d0caa092c2e1808b00da00ec31588551da20714025408b8ea21dba036cefb022e0baa031c657007e08fc002801d050a0a6c30686070bb2092c08290151ff2398c3ec90a9128641bc031907508e63bdc0639241067a18ac8a6907280c7195c01f8005047e0a1480a801d0c1a3fe412586070536041473187d92152250c83787dd10fe0adc2f986c50cf2173423988551ded00fe14d803f1c2d012e32a8657009500fe32b823b007e018c14d82851c1d00fe01f829b0c1a1f64706801d0536181c32a86570be6092c731929f1ce637740e580110097155c2aa811f0765004602584910906166c22980e309860042031c24b0cae0a6c00e823b007e182c85491b9067a18b4920806d2346446c04d806309ce022c2aa85530b3603846f884670985038623284c2811756c46f6403f803a0a1414d860d0c0e182432b824b01c200fc04581511cda39047408a771cba450c3ec8df32152468c2398e8281c337fc6fd8df91c0201b40208a771cba1f646ef90a9234611cc701408b8116038204dc62d00da42a488d91b92346490403184e7295e026c2398e751d0a07141a68e0a813737b46fa81c5069a026a070c4bb007e0074142829b0c1a181c1258e2d1c7639a49148337056e1f648548883018a39ac2398deb2482173c44940c58d7219a416486290d29022e25d803f003a0a1414d860d0be6) (ReplayFast.packedGroup 6 0x1b42358efd20fe4b443f5879313d603947624023844e028c06c81bf200209ac01180bf094e0b6a011c0d9037e400408d8ec508da01b40858efd030a3cd44f580232101028e03680a1825a03340628160813f01ec06b918308c601b42b9812d019a44e2042c429120901c66b685e9181d012e319802a809302fc06b8c48808f0d240d7403f807e3c52022c62f005500fe788823d1e1d0016042800504da089c7d0403b9fa238941368fac8073050401c4005800a021201cc46d21e20662002cfbd000a3e8a01bc0f7044e09447d7402d8dd2198c0168299005100b637485d70cc60a5c14c81d900da13a2012c097033e0a5c2d740038006009405680a100da04741ed9253006d000e001802500da031408f80ad01ca0254077400380d2009400180ad0cb618cc7cf8025015a000c32d863300aa03ec31780c5027e06ec143829b05260a64005824b005a00047888f6d1f1e0d0c25b8d3e805b40f480a90531ff23cc48379073253a42ac4eb4025804a012406280d900e201d404f951b001615a404b80b701a500960248039005a03140d080ed0146011408181d3007600947958f291e5a03cc1338f2e804b139c0128f8d05a23e42012c03f0a224134829802520a900fe7c980f30b5e049201dc0c5005a03b402281d30146002c023804909ce068401f91df0a2203cc0a3814f009600ec21a929d0fbe21447de84b704c900ee19882d104d244443ef880d1ede00ec000404b829e3e8c7d0841b00963daa0a7cf151e26099c7874147828e3c8479382671e49051e7ac8f5f05a23d72079c63300d200aa01fc02d008a040c0518047009200e406280f31f3e00fc7fc8f23004b12dc60d80250cc500fe0228f11018a047c02480390146010c00580f3100e3e7c3028f6d1f5e3a6412784b7253a2d3c52b87e101a220c401f40f3805a028c062810c81db047c02880b280730364062811f017e129c22a845b1ce200e4059404981b2031408f804908aa49da024c0c5023e012401680ed084a042a076c425299902de33185190c62036405b845c806f03b407984a7018a036401b808100b904fe0158055081900ee1a18376802700ec009406380c6004a008c011002504ee9278012826704ec009412f83ea004a093c127002504960d68012823b05b40094117830e004a088d3430025042e0978012820b06a400940a7814e004a018c0310025040e4ec80128203586c00940fb902a004a079c3bf002503b6852801281d3577c00940e3a666004a070d341002503769a7801281b7459c00940d98b32004a06bc5bb0025035629d8012819b151c00940c78a8a004a062c541002503062cd8012817f160400940bd8a96004a05bc76d002502d62ce8012815f1dac00940a98b3e004a04dc4970025025e2e280128117170c009407b8b7a004a03cc585002501de2c1801280db120c009406b842a0492034c48f002501867c88f3f09da3e3a028c489002500ae33180030cb500a60288e191f5e08fc7d04015914a003c91e401385d6004c35980150052033200ac02b0027005405782ad002606240ac83150222025c03b83af103a1f0ca2b826f2a7e030403c403d811a048a009c111002500e60dd80bc8057009405a401382161dbc01580d502b2062401c8245002a0b7418a881b213e004c05a40398072005401580d5012e05640c4827b027a09ba01cc0d5012e0624057801505ba20743e1955f288e00e2009c069059a036a005c0130a82062c005956128ca1604030400b8016004c0c5848f00b600f42c28060807b004c0c58541090600f41bc81d501a50186231850e8017004c01e800b014215041bc941b0b42062c9c182e7020500f6009854100c2062c01e81d7164a506a01ec0130a8201840c5802d03a2123c192854109061ddc01e848f02a629bc1838ab280c31244009c0610a7e004a030c18b0026129cab082230e560ed202dc66306f2000c02d40138566004a02dc0550266196a02cc3790059015633180030cc9004e015801301aa0ab201ecf7f1c2200147bd403b8ed616142cf807a80670e4c30f81ec805f000c33140278e6206040004025804a123c249802b02ca121405f40258dae1214249848f00561ba437180250d6603640728ea11d3e3a7430e85f5004e03341bc80771d29009e334802b063a0b1434a888510fa19e402a8676804b124c0178025063a124c247802b005e0094035848b016e1214013812c804b00bc249848f090a04b40f3848b004a065c019807901f6124c015874b091603cc02c8ed71d0e165c371828b20b204fa019c48b092600942429364804b124c247802b090a04b4245808d025a00ac0198df7004a03646eb402f8926123c015848509161a9c01d831b005e00f4249848f0056121409680330916478ca8880d91d1100ee249848f005612140968033012e122c04680b71bee009401d8dd680b3023428e40539e863d1c11e8f4080530354014403b81a209ba014c029056600ac00a8101056600ec01580af002a025c1ca815b049900eea9681f0802702bc02981f10072035c029803b029e058c9cf82450a4a004a029c6b3019a00543a5802b02ca014c03b8147012e0e9440e87c328ae0c2a029d4bd0077005404b802b0e960a7c03b80af0072557c3e1816527e500d6228805322c2567a019c0ed012d00761248247047638447c0923f1ef5))) (q (q (ReplayFast.packedGroup 6 0x74400a824b0052036401693450a32027c49594dd06a900b600a824b000601a4016910d125500b600a80290496477c028800a8053000c00a8245005224ac0168f39013209ac7028e1709da3862016c051114d00a600a824b013d00560018069002a07440368051005a1ddc002804b005100b6028806d000607440608069005d005600181a1019a02f400a8017011601b4712812f014200967e882511f75005e3af806d00f2050a00ac0c5048a02f4012800300d2022c00a866300b600ac02a804b0c6a000401c8009821e0a5c14680370012005a00ac00300be00b4453803b03be00540bc803706f20d6201bcd490ec634ca012c0c1000601a4012875f00a2009c01b805f08d61d6a01bc0c1004a1d7c028806d00d2009c01b80cd014d00de00181d1024e00148b08776804b03040018069004207440368051004a00be0ae802f005200dc9a2923d01320912017c0510182118c025916100090096a6e877700c6001409f9104804302f403481a1011601b471280271fa209441368fbb01423eb200acc530ec631a2001c051000500261a283431e75000e00483e30006030403a86392316020c08f806d114e0054000875d048a01a40848181032a0c54024401580b20d7a004c0690012015408f800d00290026006811f0012005628c812904890026004800d00da047c099838107b643b41ee82e1048a3ce4006811f05c2091404c8615019e0304a57805903a60184040833304d2017404e8c46801b022c004c05100da047c0608015005e008406680850012010c0224009823e030400690cd004a00840e680090e62011c11b82410165011e1ac87308013047c03480c1001a433400a80250042033404281cd005e091404181af040e0024000804f28aa0d7c0244045812a00d2017c025018202940108069019a01ec07e402180f2025a00ac02524020034034811f219a091402a805b125e00e4094400d823e005403b80bf00d20034012824500f600842358129005e01440514021801a011400a807b00d200840e9805126c6543c03a8566802b01a40068015016a025c06d950b0eb603340348209004211ac05880df035e013c1d18106802b0054070402f886218c4017865e802b01a40068209004a033405e866300ce44042f38191225202f403481a1009e011c00a406780d20034010835d00d2003405e86630412008401294a705fe0984a6f803980720912022c0a903f10036012800c804f015402294a8804b0314001811107c604d2006c0ad001a0de409c800d00d202b402d802506f2074c06993d7247604ea006c025048a02b40348027016a025c05f8077120a019c006918b01a5019ea54846b0251009e1228083004d00961228083004a54b48d680278e62009c0b98001033a3fc4036809a804b073412280ad01060094036846b02ea462ca548001004e05cc024c19d1fe2026a012c02526ea02b40248069039a033403394af2252037c0d78321009e0e8c0048a9a80cf02b402480cd00d2019c0588347009d019e0e6827f06b100960568049019a01a40128191225206bc10380090642013a012c1cd048a020c0348001001e081c004802504fe0d7c0334049848a01a402a8045125e016ca54804902e6009a033c5e3004e019c28e85950b2e369a033cc1f00ce30aa058c06d0109028e48280d2813f01a40288662813734f438b8d90812300dc70d8fbd04923ec203fc0a92b9a02c40fb801b23b501ce1b88b8480df0e4c257406594962aac2178a86809f3dec7c0823d1ef900767be801d1efd012601280008073009c0008009004900d674b8e99047a3a72016cf471e8209b4702402592023cf200fc11f0489003e29c8f4e800f003c70e80071f6609447e44007801e04543058007003e0304036821309ea04b200fc0c1000e003c70e80392596047c01690ed0416021c05f8025003e29bc2668cae805b001c0078e1d00724b2c08f809b0056198c016803503b20a4400f8a6f02323e0a003c60b01ae01ec02481a1018a0334097809b08a200ac0038572809346dc06b860b012201b409780870346012406a80c908ce22aa01cd2cb1d3d00d601a820a802b2cd40048ab2801f003c07980151c39008e03d807f013e02dc0d08038802b09b47e4400f80da003c011811f08c611b40328073002a126c074811b0eee021c83e8ec71e6e3c0c844811309722aaa00ac07321da11b423588a702c2005403780ef009d01960348023009641a2027d0071e06421c80e90891e6e01948559228801f008c72f8e7d0c1601b41ec83dd017e003caea88a48047008c72f804f1d0201b4039c1850182118c884404f814639cc08f864300e63f4c23492031c1201b48768e3108c603b4453816100de45841228e0104ba013a076c06d08c6480c24d877702fd01ce377806d0c8643b471880ed096602fcaeb806f00e63804077c0c108c64582076d0ed1c62028c73987771c0212e419b807300d209c469540a38146141c07692cf03460282076c0a309f6045a051c64300da229c71f90ed259e0584718806f1c0202fc26784bf018211dc74085731bde48a423a87d9044a39fa011cfa50146008c0368161017e12fc05bc0c105b5008e011850700da4b3c0d140a39f4a008c051846300da126c3bb84f481470304231806d02c2458427a4023844e190c051811f0046229c12f901708da) (ReplayFast.packedGroup 5 0x54b4122800300222e745c78b85057a02bc5e3401180d2047c9c982452a5a433c1a380112a5a34cc00981371ad9004600783f129d1000e034811f27260914a968001219e0d1c69e81371b220634008801d00fa0244001810c802f01a400780c100da0144867812d011a005c6c68d57003633ca00bc069001e0304028806d025a0234867801717862e745bb801b803620843d4812101d607ea00dc3e1001d005e08f8069001e02341a38ff0801f047c54d8069023e003c103806d154e2acc51b80ab14dd003e08f800f155601b45538a37003604143388a7d009a29ba007c051023e008455b800f00d2047c0108ab700da12cc057810514fa0e441a3812d01ba005c87d80ff025628da010c069023e2acc537876300da2a9c0558a36802301a4008401f81aa08a200dc0af012500660348c66801b00040804007823e039404a80071b1a2f0c66293b30f8e1ea400680c700363662006c08d01ea048a003c11f012a0144046801900a200340038c8506e2328200dc1a1029a0b02006c11f012a02340068019995e2eb418682bf02963472006c08d0a3e001c5b2857f02923212003c11f0a3e0234266844101ca1acc33a830d000e177c9f3801b007a1e943d387c30fde20fc04493b30196112c0dc81b7041a0f0c07c8145176603545dc800d01ce05bc05283f5045e2e3c5a38057003202e45bb401b861a00f43d287c3276601cc5ce40079d6e001c49789ee802f00042a940158ebe0382007c00101b9003600d8017003e034c0458001001e01a408f805f035e010400a805302de4334006401b801e01a408f8346802f003c034811f02d10056034811f0175000e00184e2801f034c02f811f0002013c007807f008600d40368094801f047c8d780df00020104029818f0002047c0d2803f02be467a006c1df184d0026ac08d6d09ba303a001c1c100050006045806d0012000403c80bd001a0334061802300bd002603c80bd019a01a4015808b00da03f2000c11f017a003c034800d0002009c3af8020800302f4007806900aa000406280bd019a003c034804b00da021c015863500aa016c331800d032a00e40458008801f02f400b800f018a047c03d80cd00d2006c05b8015000200940028194804b031406680bd002e229c03d8361002a02da00dc46b01ae022c3ad40178116003405e805f002e00947124017817a033400b400f818a047c122808b001a02f4066952d235a479c398846d0002003c00b805e801b070c00640158a12006c9ad4005800601a400a824b000a033405e82710cc6386c0478a9b146e0c440324005802a092c00181d703a200a497992ef00a20012014c00303ae)) (q (ReplayFast.packedGroup 3 0x1a4007811f00da001409680031b1a2eb460b8d5720ba206c40e909f0f8656dca9182451b06038c00f800a800b0304007811f00d2000c0368001012e00246c68c171aae001482e816b1036427caa3800b815e3642004c069023e01440368001000600340058d6b000a05ac06e80088017047c034800f28ae1f043e387c3213e1fc440e80110016091400994e92b160e14613827717c5004e007806905da0c54187833f184e00641c981aa8023003c03480f5001e515c3e1881d29d2562c1c78c02801b01a408f800100062f0c5ce8b47000a05ac06e8bc70b2e00cc5b24003823e01a403690cf068e014400b9393001a) (q (ReplayFast.packedGroup 2 0x10b441080510f52133401e400b801e0024a4a8069001e047c0368003000a04b4004800b1ad6303c06888ad0f4a1f3c0cd8ce5020a35b403895012a8e51fc1228d3302d61c4402880312ada0234078806b07060a0a005c069001e04c4a2b87c3103a002c6138bef027a0414037400b80d2003c07a958a8013) (ReplayFast.packedGroup 1 0x700da000409680050005001e03c8015000500160078069000d000e03c8069001e01b40018005025a00240058bc3173a2d1c18a8393170a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30511 : (runProg 6 (evenMask 217) (s30511,get4 s30511 0) p30511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h80 h94 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7547,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4711 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z5254,Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6759,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3816,Z7824,(R u65 Z130 65)⟩,⟨Z1022,(R (R Z4827 u90 90) u96 96),Z1022,Z1022⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5438 u86 86) u90 90),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u126 Z2768 126),Z6875,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z340,(R Z4156 u78 78),Z340,Z340⟩,⟨Z1211,(R Z4990 u90 90),Z1211,Z1211⟩,⟨Z2220,(R (R Z5578 u60 60) u124 124),Z2220,Z2220⟩,⟨(R (R Z2968 u60 60) u62 62),Z7157,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z541,Z4382,Z541,Z541⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5122 u78 78) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2356 109),Z5797,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R (R Z7428 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7633,(R u65 Z28 65)⟩,⟨(R Z932 u86 86),(R (R Z4748 u60 60) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u104 Z1855 104),Z5302,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2578 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z181,Z3861,Z181,Z181⟩,⟨Z1038,(R (R Z4865 u60 60) u124 124),Z1038,Z1038⟩,⟨(R u104 Z2082 104),(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2820,(R (R Z6942 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4212 u96 96),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R Z1251 u86 86) u96 96),Z5028,(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,⟨Z2243,(R Z5638 u90 90),Z2243,Z2243⟩,⟨Z3038,Z7205,Z3038,Z3038⟩⟩,⟨⟨Z565,(R (R (R Z4459 u60 60) u90 90) u124 124),Z565,Z565⟩,⟨(R u29 Z1569 29),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5856,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3384,(R (R Z7446 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7655,(R u1 Z45 1)⟩,⟨Z979,(R Z4771 u90 90),Z979,Z979⟩,⟨Z1924,(R Z5342 u90 90),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6815,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4006 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1119 u30 30),(R (R Z4908 u78 78) u90 90),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2165,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2165,Z2165⟩,⟨Z2851,Z6996,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z447 65),(R Z4262 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R Z5064 u78 78),Z1368,Z1368⟩,⟨Z2275,Z5698,Z2275,Z2275⟩,⟨(R u126 (R u94 Z3199 94) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4544 u60 60) u96 96) u124 124),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2475 104),(R (R Z6299 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3451,(R (R Z7470 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7740,(R u1 Z92 1)⟩,⟨Z1000,(R (R Z4800 u86 86) u90 90),Z1000,Z1000⟩,⟨Z1975,Z5408,Z1975,Z1975⟩,⟨(R Z2678 u124 124),Z6845,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4110 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,Z4943,Z1193,Z1193⟩,⟨Z2186,(R Z5537 u96 96),Z2186,Z2186⟩,⟨Z2881,(R (R Z7076 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4328 u86 86) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z5097 u78 78) u86 86),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u45 Z2304 45),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3272,(R (R Z7406 u16 16) u80 80),Z3272,Z3272⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1763,(R Z5218 u86 86),Z1763,Z1763⟩,⟨(R u113 Z2512 113),Z6732,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7489,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z7567,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4726 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R Z5262 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6774,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z148,Z3823,Z7834,Z148⟩,⟨Z1026,(R Z4837 u90 90),Z1026,Z1026⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5443 u86 86) u96 96),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2783 u86 86),(R (R Z6902 u16 16) u80 80),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4174 u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1215,Z5001,Z1215,Z1215⟩,⟨Z2229,(R Z5593 u90 90),Z2229,Z2229⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7189 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨(R u29 Z1476 29),(R (R Z5127 u78 78) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5808 u60 60) u124 124),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3339,(R (R Z7432 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7638,(R u65 Z32 65)⟩,⟨Z953,(R (R Z4755 u78 78) u90 90),Z953,Z953⟩,⟨Z1859,Z5309,Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6794,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u29 Z1044 29),Z4885,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),(R Z5474 u86 86),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2827 103),Z6948,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u104 Z383 104),Z4220,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1309,Z5043,Z1309,Z1309⟩,⟨Z2249,(R Z5646 u90 90),Z2249,Z2249⟩,⟨Z3044,Z7238,Z3044,Z3044⟩⟩,⟨⟨Z573,(R (R Z4502 u60 60) u124 124),Z573,Z573⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z5160 u78 78),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5863 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3395,(R (R Z7450 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7670,(R u65 Z65 65)⟩,⟨Z988,Z4780,Z988,Z988⟩,⟨(R Z1946 u40 40),Z5357,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2650 u60 60),Z6822,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z247,(R (R Z4038 u60 60) u124 124),Z247,Z247⟩,⟨Z1155,(R Z4915 u78 78),Z1155,Z1155⟩,⟨Z2173,(R (R Z5510 u90 90) u96 96),Z2173,Z2173⟩,⟨(R Z2864 u40 40),Z7028,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z466,Z4275,Z466,Z466⟩,⟨Z1375,(R Z5072 u78 78),Z1375,Z1375⟩,⟨Z2283,(R (R Z5706 u60 60) u124 124),Z2283,Z2283⟩,⟨Z3216,(R (R Z7302 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z606,Z4576,Z606,Z606⟩,⟨Z1736,(R Z5193 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,(R (R Z7474 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,Z7754,(R u1 Z102 1)⟩,⟨Z1004,(R Z4804 u86 86),Z1004,Z1004⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5416 u60 60) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u49 Z2682 49),Z6851,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4124 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1199 u95 95),(R Z4954 u86 86),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2191,Z5542,Z2191,Z2191⟩,⟨(R u104 Z2885 104),(R (R Z7080 u16 16) u80 80),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4350 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1416,(R (R Z5104 u78 78) u96 96),Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R Z5746 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 Z3292 126),(R (R Z7412 u16 16) u80 80),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z741,(R (R Z4663 u60 60) u124 124),Z741,Z741⟩,⟨(R Z1788 u39 39),Z5226,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z6736,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7581,(R u65 Z20 65)⟩,⟨Z901,Z4735,Z901,Z901⟩,⟨Z1847,(R Z5267 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z162,Z3830,Z162,Z162⟩,⟨Z1030,Z4848,Z1030,Z1030⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5450 u86 86),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2808 u39 39),(R (R Z6933 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z353,(R (R (R Z4180 u60 60) u78 78) u124 124),Z353,Z353⟩,⟨Z1219,(R Z5007 u96 96),Z1219,Z1219⟩,⟨Z2235,(R (R Z5603 u90 90) u96 96),Z2235,Z2235⟩,⟨Z2999,(R (R Z7193 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z555,(R (R Z4412 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1555 29),(R Z5137 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,(R (R Z7437 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7646,(R u1 Z37 1)⟩,⟨Z959,(R Z4761 u78 78),Z959,Z959⟩,⟨(R u104 Z1863 104),(R (R Z5316 u86 86) u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨Z1101,(R (R Z4895 u60 60) u124 124),Z1101,Z1101⟩,⟨Z2133,(R Z5480 u86 86),Z2133,Z2133⟩,⟨Z2835,Z6971,Z2835,Z2835⟩⟩,⟨⟨Z391,Z4234,Z391,Z391⟩,⟨Z1321,(R (R Z5048 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2257,(R Z5658 u96 96),Z2257,Z2257⟩,⟨(R Z3048 u124 124),Z7258,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z580,(R Z4516 u96 96),Z580,Z580⟩,⟨Z1659,(R Z5174 u78 78),Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u40 40),Z5981,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3417,(R (R Z7455 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,Z7693,(R u65 Z69 65)⟩,⟨Z992,Z4785,Z992,Z992⟩,⟨(R u104 Z1951 104),(R Z5369 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2654 u60 60),Z6826,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z262,Z4048,Z262,Z262⟩,⟨Z1165,(R Z4920 u78 78),Z1165,Z1165⟩,⟨Z2177,(R Z5521 u96 96),Z2177,Z2177⟩,⟨Z2873,Z7059,Z2873,Z2873⟩⟩,⟨⟨Z476,(R (R Z4302 u60 60) u124 124),Z476,Z476⟩,⟨Z1383,(R Z5084 u78 78),Z1383,Z1383⟩,⟨(R Z2291 u124 124),(R Z5716 u96 96),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3242,Z7333,Z3242,Z3242⟩⟩,⟨⟨(R Z613 u80 80),Z4588,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1753,(R (R Z5205 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2497 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3463,(R (R Z7478 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7779,(R u65 Z116 65)⟩,⟨Z1008,(R Z4812 u86 86),Z1008,Z1008⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5426 u86 86),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2734,Z6863,Z2734,Z2734⟩⟩,⟨⟨Z305,(R (R Z4138 u78 78) u90 90),Z305,Z305⟩,⟨Z1203,(R Z4962 u86 86),Z1203,Z1203⟩,⟨Z2205,Z5554,Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z7108,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z522,(R (R (R Z4358 u60 60) u86 86) u124 124),Z522,Z522⟩,⟨Z1425,(R Z5109 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z5760,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R (R Z7417 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z750,(R (R Z4682 u60 60) u124 124),Z750,Z750⟩,⟨(R u103 Z1798 103),(R (R Z5236 u90 90) u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),Z6744,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7614,(R u65 Z24 65)⟩,⟨Z907,Z4739,Z907,Z907⟩,⟨(R u104 Z1851 104),Z5284,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2558 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z166,Z3852,Z166,Z166⟩,⟨Z1034,(R Z4855 u96 96),Z1034,Z1034⟩,⟨(R u104 Z2072 104),(R (R Z5457 u86 86) u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2812 u39 39),(R (R Z6937 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z365,Z4198,Z365,Z365⟩,⟨Z1233,Z5017,Z1233,Z1233⟩,⟨Z2239,(R Z5620 u90 90),Z2239,Z2239⟩,⟨(R Z3020 u60 60),(R (R Z7198 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z560,(R Z4434 u90 90),Z560,Z560⟩,⟨(R u29 Z1565 29),(R (R Z5143 u78 78) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,(R (R Z7441 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7650,(R u1 Z41 1)⟩,⟨Z968,(R Z4767 u78 78),Z968,Z968⟩,⟨(R Z1894 u39 39),(R Z5323 u86 86),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2613 113),Z6806,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z193,Z3984,Z193,Z193⟩,⟨Z1111,(R Z4904 u78 78),Z1111,Z1111⟩,⟨Z2152,(R Z5495 u86 86),Z2152,Z2152⟩,⟨Z2844,Z6982,Z2844,Z2844⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4244 u60 60) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1328 u30 30),(R (R Z5055 u60 60) u124 124),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2267 u60 60),Z5675,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7293 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4538 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6043 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3428,(R (R Z7459 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7714,Z88⟩,⟨Z996,Z4794,Z996,Z996⟩,⟨(R u104 Z1963 104),(R (R Z5379 u60 60) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2673,Z6839,Z2673,Z2673⟩⟩,⟨⟨Z267,(R Z4078 u96 96),Z267,Z267⟩,⟨Z1170,Z4932,Z1170,Z1170⟩,⟨Z2182,Z5531,Z2182,Z2182⟩,⟨Z2877,(R (R Z7071 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z483,(R (R Z4317 u86 86) u90 90),Z483,Z483⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z5090 u78 78) u86 86),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u45 Z2297 45),(R Z5724 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3260 u95 95) u125 125),(R (R Z7401 u16 16) u80 80),(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4610 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1759,(R (R Z5211 u86 86) u96 96),Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z6719,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R (R Z7485 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,Z7788,(R u65 Z126 65)⟩,⟨Z1018,Z4821,Z1018,Z1018⟩,⟨(R u103 Z2019 103),(R (R (R Z5432 u86 86) u90 90) u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2756 u62 62),Z6867,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z329,(R (R Z4146 u78 78) u96 96),Z329,Z329⟩,⟨Z1207,(R (R Z4976 u60 60) u124 124),Z1207,Z1207⟩,⟨Z2212,Z5571,Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z7140,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,(R Z4368 u86 86),Z531,Z531⟩,⟨Z1447,(R Z5114 u78 78),Z1447,Z1447⟩,⟨(R u45 Z2331 45),Z5778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R (R Z7423 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R (R Z4698 u60 60) u124 124),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1820,(R Z5243 u90 90),Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6750,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,Z7532,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7548,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4712 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R (R Z5255 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6760,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z141,Z3818,Z7826,Z141⟩,⟨Z1023,(R Z4831 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5439 u86 86) u90 90),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u126 Z2771 126),Z6878,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4162 u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1212,Z4993,Z1212,Z1212⟩,⟨Z2222,Z5580,Z2222,Z2222⟩,⟨(R (R Z2969 u60 60) u62 62),Z7158,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z543,Z4386,Z543,Z543⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R Z5123 u78 78) u90 90),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,(R (R Z7429 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z7634,(R u65 Z29 65)⟩,⟨(R Z933 u90 90),Z4750,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u104 Z1856 104),(R (R Z5304 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2579 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1039,Z4869,Z1039,Z1039⟩,⟨Z2083,(R (R Z5463 u86 86) u96 96),Z2083,Z2083⟩,⟨(R u103 Z2821 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4214,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1252 u96 96),Z5037,(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2244,(R (R (R Z5640 u60 60) u90 90) u124 124),Z2244,Z2244⟩,⟨Z3041,Z7206,Z3041,Z3041⟩⟩,⟨⟨Z567,(R (R (R Z4460 u60 60) u90 90) u124 124),Z567,Z567⟩,⟨Z1624,(R Z5156 u78 78),Z1624,Z1624⟩,⟨(R u109 Z2420 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,(R (R Z7447 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7659,(R u65 Z62 65)⟩,⟨Z983,Z4772,Z983,Z983⟩,⟨Z1931,(R Z5347 u90 90),Z1931,Z1931⟩,⟨Z2628,Z6817,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1121 u30 30),(R Z4909 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2166,(R Z5502 u86 86),Z2166,Z2166⟩,⟨Z2853,Z7004,Z2853,Z2853⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4266,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1369,(R Z5066 u78 78),Z1369,Z1369⟩,⟨Z2277,(R (R Z5699 u60 60) u124 124),Z2277,Z2277⟩,⟨(R u126 (R u94 Z3200 94) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R u94 Z3200 94) 126),(R u126 (R u94 Z3200 94) 126)⟩⟩,⟨⟨Z600,(R Z4550 u96 96),Z600,Z600⟩,⟨Z1712,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1712,Z1712⟩,⟨(R u104 Z2478 104),(R (R Z6301 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3452,(R (R Z7471 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z7748,(R u1 Z99 1)⟩,⟨Z1001,(R Z4801 u86 86),Z1001,Z1001⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5409 u60 60) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2679 u124 124),Z6847,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4111 u60 60) u124 124),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z4949 u60 60) u124 124),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2187,(R Z5538 u96 96),Z2187,Z2187⟩,⟨(R u104 Z2882 104),(R (R Z7077 u16 16) u80 80),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4332 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1413,(R (R Z5098 u78 78) u86 86),Z1413,Z1413⟩,⟨(R u45 Z2305 45),(R Z5742 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3273,(R (R Z7409 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4652,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1765,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,Z7490,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3582,Z7568,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4727 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,(R Z5263 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2551 113),Z6775,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z158,Z3824,Z158,Z158⟩,⟨Z1027,Z4844,Z1027,Z1027⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5445 u86 86),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2787,Z6907,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z345 103),(R Z4176 u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1216,(R Z5002 u96 96),Z1216,Z1216⟩,⟨Z2230,(R (R (R Z5595 u60 60) u90 90) u124 124),Z2230,Z2230⟩,⟨(R u126 Z2978 126),(R (R Z7190 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z548,Z4406,Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z5129 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5810,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3351,(R (R Z7433 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7642,(R u65 Z34 65)⟩,⟨Z954,(R Z4756 u78 78),Z954,Z954⟩,⟨Z1860,(R (R Z5311 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6795,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1096,(R (R Z4886 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u109 Z2116 109),(R Z5475 u86 86),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z6950,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z385,Z4226,Z385,Z385⟩,⟨Z1310,(R (R Z5044 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2251,(R (R (R Z5647 u60 60) u90 90) u124 124),Z2251,Z2251⟩,⟨Z3045,Z7239,Z3045,Z3045⟩⟩,⟨⟨Z574,(R (R Z4503 u60 60) u124 124),Z574,Z574⟩,⟨(R (R Z1630 u16 16) u30 30),(R Z5161 u78 78),(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R u109 Z2424 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3399,(R (R Z7451 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7671,(R u65 Z66 65)⟩,⟨Z989,(R (R Z4781 u60 60) u124 124),Z989,Z989⟩,⟨(R Z1947 u40 40),Z5358,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2651,Z6823,Z2651,Z2651⟩⟩,⟨⟨Z249,(R (R Z4039 u60 60) u124 124),Z249,Z249⟩,⟨Z1158,(R Z4916 u78 78),Z1158,Z1158⟩,⟨Z2174,(R Z5511 u90 90),Z2174,Z2174⟩,⟨Z2867,(R (R Z7038 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z471,Z4278,Z471,Z471⟩,⟨Z1376,(R (R Z5073 u78 78) u86 86),Z1376,Z1376⟩,⟨Z2286,(R Z5710 u96 96),Z2286,Z2286⟩,⟨Z3233,(R (R Z7304 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨Z607,(R (R Z4578 u60 60) u124 124),Z607,Z607⟩,⟨Z1737,(R Z5197 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2493 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,(R (R Z7475 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,Z7776,(R u1 Z103 1)⟩,⟨Z1005,(R Z4808 u86 86),Z1005,Z1005⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5418 u86 86) u90 90),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2708 113),Z6852,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,(R Z4126 u78 78),Z300,Z300⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R Z4955 u86 86) u96 96),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2197,(R (R Z5548 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u104 Z2886 104),(R (R Z7081 u16 16) u80 80),(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z512,(R Z4352 u86 86),Z512,Z512⟩,⟨Z1418,(R Z5105 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 Z3293 126),(R (R Z7413 u16 16) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4664 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1789,Z5230,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6739,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z7501,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7582,(R u65 Z21 65)⟩,⟨Z904,(R Z4736 u86 86),Z904,Z904⟩,⟨Z1848,(R (R Z5274 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z163,Z3841,Z163,Z163⟩,⟨Z1031,(R Z4850 u96 96),Z1031,Z1031⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R (R Z5451 u60 60) u86 86) u124 124),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2809,(R (R Z6934 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z354,(R Z4186 u78 78),Z354,Z354⟩,⟨Z1220,(R Z5008 u96 96),Z1220,Z1220⟩,⟨Z2236,(R (R (R (R Z5605 u60 60) u90 90) u96 96) u124 124),Z2236,Z2236⟩,⟨Z3011,(R (R Z7195 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z556,Z4418,Z556,Z556⟩,⟨(R u29 Z1556 29),(R (R Z5139 u78 78) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R (R Z7438 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7647,(R u1 Z38 1)⟩,⟨Z960,(R Z4763 u78 78),Z960,Z960⟩,⟨Z1864,(R Z5318 u86 86),Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z6802,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z190,(R Z3915 u86 86),Z190,Z190⟩,⟨Z1102,(R (R Z4898 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2136,(R Z5490 u86 86),Z2136,Z2136⟩,⟨Z2840,Z6973,Z2840,Z2840⟩⟩,⟨⟨(R u104 Z392 104),Z4238,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1322,Z5050,Z1322,Z1322⟩,⟨Z2260,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2260,Z2260⟩,⟨(R Z3049 u124 124),Z7260,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z581,(R Z4518 u96 96),Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2458 u16 16),Z5983,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3422,(R (R Z7456 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7698,(R u65 Z70 65)⟩,⟨Z993,(R Z4788 u96 96),Z993,Z993⟩,⟨(R u104 Z1954 104),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2661,Z6827,Z2661,Z2661⟩⟩,⟨⟨Z263,(R Z4050 u78 78),Z263,Z263⟩,⟨Z1166,(R Z4922 u86 86),Z1166,Z1166⟩,⟨Z2178,Z5527,Z2178,Z2178⟩,⟨(R u104 Z2874 104),(R (R Z7068 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z477,(R (R Z4303 u60 60) u124 124),Z477,Z477⟩,⟨Z1394,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1394,Z1394⟩,⟨(R Z2292 u124 124),(R Z5718 u96 96),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3245,(R (R Z7398 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R Z614 u80 80),Z4602,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1755,(R Z5208 u86 86),Z1755,Z1755⟩,⟨(R u49 Z2502 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,(R (R Z7481 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,Z7780,(R u65 Z117 65)⟩,⟨Z1009,Z4814,Z1009,Z1009⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5427 u86 86),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2744,Z6864,Z2744,Z2744⟩⟩,⟨⟨Z308,(R (R Z4140 u78 78) u90 90),Z308,Z308⟩,⟨Z1204,(R (R (R Z4963 u60 60) u86 86) u124 124),Z1204,Z1204⟩,⟨Z2209,(R (R Z5556 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2916,Z7111,Z2916,Z2916⟩⟩,⟨⟨Z524,(R (R (R Z4359 u60 60) u86 86) u124 124),Z524,Z524⟩,⟨Z1427,(R Z5110 u78 78),Z1427,Z1427⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5768,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3318,(R (R Z7419 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z768,(R (R Z4683 u60 60) u124 124),Z768,Z768⟩,⟨(R u103 Z1809 103),(R Z5237 u90 90),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6745,Z2522,Z2522⟩,⟨Z3534,Z7515,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7617,(R u65 Z25 65)⟩,⟨Z908,(R Z4740 u96 96),Z908,Z908⟩,⟨Z1852,(R (R Z5295 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2575,(R (R Z6787 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z167,Z3854,Z167,Z167⟩,⟨Z1035,(R (R (R Z4856 u60 60) u96 96) u124 124),Z1035,Z1035⟩,⟨(R u104 Z2074 104),(R (R Z5458 u86 86) u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2813 u39 39),(R (R Z6939 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4202 u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1234,(R (R Z5018 u60 60) u124 124),Z1234,Z1234⟩,⟨Z2240,(R Z5621 u90 90),Z2240,Z2240⟩,⟨(R Z3021 u60 60),(R (R Z7199 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z561,(R Z4450 u90 90),Z561,Z561⟩,⟨(R u29 Z1566 29),(R (R Z5144 u78 78) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5849,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,(R (R Z7442 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7651,(R u1 Z42 1)⟩,⟨Z969,Z4768,Z969,Z969⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5324 u60 60) u86 86) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,(R Z3990 u86 86),Z194,Z194⟩,⟨Z1114,(R Z4905 u78 78),Z1114,Z1114⟩,⟨Z2156,(R (R (R Z5496 u60 60) u86 86) u124 124),Z2156,Z2156⟩,⟨Z2845,Z6983,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1330 u30 30),(R (R Z5058 u78 78) u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2269,Z5676,Z2269,Z2269⟩,⟨(R u126 Z3195 126),(R (R Z7294 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z593,(R Z4540 u96 96),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2466 104),Z6055,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3430,(R (R Z7460 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7734,(R u1 Z89 1)⟩,⟨Z997,Z4795,Z997,Z997⟩,⟨(R u104 Z1965 104),Z5381,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2675 u124 124),Z6841,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z268,Z4086,Z268,Z268⟩,⟨Z1172,(R (R Z4934 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2183,(R Z5533 u96 96),Z2183,Z2183⟩,⟨(R u104 Z2878 104),(R (R Z7072 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z489,(R (R Z4318 u86 86) u90 90),Z489,Z489⟩,⟨(R (R Z1408 u89 89) u95 95),(R (R (R Z5091 u78 78) u86 86) u96 96),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u45 Z2299 45),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3261 u95 95) u125 125),(R (R Z7402 u16 16) u80 80),(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4611 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1760,(R Z5212 u86 86),Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z6720,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R (R Z7486 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7790,(R u65 Z127 65)⟩,⟨Z1019,Z4822,Z1019,Z1019⟩,⟨(R u103 Z2021 103),(R (R Z5433 u86 86) u90 90),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2757,Z6868,Z2757,Z2757⟩⟩,⟨⟨Z334,(R (R Z4148 u78 78) u96 96),Z334,Z334⟩,⟨Z1208,(R Z4982 u90 90),Z1208,Z1208⟩,⟨Z2217,Z5572,Z2217,Z2217⟩,⟨(R (R Z2942 u89 89) u125 125),Z7143,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z534,Z4374,Z534,Z534⟩,⟨(R (R Z1460 u90 90) u96 96),(R (R (R Z5116 u78 78) u90 90) u96 96),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u45 Z2333 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,(R (R Z7424 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R (R Z4699 u60 60) u124 124),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1821,(R (R (R Z5244 u60 60) u90 90) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6751,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,Z7534,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7551,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4718,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,(R Z5259 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2532 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z146,Z3820,Z7829,Z146⟩,⟨Z1024,(R Z4834 u90 90),Z1024,Z1024⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R (R (R Z5440 u60 60) u86 86) u90 90) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u126 Z2774 126),Z6879,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4164 u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1213,Z4997,Z1213,Z1213⟩,⟨Z2223,(R (R Z5581 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z2970 u60 60),(R (R Z7173 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z544,Z4394,Z544,Z544⟩,⟨(R u29 Z1474 29),(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5804 u60 60) u124 124),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3335,(R (R Z7430 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7636,(R u65 Z30 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4751 u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u104 Z1857 104),Z5306,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2586 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨Z1040,Z4871,Z1040,Z1040⟩,⟨(R u45 Z2084 45),(R Z5469 u86 86),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,(R (R Z6944 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨(R (R Z1253 u86 86) u96 96),Z5038,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2246,(R Z5643 u90 90),Z2246,Z2246⟩,⟨Z3042,Z7208,Z3042,Z3042⟩⟩,⟨⟨Z568,(R Z4470 u96 96),Z568,Z568⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5158 u78 78),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u109 Z2421 109),Z5859,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R (R Z7448 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,Z7668,(R u65 Z63 65)⟩,⟨Z985,(R Z4773 u96 96),Z985,Z985⟩,⟨Z1941,(R Z5348 u90 90),Z1941,Z1941⟩,⟨Z2647,Z6819,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z4910 u78 78) u96 96),Z1148,Z1148⟩,⟨Z2170,(R (R (R Z5503 u60 60) u86 86) u124 124),Z2170,Z2170⟩,⟨Z2855,Z7017,Z2855,Z2855⟩⟩,⟨⟨Z459,(R Z4270 u96 96),Z459,Z459⟩,⟨Z1370,(R Z5069 u78 78),Z1370,Z1370⟩,⟨Z2279,Z5701,Z2279,Z2279⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z601,(R Z4551 u96 96),Z601,Z601⟩,⟨Z1723,(R Z5189 u78 78),Z1723,Z1723⟩,⟨(R Z2484 u80 80),(R (R Z6303 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3454,(R (R Z7472 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z7751,(R u1 Z100 1)⟩,⟨Z1002,(R (R Z4802 u86 86) u96 96),Z1002,Z1002⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5411,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2680 u124 124),Z6849,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4112 u60 60) u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1196 u85 85) u95 95),(R Z4952 u86 86),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2188,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2188,Z2188⟩,⟨(R u104 Z2883 104),(R (R Z7078 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4334 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1414,(R (R (R (R Z5099 u60 60) u78 78) u86 86) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z5743 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3274,(R (R Z7410 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4656,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1774,(R Z5221 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6734,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7571,(R u1 Z18 1)⟩,⟨Z883,(R (R Z4728 u60 60) u124 124),Z883,Z883⟩,⟨(R u104 Z1845 104),(R Z5264 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2552 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z159,Z3825,Z159,Z159⟩,⟨Z1028,Z4845,Z1028,Z1028⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5448 u86 86),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2789,(R (R Z6917 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1217,(R Z5003 u96 96),Z1217,Z1217⟩,⟨Z2231,(R Z5597 u90 90),Z2231,Z2231⟩,⟨(R u126 Z2989 126),(R (R Z7191 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z550,(R (R Z4410 u60 60) u124 124),Z550,Z550⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z5133 u78 78),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u45 Z2383 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R (R Z7434 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7643,Z35⟩,⟨Z957,(R (R Z4757 u78 78) u96 96),Z957,Z957⟩,⟨(R u104 Z1861 104),(R Z5313 u86 86),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2591 49),Z6797,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,⟨Z1098,Z4888,Z1098,Z1098⟩,⟨(R u109 Z2121 109),(R Z5476 u86 86),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6952,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u104 Z386 104),Z4228,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1315,Z5046,Z1315,Z1315⟩,⟨Z2253,(R (R (R Z5651 u60 60) u90 90) u124 124),Z2253,Z2253⟩,⟨(R Z3046 u124 124),Z7241,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z575,(R (R Z4504 u60 60) u124 124),Z575,Z575⟩,⟨(R Z1631 u16 16),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2435,(R (R Z5870 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3412,(R (R Z7452 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,Z7688,(R u65 Z67 65)⟩,⟨Z990,Z4783,Z990,Z990⟩,⟨(R Z1948 u40 40),(R (R Z5360 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2652 u60 60),Z6824,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z255,(R (R Z4040 u60 60) u124 124),Z255,Z255⟩,⟨Z1160,(R Z4917 u78 78),Z1160,Z1160⟩,⟨Z2175,(R Z5516 u90 90),Z2175,Z2175⟩,⟨(R u104 Z2869 104),(R (R Z7053 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z472,Z4294,Z472,Z472⟩,⟨Z1380,(R (R Z5077 u78 78) u96 96),Z1380,Z1380⟩,⟨(R Z2289 u124 124),(R Z5713 u96 96),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3234,(R (R Z7305 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z611,(R (R Z4579 u60 60) u124 124),Z611,Z611⟩,⟨Z1749,Z5199,Z1749,Z1749⟩,⟨(R u49 Z2495 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R (R Z7476 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,Z7777,(R u1 Z104 1)⟩,⟨Z1006,(R Z4809 u86 86),Z1006,Z1006⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5420 u86 86) u96 96),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z302,(R (R Z4130 u78 78) u86 86),Z302,Z302⟩,⟨Z1201,(R Z4959 u86 86),Z1201,Z1201⟩,⟨Z2198,Z5550,Z2198,Z2198⟩,⟨Z2893,Z7086,Z2893,Z2893⟩⟩,⟨⟨Z518,(R Z4354 u86 86),Z518,Z518⟩,⟨Z1419,(R Z5106 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3298,(R (R Z7414 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨(R Z747 u16 16),Z4672,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1791 u39 39),Z5231,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),Z6741,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z7503,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7598,(R u65 Z22 65)⟩,⟨Z905,Z4737,Z905,Z905⟩,⟨(R u104 Z1849 104),Z5281,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2556 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z164,Z3843,Z164,Z164⟩,⟨Z1032,(R Z4852 u96 96),Z1032,Z1032⟩,⟨(R u104 Z2069 104),(R Z5453 u86 86),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2810 u39 39),(R (R Z6935 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z356,(R Z4188 u78 78),Z356,Z356⟩,⟨Z1221,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1221,Z1221⟩,⟨Z2237,(R Z5612 u90 90),Z2237,Z2237⟩,⟨Z3012,(R (R Z7196 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z557,(R (R Z4426 u90 90) u96 96),Z557,Z557⟩,⟨(R u29 Z1557 29),(R (R Z5141 u78 78) u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,(R (R Z7439 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7648,(R u1 Z39 1)⟩,⟨Z962,(R Z4764 u78 78),Z962,Z962⟩,⟨Z1868,(R Z5321 u86 86),Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z6803,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z191,(R (R Z3962 u60 60) u124 124),Z191,Z191⟩,⟨Z1107,Z4900,Z1107,Z1107⟩,⟨Z2150,(R (R (R Z5491 u60 60) u86 86) u124 124),Z2150,Z2150⟩,⟨Z2841,Z6975,Z2841,Z2841⟩⟩,⟨⟨(R u104 Z395 104),Z4240,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1323,(R (R Z5051 u60 60) u124 124),Z1323,Z1323⟩,⟨(R Z2265 u60 60),Z5668,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3050 u124 124),Z7273,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z585,(R Z4520 u96 96),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u40 40),Z5995,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3424,(R (R Z7457 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7699,(R u65 Z71 65)⟩,⟨Z994,Z4789,Z994,Z994⟩,⟨(R u104 Z1961 104),Z5376,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2667,Z6828,Z2667,Z2667⟩⟩,⟨⟨Z264,Z4054,Z264,Z264⟩,⟨Z1167,(R Z4926 u96 96),Z1167,Z1167⟩,⟨Z2179,Z5528,Z2179,Z2179⟩,⟨Z2875,(R (R Z7069 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z478,(R Z4313 u86 86),Z478,Z478⟩,⟨Z1395,(R (R Z5088 u78 78) u86 86),Z1395,Z1395⟩,⟨(R Z2293 u124 124),(R Z5720 u96 96),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3258 u125 125),(R (R Z7399 u16 16) u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z615,Z4604,Z615,Z615⟩,⟨Z1756,(R (R Z5209 u86 86) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6491,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (R Z7482 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,Z7781,(R u65 Z118 65)⟩,⟨Z1016,(R Z4815 u96 96),Z1016,Z1016⟩,⟨(R u103 Z2015 103),(R (R (R Z5428 u60 60) u86 86) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2750,Z6865,Z2750,Z2750⟩⟩,⟨⟨Z317,(R Z4142 u78 78),Z317,Z317⟩,⟨Z1205,(R Z4965 u86 86),Z1205,Z1205⟩,⟨Z2210,Z5568,Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z7121,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,(R (R (R Z4360 u60 60) u86 86) u124 124),Z525,Z525⟩,⟨Z1430,(R Z5111 u78 78),Z1430,Z1430⟩,⟨Z2329,Z5770,Z2329,Z2329⟩,⟨Z3319,(R (R Z7421 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R (R Z4684 u60 60) u124 124),(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨Z1815,(R Z5238 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6746,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,Z7516,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7618,(R u65 Z26 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4744,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1853,Z5299,Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z175,Z3856,Z175,Z175⟩,⟨Z1036,(R Z4858 u96 96),Z1036,Z1036⟩,⟨(R u104 Z2075 104),(R (R Z5459 u86 86) u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2815,(R (R Z6940 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4206,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1248 u86 86) u96 96),Z5023,(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2241,(R (R (R Z5622 u60 60) u90 90) u124 124),Z2241,Z2241⟩,⟨Z3025,(R (R Z7200 u16 16) u80 80),Z3025,Z3025⟩⟩,⟨⟨Z562,(R Z4454 u90 90),Z562,Z562⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5145 u60 60) u78 78) u96 96) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3378,(R (R Z7443 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7653,(R u1 Z43 1)⟩,⟨Z970,(R Z4769 u86 86),Z970,Z970⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5329 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2615 113),Z6811,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3994,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u30 30),(R (R Z4906 u78 78) u86 86),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2157,(R Z5498 u86 86),Z2157,Z2157⟩,⟨Z2847,Z6985,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5060 u78 78) u90 90),Z1360,Z1360⟩,⟨Z2270,(R (R Z5677 u60 60) u124 124),Z2270,Z2270⟩,⟨(R u126 (R u94 Z3197 94) 126),(R (R Z7295 u16 16) u80 80),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨Z594,(R (R (R Z4542 u60 60) u96 96) u124 124),Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5183 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2472 104),(R (R Z6111 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3433,(R (R Z7468 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z7735,(R u1 Z90 1)⟩,⟨Z998,(R (R Z4796 u60 60) u124 124),Z998,Z998⟩,⟨(R u104 Z1966 104),(R (R Z5405 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2676 u124 124),Z6842,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z270,Z4102,Z270,Z270⟩,⟨Z1180,Z4936,Z1180,Z1180⟩,⟨Z2184,(R Z5535 u96 96),Z2184,Z2184⟩,⟨Z2879,(R (R Z7073 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z500,(R Z4322 u86 86),Z500,Z500⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z5093 u78 78) u86 86),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u45 Z2300 45),(R Z5737 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z7404 u16 16) u80 80),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4612 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1761,(R Z5213 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2510 113),Z6726,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R (R Z7487 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,Z7818,(R u65 Z128 65)⟩,⟨Z1020,(R (R Z4823 u60 60) u124 124),Z1020,Z1020⟩,⟨(R u103 Z2022 103),(R (R Z5434 u86 86) u90 90),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2759 u62 62),Z6869,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4152 u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1209,(R Z4986 u90 90),Z1209,Z1209⟩,⟨Z2218,(R (R Z5574 u60 60) u124 124),Z2218,Z2218⟩,⟨Z2946,Z7153,Z2946,Z2946⟩⟩,⟨⟨Z536,(R Z4378 u96 96),Z536,Z536⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R Z5118 u78 78) u90 90),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R (R Z7425 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z4700 u60 60) u124 124),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1822,Z5249,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6752,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,Z7536,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,Z7552,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z5261 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6767,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z147,Z3821,Z7833,Z147⟩,⟨Z1025,(R (R (R Z4835 u60 60) u90 90) u124 124),Z1025,Z1025⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5442 u86 86) u90 90),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u126 Z2777 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z343,(R Z4170 u78 78),Z343,Z343⟩,⟨Z1214,(R (R Z4999 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2224,(R (R Z5585 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z2971 u62 62),(R (R Z7188 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z545,Z4398,Z545,Z545⟩,⟨(R u29 Z1475 29),(R (R Z5126 u78 78) u90 90),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),Z5806,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R (R Z7431 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7637,(R u65 Z31 65)⟩,⟨Z936,(R Z4754 u78 78),Z936,Z936⟩,⟨Z1858,(R (R Z5307 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z6793,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z1041,(R (R Z4873 u60 60) u124 124),Z1041,Z1041⟩,⟨(R u109 Z2110 109),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),(R (R Z6945 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z382,Z4218,Z382,Z382⟩,⟨(R u29 Z1255 29),(R (R Z5039 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2247,(R (R (R Z5644 u60 60) u90 90) u124 124),Z2247,Z2247⟩,⟨Z3043,Z7209,Z3043,Z3043⟩⟩,⟨⟨Z569,Z4494,Z569,Z569⟩,⟨(R Z1628 u30 30),(R Z5159 u78 78),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5861 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3394,(R (R Z7449 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7669,(R u65 Z64 65)⟩,⟨Z986,Z4775,Z986,Z986⟩,⟨Z1943,(R (R (R Z5349 u60 60) u90 90) u124 124),Z1943,Z1943⟩,⟨(R Z2649 u60 60),Z6820,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4034,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1154,(R Z4914 u78 78),Z1154,Z1154⟩,⟨Z2171,(R (R (R Z5507 u60 60) u86 86) u124 124),Z2171,Z2171⟩,⟨Z2858,Z7022,Z2858,Z2858⟩⟩,⟨⟨Z465,Z4274,Z465,Z465⟩,⟨Z1374,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1374,Z1374⟩,⟨Z2281,(R (R Z5702 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3211,(R (R Z7301 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z605,(R Z4552 u96 96),Z605,Z605⟩,⟨Z1735,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R (R Z6305 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R (R Z7473 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z7753,(R u1 Z101 1)⟩,⟨Z1003,(R Z4803 u86 86),Z1003,Z1003⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5412 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2681,Z6850,Z2681,Z2681⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4122 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R Z4953 u86 86) u90 90),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2189,(R Z5541 u96 96),Z2189,Z2189⟩,⟨Z2884,(R (R Z7079 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4341 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1415,(R (R Z5101 u78 78) u86 86),Z1415,Z1415⟩,⟨(R u109 Z2313 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3284,(R (R Z7411 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨Z724,(R (R Z4662 u60 60) u124 124),Z724,Z724⟩,⟨(R Z1787 u39 39),(R Z5224 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z6735,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z7496,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7572,(R u65 Z19 65)⟩,⟨Z894,(R Z4733 u78 78),Z894,Z894⟩,⟨Z1846,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2553 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z1029,(R (R Z4846 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5449 u86 86),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2796,(R (R Z6932 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z347,(R (R (R Z4179 u60 60) u78 78) u124 124),Z347,Z347⟩,⟨Z1218,(R Z5005 u96 96),Z1218,Z1218⟩,⟨Z2232,(R (R Z5599 u90 90) u96 96),Z2232,Z2232⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z551,(R (R Z4411 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1554 29),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5813,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3353,(R (R Z7435 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7645,(R u1 Z36 1)⟩,⟨Z958,(R Z4758 u78 78),Z958,Z958⟩,⟨(R u104 Z1862 104),(R (R Z5314 u86 86) u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2602 113),Z6799,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨Z1099,(R (R Z4891 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u109 Z2122 109),(R (R (R Z5478 u60 60) u86 86) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),Z6954,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u104 Z389 104),Z4230,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1316,Z5047,Z1316,Z1316⟩,⟨Z2255,(R Z5654 u96 96),Z2255,Z2255⟩,⟨(R Z3047 u124 124),Z7242,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z579,Z4510,Z579,Z579⟩,⟨(R (R Z1632 u16 16) u30 30),(R Z5173 u78 78),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨(R Z2456 u40 40),(R (R Z5971 u16 16) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3413,(R (R Z7454 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,Z7690,(R u65 Z68 65)⟩,⟨Z991,(R Z4784 u86 86),Z991,Z991⟩,⟨(R Z1950 u40 40),(R Z5368 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2653 u60 60),Z6825,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z261,Z4046,Z261,Z261⟩,⟨Z1161,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1161,Z1161⟩,⟨Z2176,(R (R (R Z5518 u60 60) u90 90) u124 124),Z2176,Z2176⟩,⟨(R u104 Z2872 104),Z7058,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z475,Z4298,Z475,Z475⟩,⟨Z1382,(R Z5081 u78 78),Z1382,Z1382⟩,⟨Z2290,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2290,Z2290⟩,⟨Z3235,(R (R Z7306 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4580 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1750,Z5203,Z1750,Z1750⟩,⟨(R u49 Z2496 49),(R (R Z6323 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,(R (R Z7477 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7778,(R u65 Z115 65)⟩,⟨Z1007,(R (R (R Z4810 u60 60) u86 86) u124 124),Z1007,Z1007⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5422 u86 86),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R Z2731 u85 85) u125 125),Z6855,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z303,(R Z4134 u78 78),Z303,Z303⟩,⟨Z1202,(R Z4960 u86 86),Z1202,Z1202⟩,⟨Z2199,Z5553,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z7100,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,(R (R (R Z4357 u60 60) u86 86) u124 124),Z519,Z519⟩,⟨Z1424,(R Z5108 u78 78),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3315 u96 96) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z5232 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z6743,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,Z7505,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7613,(R u65 Z23 65)⟩,⟨Z906,(R Z4738 u90 90),Z906,Z906⟩,⟨(R u104 Z1850 104),(R (R Z5282 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2557 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z165,Z3847,Z165,Z165⟩,⟨Z1033,(R Z4854 u96 96),Z1033,Z1033⟩,⟨(R u104 Z2070 104),(R (R Z5455 u86 86) u96 96),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2811 u39 39),(R (R Z6936 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z359,(R Z4194 u86 86),Z359,Z359⟩,⟨Z1224,(R Z5011 u96 96),Z1224,Z1224⟩,⟨Z2238,(R (R (R Z5614 u60 60) u90 90) u124 124),Z2238,Z2238⟩,⟨Z3018,(R (R Z7197 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z559,(R Z4429 u90 90),Z559,Z559⟩,⟨(R u29 Z1564 29),(R (R Z5142 u78 78) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z5846,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3372,(R (R Z7440 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7649,(R u1 Z40 1)⟩,⟨Z967,(R (R (R Z4765 u60 60) u78 78) u124 124),Z967,Z967⟩,⟨Z1871,(R Z5322 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6805,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z192,Z3982,Z192,Z192⟩,⟨Z1108,(R (R Z4902 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2151,(R Z5493 u86 86),Z2151,Z2151⟩,⟨Z2842,Z6977,Z2842,Z2842⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4243 u60 60) u124 124),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1327,Z5053,Z1327,Z1327⟩,⟨(R Z2266 u60 60),(R (R Z5669 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7278,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4534 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5178 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6041 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3427,(R (R Z7458 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z7713,Z87⟩,⟨Z995,Z4792,Z995,Z995⟩,⟨(R u104 Z1962 104),Z5378,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2670,Z6832,Z2670,Z2670⟩⟩,⟨⟨Z265,(R Z4062 u86 86),Z265,Z265⟩,⟨Z1169,Z4931,Z1169,Z1169⟩,⟨Z2180,(R (R Z5529 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u104 Z2876 104),(R (R Z7070 u16 16) u80 80),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z481,(R Z4314 u86 86),Z481,Z481⟩,⟨Z1406,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1406,Z1406⟩,⟨(R Z2294 u124 124),(R (R (R Z5722 u60 60) u96 96) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3259 u95 95) u125 125),(R (R Z7400 u16 16) u80 80),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R Z616 u80 80),Z4608,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1758,(R Z5210 u86 86),Z1758,Z1758⟩,⟨(R u113 Z2506 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R (R Z7484 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z7786,(R u65 Z125 65)⟩,⟨Z1017,Z4817,Z1017,Z1017⟩,⟨(R u103 Z2016 103),(R Z5430 u86 86),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2755 u62 62),Z6866,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4144 u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1206,(R Z4968 u96 96),Z1206,Z1206⟩,⟨Z2211,(R (R Z5569 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z7138,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,(R Z4366 u86 86),Z530,Z530⟩,⟨(R Z1437 u60 60),(R (R (R Z5112 u60 60) u78 78) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2330 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R (R Z7422 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4692,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1818,(R Z5242 u90 90),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3538,Z7517,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7623,(R u65 Z27 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4747,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1854,(R (R Z5300 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2577 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z176,Z3857,Z176,Z176⟩,⟨Z1037,Z4861,Z1037,Z1037⟩,⟨(R u104 Z2076 104),(R (R Z5460 u86 86) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2818,(R (R Z6941 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4210 u96 96),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R Z1249 u86 86) u96 96),(R (R Z5026 u60 60) u124 124),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨Z2242,(R Z5633 u90 90),Z2242,Z2242⟩,⟨Z3037,(R (R Z7201 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z563,(R (R (R Z4458 u60 60) u90 90) u124 124),Z563,Z563⟩,⟨(R u29 Z1568 29),(R (R Z5147 u78 78) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,(R (R Z7444 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7654,(R u1 Z44 1)⟩,⟨Z971,Z4770,Z971,Z971⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5335,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4002,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1117 u30 30),(R Z4907 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2164,(R Z5499 u86 86),Z2164,Z2164⟩,⟨Z2849,Z6987,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z441 65),(R Z4254 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R (R Z5062 u78 78) u96 96),Z1362,Z1362⟩,⟨Z2272,(R (R Z5690 u60 60) u124 124),Z2272,Z2272⟩,⟨(R u126 Z3198 126),(R (R Z7296 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z595,(R (R (R Z4543 u60 60) u96 96) u124 124),Z595,Z595⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2473,(R (R Z6295 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3434,(R (R Z7469 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7738,(R u1 Z91 1)⟩,⟨Z999,(R Z4799 u86 86),Z999,Z999⟩,⟨Z1969,Z5407,Z1969,Z1969⟩,⟨Z2677,Z6843,Z2677,Z2677⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4106,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1181,Z4942,Z1181,Z1181⟩,⟨Z2185,(R Z5536 u96 96),Z2185,Z2185⟩,⟨(R u104 Z2880 104),(R (R Z7075 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4326 u86 86) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1410 u89 89),(R (R Z5096 u78 78) u86 86),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u45 Z2303 45),(R Z5739 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3264,(R (R Z7405 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4618,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1762,(R Z5217 u86 86),Z1762,Z1762⟩,⟨(R u113 Z2511 113),Z6731,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R (R Z7488 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7823,(R u65 Z129 65)⟩,⟨Z1021,Z4825,Z1021,Z1021⟩,⟨(R u103 Z2029 103),(R (R Z5436 u86 86) u90 90),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 Z2762 126),Z6874,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4154 u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1210,(R (R (R Z4988 u60 60) u90 90) u124 124),Z1210,Z1210⟩,⟨Z2219,Z5577,Z2219,Z2219⟩,⟨Z2956,Z7154,Z2956,Z2956⟩⟩,⟨⟨Z539,(R Z4380 u96 96),Z539,Z539⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R Z5120 u78 78) u90 90),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,(R (R Z7427 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z830,(R (R Z4710 u60 60) u124 124),Z830,Z830⟩,⟨Z1826,Z5253,Z1826,Z1826⟩,⟨(R u49 Z2529 49),Z6755,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,Z7538,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30511 ok30511)
