import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s33427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896633) (lf 8707800042780114944038) (lf 57349)) (node (lf 1286173) (lf 900809545872900120) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 7379562406379015110684) (lf 499755) (lf 499755)) (node (lf 15101239449) (lf 936856482887630916) (lf 15101239449) (lf 15101239449))) (node (node (lf 11208417415) (lf 17248952513) (lf 11208417415) (lf 11208417415)) (node (lf 3288637449) (lf 864786796906020910) (lf 3288637449) (lf 3288637449)) (node (lf 614467) (lf 123158724870216) (lf 614467) (lf 614467)) (node (lf 827459) (lf 7231952413996934955016) (lf 827459) (lf 827459))) (node (node (lf 9961448974183116652550) (lf 3522869) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 6641530507245635469328) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 9371864829330008408128) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 7305586274501646270484) (lf 16175145191) (lf 16175145191))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 123155503644696) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 828747553519894548) (lf 15101206733) (lf 15101206733)) (node (lf 111225898279994892218925104) (lf 8707610890496253411364) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1204359) (lf 1908921) (lf 9445777897618454413360) (lf 1204359)) (node (lf 4362280977) (lf 900827138327379996) (lf 4362280977) (lf 4362280977)) (node (lf 4362575925) (lf 9372026939125384740892) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1098992668690514000) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 3178761) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 954870336271843392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 139653010145376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 9445669789237164769288) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695688721) (lf 117657408552976) (lf 62125695688721) (lf 62125695688721)) (node (lf 100344827939109294114897932) (lf 698140414741495816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177963) (lf 9445525680646158417940) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822230218758660702340) (lf 3277173) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 9371756720948718764056) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1071941933532561430) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 7674674287159932289060) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630618117) (lf 115457138711704186634616894) (lf 8560226106682844512324) (lf 4630618117)) (node (lf 3557072901) (lf 13087801408) (lf 3557072901) (lf 3557072901)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 5534689829625983565832) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3162391) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1008918473160097859) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453701) (lf 8855446056262632734764) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 9445471633052583362572) (lf 15638241477) (lf 15638241477))) (node (node (lf 5436219409) (lf 3457357) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 7084369458605781860368) (lf 132503030849681) (lf 132503030849681)) (node (lf 14966988999) (lf 698136016963354636) (lf 14966988999) (lf 14966988999)) (node (lf 140203907735783) (lf 6493992586751244533782) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 819738705199775878) (lf 3441023) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135801968320663) (lf 8855401009271242670104) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 792724804284579878) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 8707755005684329529380) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543577607) (lf 2105599) (lf 9445795942803289505896) (lf 1543577607)) (node (lf 819750800901554310) (lf 16107724912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8657575993) (lf 109963377180726) (lf 8657575993) (lf 8657575993)) (node (lf 1843423) (lf 8559964864919107715080) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3326247) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 1144037461594194016) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012103) (lf 7527172400960118521908) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 6125057700878335901710) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248239752) (lf 3359067) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 7084252369413516525592) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1098963530625744908) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202605) (lf 7674728322658879438870) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410057) (lf 900809545336029200) (lf 3825410057) (lf 3825410057)) (node (lf 3825639449) (lf 7084324429206577840156) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 1044931880975925296) (lf 16577650887) (lf 16577650887)) (node (lf 13798732086116386258998) (lf 9445795905419894161444) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 90119) (lf 2023657) (lf 9445795906519405789222) (lf 90119)) (node (lf 121506572181645) (lf 1143997876691820568) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 8855301932278463594524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101141145) (lf 1107993270875504708) (lf 15101141145) (lf 15101141145))) (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 7046733833) (lf 819754099167117364) (lf 7046733833) (lf 7046733833)) (node (lf 1663171) (lf 117661435084876) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 8781478916191355863048) (lf 876611) (lf 876611))) (node (node (lf 96216999387275) (lf 3211577) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 7822122127965194256400) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388921869) (lf 9371909865326282195008) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461640) (lf 6493992585651732906004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 7527046284777389129752) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948553) (lf 1044920335634071572) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107185) (lf 6789194542823244169252) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335435) (lf 17248985325) (lf 7674728341350577111096) (lf 1335435)) (node (lf 1297071878934036496) (lf 1008895937198424092) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1071984265065775208) (lf 1827027) (lf 1827027))) (node (node (lf 900799099506311300) (lf 3326217) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 1080969474624847936) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027664485213765386246) (lf 7822230229749414133804) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 6051171644292049518604) (lf 1990819) (lf 1990819))) (node (node (lf 3288473615) (lf 3227973) (lf 3288473615) (lf 3288473615)) (node (lf 35737416605713) (lf 7379472327789397770256) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 828747552714588168) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 8560117993903508357140) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830433718291) (lf 3228023) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 9371765728147973521432) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 792723704772952100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8892402629997261095088) (lf 9076626836764408348708) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 10000343173) (lf 1153061708850118878) (lf 9076861041537218084932) (lf 10000343173)) (node (lf 810742502000967812) (lf 13423370312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 131953073193006) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 7231790284410349322248) (lf 1843421) (lf 1843421))) (node (node (lf 42334217707533) (lf 3375389) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 963886874261880899) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 6789194529629104635916) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015049) (lf 3244369) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 8265006115321614434320) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040730767) (lf 738667312957390860) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735727) (lf 7674584207470803320854) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386017198214) (lf 3211649) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076626847213796245654) (lf 95667980976156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416725) (lf 891803996086911014) (lf 16443416725) (lf 16443416725)) (node (lf 2007283) (lf 8560226089090658467876) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2617368583) (lf 17249067249) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 783720904101576748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 131953610063926) (lf 141300197744825) (lf 141300197744825)) (node (lf 2089183) (lf 7674584199774221926408) (lf 2089183) (lf 2089183))) (node (node (lf 112711552868493) (lf 3391789) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957880799342247591950) (lf 5756068777307456864272) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 8265060178308352278580) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 7305649321597894688782) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 8264843990133075312664) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 747682759824424974) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 8707800033984021921814) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094462601) (lf 1008885487811190800) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 9371720694350722990108) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1107982275759226928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 8560081975002093977638) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 286739) (lf 2105589) (lf 7674674293757002055728) (lf 286739)) (node (lf 990895282651873420) (lf 774708756574732316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 8265060165114212745244) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1044943972181000219) (lf 761931) (lf 761931))) (node (node (lf 4899086345) (lf 3260675) (lf 4899086345) (lf 4899086345)) (node (lf 7046897673) (lf 1008905283517022260) (lf 7046897673) (lf 7046897673)) (node (lf 97926090784102505085681668) (lf 117661971955796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349))) (node (node (lf 11745239183) (lf 3473723) (lf 11745239183) (lf 11745239183)) (node (lf 3288719405) (lf 94567664025616) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 9371954905720602493000) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7674584206371291693076) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 3309935) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 8855220865286147522584) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948497) (lf 738675561106538518) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363537) (lf 8560081973902582349860) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 7158066364012550996100) (lf 140753864851676) (lf 9445624779629170049080) (lf 7158066364012550996100)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 117659287601196) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 1071986464089030764) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3260685) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1144021520621748288) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 8265006130714777223212) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175837705) (lf 3211591) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583834161) (lf 8855211853688846254096) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132676) (lf 891797947497889800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 7674728321559367811092) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 3342711) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957927) (lf 8265006119719660945432) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879364) (lf 882795697320525860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913395) (lf 8560172045895129923620) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 1148553160883421374) (lf 9076861042636729712710) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 14227767363) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 109963242962996) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 8781316786604770230280) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3490077) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1080980466318344259) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7674728317161321299980) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3424597) (lf 114908697043081) (lf 114908697043081)) (node (lf 8855301943827497320592) (lf 8265060158517142978576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845455) (lf 882782497342185484) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 9076536757075279380502) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 10939924496) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 109961632350236) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 1071947981182058534) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007253) (lf 9076734923155465437220) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4765048839) (lf 141304358772929) (lf 4765048839) (lf 4765048839)) (node (lf 7046750245) (lf 900827139401121836) (lf 7046750245) (lf 7046750245)) (node (lf 869299194305118384) (lf 116561118134336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8657838161) (lf 6789149491433807593480) (lf 8657838161) (lf 8657838161))) (node (node (lf 112711552966797) (lf 3359023) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524510351) (lf 7084234350616960499728) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 7527136373262611120182) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9002749776382260445198) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 95667712540696) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 891797947900542990) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084186161) (lf 9445777883324803252246) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268876937) (lf 734172511369134104) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 7379508363183486566428) (lf 12416639129) (lf 12416639129)) (node (lf 15101255881) (lf 936849887965347896) (lf 15101255881) (lf 15101255881)) (node (lf 17114783927) (lf 7231952430489609371686) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204357) (lf 2007225) (lf 9445615768031868780592) (lf 1204357)) (node (lf 6509797401) (lf 810737553593761820) (lf 6509797401) (lf 6509797401)) (node (lf 1466539) (lf 8265105201110486532124) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1153030364848504859) (lf 680011) (lf 680011))) (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 1008906383028650038) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 7674737322161552801800) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3375425) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 105562780467216) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 9372026971011221946454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 8560036929110215540756) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 7822230218754297856024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579089) (lf 882790749182656534) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 9076590807967389319204) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483101701) (lf 134156258083004) (lf 9076861034940148318264) (lf 2483101701)) (node (lf 1400995) (lf 13087703092) (lf 1400995) (lf 1400995)) (node (lf 1548469) (lf 98967723868206) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 6493884492663606050824) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3244303) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 1080973874818842696) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 8265060173910305767468) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3342663) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 7084360451406527102992) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854107422429315212) (lf 1071941932593037320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 8560226080294565445652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 7896107267041817853976) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 1062939682415673380) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880275) (lf 9076680879959936892964) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 70927023611969) (lf 8781713142954398154832) (lf 13221798021)) (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 6789077433839769534472) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787531) (lf 3326245) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 1144031961552699459) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 7822284277342989189172) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 9445777877827245113356) (lf 7047274535) (lf 7047274535))) (node (node (lf 936828446616682632) (lf 3359063) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691421747) (lf 8855446040869469945872) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159822) (lf 936833944040112140) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718383) (lf 7231952421693516349462) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759301641) (lf 783715955024183312) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 123155772080156) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672278) (lf 828759098861748272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 9003056033251550101540) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355786375) (lf 17248952545) (lf 13355786375) (lf 13355786375)) (node (lf 3825524745) (lf 963864884029186092) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231119024) (lf 139650862661696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305041) (lf 6789194527430081380360) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046286980976582794) (lf 3391797) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015240155279) (lf 8855121781696298680336) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012041) (lf 9371864823832450269238) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266164902) (lf 9076861011850404134926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3260771) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 109961363914776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226405969936) (lf 698140415546802196) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 7231871364596804927524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 237595) (lf 774708756306296856) (lf 237595) (lf 237595)) (node (lf 12953526425) (lf 9371756723147742019612) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 891820483057057819) (lf 14430052505) (lf 14430052505)) (node (lf 140204310192311) (lf 9445561719338782097446) (lf 140204310192311) (lf 140204310192311)))))) (node (node (node (node (node (lf 90117) (lf 17249001705) (lf 9445669805729839185958) (lf 90117)) (node (lf 1946329101) (lf 918841536568459288) (lf 1946329101) (lf 1946329101)) (node (lf 516147) (lf 7527136358968959959068) (lf 516147) (lf 516147)) (node (lf 1745097) (lf 1044942876092203076) (lf 1745097) (lf 1745097))) (node (node (lf 13355901063) (lf 17248821441) (lf 13355901063) (lf 13355901063)) (node (lf 7046832165) (lf 878307492130979886) (lf 7046832165) (lf 7046832165)) (node (lf 680003) (lf 131954818023496) (lf 680003) (lf 680003)) (node (lf 942183) (lf 7305739390291907379208) (lf 942183) (lf 942183))) (node (node (lf 1215980696489771014) (lf 3359031) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 7010555477762724118670) (lf 6715317483540607893520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 8265096213702441074752) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 7674521155976508391444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321931657363) (lf 3342697) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740181) (lf 131951596797976) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948557) (lf 882790749048438804) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 9002758795676143108132) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1335431) (lf 1153056760913526968) (lf 9076861030542101807152) (lf 1335431)) (node (lf 6509764625) (lf 918841536836894748) (lf 6509764625) (lf 6509764625)) (node (lf 4362575917) (lf 95669054717996) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1107999867945271376) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3211529) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 963875879145463872) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 139654083887216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315))) (node (node (lf 1140973577) (lf 3547567) (lf 1140973577) (lf 1140973577)) (node (lf 4362477613) (lf 123154966773776) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082829) (lf 738675560167014408) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873069) (lf 7231952420594004721684) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957683957892) (lf 3309941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 1107970730551590934) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 8560118002699601379364) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630683653) (lf 115457138711704186097745982) (lf 8707800059272789360708) (lf 4630683653)) (node (lf 6778429477) (lf 13422362659) (lf 6778429477) (lf 6778429477)) (node (lf 4362592311) (lf 116559910174766) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 6051198663690790535176) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888523) (lf 3211543) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577765) (lf 1080976071694614604) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 9371954890327439704108) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 6789149493632830849036) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 3490125) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 7527091316375616405520) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730823) (lf 698139315498287116) (lf 16040730823) (lf 16040730823)) (node (lf 16175194343) (lf 6789140491931134230550) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 3473791) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 9371909843336049639448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803989) (lf 792724802137096230) (lf 14832803989) (lf 14832803989)) (node (lf 1675403390463279188) (lf 9002902910864219226148) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 2617319431) (lf 17249067249) (lf 9076870070726705397868) (lf 2617319431)) (node (lf 1035927981531652258) (lf 17046986878) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8657575985) (lf 112162400469046) (lf 8657575985) (lf 8657575985)) (node (lf 17114603743) (lf 6125057697579801018376) (lf 17114603743) (lf 17114603743))) (node (node (lf 112709673787525) (lf 3375401) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 1144037459110920259) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512009) (lf 7822320306140008218676) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 6493992582353198022670) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 7379400274593406222360) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 1153006726154289164) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 8560172038198548529174) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122774184073) (lf 900827137522073616) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 7379472334386467536924) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 1062946279485440048) (lf 14430036119) (lf 14430036119)) (node (lf 13798700558169410289718) (lf 9445804912619148918820) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 155655) (lf 16577798329) (lf 9445804913718660546598) (lf 155655)) (node (lf 846763051944411276) (lf 10940022812) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 7527172387765978988572) (lf 1564861) (lf 1564861)) (node (lf 1843353) (lf 1153029265336860699) (lf 1843353) (lf 1843353))) (node (node (lf 4899020807) (lf 3195139) (lf 4899020807) (lf 4899020807)) (node (lf 3825606665) (lf 864790095440904244) (lf 3825606665) (lf 3825606665)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 942115) (lf 9002839845076273135624) (lf 942115) (lf 942115))) (node (node (lf 9731956875) (lf 3359035) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 8264843985735028801552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 8855446067257749012544) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6789140490831622602772) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 3342701) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 8264916047727113371672) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 1062934734143586324) (lf 14027399313) (lf 14027399313)) (node (lf 141303419363561) (lf 7231916400593078714404) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1597579) (lf 17248919741) (lf 8560172056890246201400) (lf 1597579)) (node (lf 1297089471120080912) (lf 1080971123422527516) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 1099005862830047336) (lf 1827019) (lf 1827019))) (node (node (lf 900803497552822404) (lf 3178765) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 1080969471201927232) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736542807803314182) (lf 8264952087519248678956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 6051198665889813790732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435957263) (lf 3293509) (lf 5435957263) (lf 5435957263)) (node (lf 62126769446957) (lf 7527046280379342618640) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 882780298318929928) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 9002839851673342902292) (lf 16175177933) (lf 16175177933))) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 7527136356769936703512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 792723702625468452) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 9445561718239270469668) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 11074084997) (lf 1153061708850118846) (lf 8560226107782356140102) (lf 11074084997)) (node (lf 1026919682631049378) (lf 13690830915) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341879) (lf 139649654702126) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 7305577260705321746440) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3391773) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1008922875703066708) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 7674638245168773726220) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3342673) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912544912) (lf 8855301925681393827856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13624729743) (lf 747682759690207244) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 8560027923010472411158) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870385950048390) (lf 3244417) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 98966515908636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 936839992360697894) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 8707800041680603316260) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764852231) (lf 17249067233) (lf 4764852231) (lf 4764852231)) (node (lf 3288653861) (lf 878297596391964716) (lf 3288653861) (lf 3288653861)) (node (lf 106115557171377) (lf 139650191573046) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3440941) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 83572547584016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 8855355988668131672116) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 7674584203072756809742) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 8855139800492854706200) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 792718756098211854) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 9445669796933746163734) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893321) (lf 1080971122617221136) (lf 10268893321) (lf 10268893321)) (node (lf 12416639157) (lf 7822203199355556839452) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 882806692436803640) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 8781442903887011250214) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248985273) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 878296495806578716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1044943975603830854) (lf 778323) (lf 778323))) (node (node (lf 4899151881) (lf 3318163) (lf 4899151881) (lf 4899151881)) (node (lf 10920940896786848202788) (lf 1144013272338382900) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3506491) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622125) (lf 95667175669776) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 8265105227498765598796) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8560027921910960783380) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 9371729699350954491928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 747682760361295894) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363505) (lf 8707655926492527198244) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1089541) (lf 140753864851644) (lf 8560226100085774745656) (lf 1089541)) (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 123156845821996) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 1099008061853302892) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3293453) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 918844280247222307) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503794375) (lf 7527172396562072010796) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3227975) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 9371720687753653223440) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 936833943771676680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 8560172037099036901396) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044238889312274) (lf 3449251) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 135802102669491) (lf 8855301930079440338968) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544200348022960848916) (lf 891802896575283236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 8707745998485074772004) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 2105473) (lf 8707908152260916215888) (lf 13221601413)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 1810637) (lf 9076464691784659927048) (lf 1810637) (lf 1810637))) (node (node (lf 81000834017453136398098436) (lf 3178785) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 1144030862041055299) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 8855401021365870575662) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8560226075896518934540) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 3473749) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564880016) (lf 8855355968876922372112) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1071978771065159878) (lf 882790748511567884) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718439) (lf 7231871356900223533078) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 9664225296) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 112160655638556) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 1098969578946330662) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007221) (lf 9445669804630327558180) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9597689991) (lf 2105585) (lf 9597689991) (lf 9597689991)) (node (lf 3825606695) (lf 918828887084204067) (lf 3825606695) (lf 3825606695)) (node (lf 9445602264933595545776) (lf 117660629778496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976450695248) (lf 7674593206973476683784) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 6346382602072256233604) (lf 3408175) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015240155303) (lf 7526956208386795044880) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638077641) (lf 8265006136212335362102) (lf 15638077641) (lf 15638077641)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 98966247473176) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 1044920335231418382) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 9076861016248450646038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393365) (lf 10939990040) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703129) (lf 7527082315773431414812) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843415) (lf 1044936279022436408) (lf 1843415) (lf 1843415)) (node (lf 16577781975) (lf 7674674288259443916838) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335429) (lf 2105577) (lf 8560226095687728234544) (lf 1335429)) (node (lf 4362313745) (lf 864780749122306076) (lf 4362313745) (lf 4362313745)) (node (lf 1466523) (lf 8855401011470265925660) (lf 1466523) (lf 1466523)) (node (lf 679963) (lf 1044949473161969744) (lf 679963) (lf 679963))) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 900827140743299136) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 131955757547606) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3408193) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 109960827043856) (lf 3288719377) (lf 3288719377)) (node (lf 100344827885064449117683724) (lf 698134917183275016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 6789194534027151147028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 7896017195049270280216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353737) (lf 891797948437413910) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 9445525689442251440164) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4630585349) (lf 2089087) (lf 9445804923614265196600) (lf 4630585349)) (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 100067235512366) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 6789032397843495747592) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 3260687) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 1144024264971190339) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 8855355984270085161004) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473609) (lf 3375437) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 7822230214356251344912) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 1098963530357309448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 9076861015148939018260) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615582834835) (lf 3359103) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 7822338305145354944536) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 1071946881670430756) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 9445615761434799013924) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7231862348606289805445) (lf 70926084087873) (lf 9076861048134287851600) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 131953475846196) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 7231799291609604079624) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049483) (lf 3211559) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 1144031966183538774) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 8265006135112823734324) (lf 14027399367) (lf 14027399367)) (node (lf 7986864231) (lf 9076861010750892507148) (lf 7986864231) (lf 7986864231))) (node (node (lf 7674638247921714299016) (lf 3408215) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282405043) (lf 85772107743256) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065127054) (lf 1044920335097200652) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9372026984762366017710) (lf 7305739397988488773654) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677893641) (lf 810737552788455440) (lf 1677893641) (lf 1677893641)) (node (lf 3825655833) (lf 131951865233436) (lf 3825655833) (lf 3825655833)) (node (lf 14430134471) (lf 882802294390292528) (lf 14430134471) (lf 14430134471)) (node (lf 69826975031351) (lf 9076843009546522525732) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134610055) (lf 17248952513) (lf 10134610055) (lf 10134610055)) (node (lf 7046897703) (lf 1008900885470511148) (lf 7046897703) (lf 7046897703)) (node (lf 1153027620096901296) (lf 112163608428616) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821457) (lf 7674638242969750470664) (lf 17248821457) (lf 17248821457))) (node (node (lf 7527046286980775231620) (lf 3424565) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 9371630615761105649680) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 9371900852629469298742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 6051207677487115059220) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3178857) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 112160387203096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755344) (lf 738675560972320788) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 70926083956785) (lf 7305658340891777351716) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1286299) (lf 810737553325326360) (lf 1286299) (lf 1286299)) (node (lf 864792845495992472) (lf 7527091322972686172188) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1761433) (lf 891820488761327684) (lf 1761433) (lf 1761433)) (node (lf 9372058511608756486326) (lf 7674728331454972461094) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 155653) (lf 2105591) (lf 9445777892120896274470) (lf 155653)) (node (lf 85837127663780156267462668) (lf 963877532842246168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 7822284264148849655836) (lf 516139) (lf 516139)) (node (lf 1745049) (lf 1062957274601717828) (lf 1745049) (lf 1745049))) (node (node (lf 13356032135) (lf 141303419248833) (lf 13356032135) (lf 13356032135)) (node (lf 3825508361) (lf 954870335063883822) (lf 3825508361) (lf 3825508361)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 7674674271766769500168) (lf 843843) (lf 843843))) (node (node (lf 9961448974183116652550) (lf 3408183) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 7084252365015470014480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 8559964871516177481748) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 139648178307096) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 891797948303196180) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363565) (lf 9076545771971115532324) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1597575) (lf 1040507) (lf 9445804919216218685488) (lf 1597575)) (node (lf 6510092313) (lf 954852741669879836) (lf 6510092313) (lf 6510092313)) (node (lf 4362575901) (lf 98967589650476) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1153035864219058256) (lf 1810635) (lf 1810635))) (node (node (lf 684626317392527492) (lf 3227913) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 963877535526600768) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 7527055302971760164908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 9445777875628221857800) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854089) (lf 3178821) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 131951059927056) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 747682759421771784) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 7305739396888977145876) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230220957885309060) (lf 3162487) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 8264961083723387158552) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 747687708499165220) (lf 16309215443) (lf 16309215443)) (node (lf 132506789224625) (lf 8707691955289546227748) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630814725) (lf 115457101795695841518534718) (lf 9445669822222513602628) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 13423108168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 117659421818926) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 6124985639985762959368) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957921293) (lf 3277079) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 1080976073842098252) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 7674593209172499939340) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015053) (lf 3178833) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 8264961079325340647440) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027382927) (lf 698140415009931276) (lf 14027382927) (lf 14027382927)) (node (lf 132507192058031) (lf 7231862349700968775702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386017198226) (lf 3506559) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 9372026936926361485336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416773) (lf 828753601303609382) (lf 16443416773) (lf 16443416773)) (node (lf 1675403390463279156) (lf 9076689887159191650340) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4764803079) (lf 17249067233) (lf 9076897092324469669996) (lf 4764803079)) (node (lf 1035923583015338118) (lf 17046683715) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 96718788228421268288241712) (lf 117659958689846) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827031) (lf 6493992579054663139336) (lf 1827031) (lf 1827031))) (node (node (lf 95118293082253) (lf 3424553) (lf 95118293082253) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 1144046255204073539) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 6789140487533087719438) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7526974227183351070744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 698140415144149006) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084202601) (lf 8560181045397803286550) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101715094462613) (lf 918841536031588368) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710617616408) (lf 7527046286976412385308) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 118211661586583) (lf 1071953478740197424) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086115580952630) (lf 6789194543922755797030) (lf 13798732086115580952630) (lf 13798732086115580952630))))) (node (node (node (node (lf 155659) (lf 2023609) (lf 7231952435987167510576) (lf 155659)) (node (lf 990878240020267148) (lf 10469531676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 1646745) (lf 1153029267149291588) (lf 1646745) (lf 1646745))) (node (node (lf 1140924421) (lf 3219847) (lf 1140924421) (lf 1140924421)) (node (lf 7046897713) (lf 878307492533633076) (lf 7046897713) (lf 7046897713)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9076626821371245559816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96216999387271) (lf 3391803) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 8855139796094808195088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 9371954901322555981888) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 7231862348601457147924) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 3162479) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 8855211858086892765208) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079633) (lf 1071941933398343700) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 7305703376888051138596) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1335443) (lf 16443613405) (lf 9076680890955053170744) (lf 1335443)) (node (lf 1297089473536000016) (lf 11544059948) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 12953559221) (lf 112161729380396) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 1108013062084804712) (lf 1826971) (lf 1826971))) (node (node (lf 900803498022609030) (lf 3195149) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90671650296583557193433100) (lf 1080971125838446656) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 7527091331768779194412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 6051207673089068548108) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 3342661) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695672337) (lf 7822194185559232315408) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306155323533) (lf 882790748243132424) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 9076626827968315326484) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832446984211) (lf 3277175) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 7822284261949826400280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 828752501791981604) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445818464106941382832) (lf 7305793448880598712356) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 13221568645) (lf 1153061708849987774) (lf 8707800060372300988486) (lf 13221568645)) (node (lf 1026915284114751620) (lf 13691805772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341871) (lf 100067638165556) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 7674512142180183867400) (lf 14832804045) (lf 14832804045))) (node (node (lf 80999653353768227677749252) (lf 3440925) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1008922871206674499) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 7379562416274619760686) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 7674674273965792755724) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3375445) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080969475564880044) (lf 9371810759746200797200) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966907023) (lf 792718755963994124) (lf 14966907023) (lf 14966907023)) (node (lf 17114718443) (lf 8781388851895389683734) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 734170311808974864) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1044926383417786406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 8781587017975575740452) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617434119) (lf 17249067201) (lf 2617434119) (lf 2617434119)) (node (lf 3825524773) (lf 864785697394393132) (lf 3825524773) (lf 3825524773)) (node (lf 141300197728433) (lf 109964048269376) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510321745) (lf 9445471630853560107016) (lf 6510321745) (lf 6510321745))) (node (node (lf 112710479093893) (lf 3457325) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 6641512492847125954576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 8265096207105371308084) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3473761) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 9371648634557661675544) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 828747553117241358) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186217) (lf 8781695096670051434518) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416393367) (lf 1144003925214478352) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 9371729701549977747484) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761493) (lf 891813885987192859) (lf 1761493) (lf 1761493)) (node (lf 17114783975) (lf 9002803832771928522790) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1106053) (lf 2007273) (lf 9002839867066505691184) (lf 1106053)) (node (lf 1946361873) (lf 783715955829489692) (lf 1946361873) (lf 1946361873)) (node (lf 1564843) (lf 8855392004271011168284) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 1062958370958917659) (lf 778315) (lf 778315))) (node (node (lf 79791760533807327459983364) (lf 3326211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940896786848186376) (lf 864791194952532022) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 97926681115941660810297348) (lf 131955623329876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 3522875) (lf 11745222791) (lf 11745222791)) (node (lf 26941189365777) (lf 98965710602256) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 9371954907919625748556) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 6494001592850987663380) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 3375473) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 747680009770287126) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 8781442902787499622436) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 872488965) (lf 140753864720572) (lf 9445777902016500924472) (lf 872488965)) (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 1108015261108060268) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5033287691) (lf 3162383) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238057828838834188) (lf 918844286085726280) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288473613) (lf 3260743) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 7084333429808762830864) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 1044920334828765192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 7674737328758622568468) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 9371810764144247308312) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879316) (lf 936838892849070116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 8781532974780047196196) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074183301) (lf 70927023743073) (lf 8781695128555888640080) (lf 11074183301)) (node (lf 3691372583) (lf 14362894422) (lf 3691372583) (lf 3691372583)) (node (lf 12819292335) (lf 116560312827956) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9445399573259522048008) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720907) (lf 3277089) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488486540) (lf 1008923970718318659) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512069) (lf 9371954891426951331886) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 8707800028486463782924) (lf 7986815079) (lf 7986815079))) (node (node (lf 114910844559497) (lf 3490133) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564863632) (lf 9371900831738748370960) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999913480043151502) (lf 891789696731144204) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203773452463) (lf 7674593214670058078230) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 13087408144) (lf 1677910025) (lf 1677910025)) (node (lf 31339772813337) (lf 116558702215196) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 1107976778201088038) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 8707908128071660404772) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 2105569) (lf 10134560903) (lf 10134560903)) (node (lf 3288653833) (lf 918828892922937388) (lf 3288653833) (lf 3288653833)) (node (lf 1153027620231151800) (lf 123158187999296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321425) (lf 8560036922513145774088) (lf 15101321425) (lf 15101321425))) (node (node (lf 7526974222789667537028) (lf 3457327) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524477583) (lf 7822104113566684741648) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 9371810780636921724982) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 9445471634152094990350) (lf 16577781927) (lf 16577781927))) (node (node (lf 29138736029715) (lf 3162467) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325255864341) (lf 100065759117336) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 1062934733740933134) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084153425) (lf 6494001601647080685604) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12416393353) (lf 10201096216) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8264952078723155656732) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 1062950677531951160) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 8560118003799113007142) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 17248886969) (lf 8707800048277673082928) (lf 1597573)) (node (lf 6509797393) (lf 878307490923020316) (lf 6509797393) (lf 6509797393)) (node (lf 1400987) (lf 9371909845535072895004) (lf 1400987) (lf 1400987)) (node (lf 1007691) (lf 1062963871671484496) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452171) (lf 918841539252813888) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 139652339056726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547))) (node (node (lf 1140973581) (lf 3473729) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 112159850332176) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114947084) (lf 698136016694919176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 8560081965106489327636) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7822122132367603810436) (lf 3178869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 8264952076524132401176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178546321) (lf 1044920335768289302) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 7231952429390097743908) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1409392645) (lf 70927023792239) (lf 7674737355146901635140) (lf 1409392645)) (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 105564793733166) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 7674476113383164837896) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 3326223) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 954875276826345539) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 8265096202707324796972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435957257) (lf 3391821) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783057) (lf 8264952072126085890064) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027415751) (lf 1107970729612066824) (lf 14027415751) (lf 14027415751)) (node (lf 16175194347) (lf 9445840932620074926100) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615582834823) (lf 3383707) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 8265096191712208519192) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416787) (lf 1107975678689460260) (lf 16443416787) (lf 16443416787)) (node (lf 16309182643) (lf 7674737337554715590692) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1105927) (lf 1729453183866896480) (lf 9445795929609149972560) (lf 1105927)) (node (lf 127005338427527) (lf 16107462768) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362543153) (lf 139650057355316) (lf 4362543153) (lf 4362543153)) (node (lf 8523620447) (lf 7305586267904576503816) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093899) (lf 3227943) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189316623) (lf 1080987066810892384) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 8855301945472603127860) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 6051198666989325418510) (lf 7449927751) (lf 7449927751))) (node (node (lf 936845489248256140) (lf 3424599) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12148170899) (lf 6346382606463792283672) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 1062934733606715404) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 7674674279463350894614) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 819744752043212816) (lf 3825410069) (lf 3825410069)) (node (lf 4362543157) (lf 139648446742556) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 891809493645049904) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386390102) (lf 9445777891021384646692) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11208351879) (lf 17248821441) (lf 11208351879) (lf 11208351879)) (node (lf 7046750217) (lf 1080958479508570156) (lf 7046750217) (lf 7046750217)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 8560081958509419560968) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980976582788) (lf 3473717) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971431) (lf 85771570872336) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679563) (lf 9371954895824997842998) (lf 1679563) (lf 1679563)) (node (lf 7584161865) (lf 6789077440436839301140) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801155093) (lf 3211625) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 116558433779736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078722576) (lf 747682760227078164) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 111225898279995991999184944) (lf 7674593222366639472676) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1269907) (lf 864780748853870616) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 8264961085922410414108) (lf 516157) (lf 516157)) (node (lf 15101239497) (lf 936856480001851419) (lf 15101239497) (lf 15101239497)) (node (lf 16577896681) (lf 7674737338654227218470) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 548869) (lf 17249001657) (lf 9076861025044543668262) (lf 548869)) (node (lf 103914386137229) (lf 1008895936929988632) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 8265006121918684200988) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 1071964473856475204) (lf 1843401) (lf 1843401))) (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897701) (lf 1008901984982138926) (lf 7046897701) (lf 7046897701)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 8560117987306438590472) (lf 843811) (lf 843811))) (node (node (lf 1215997189231337478) (lf 3424567) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 8781442908838841073806) (lf 7526974222785304559632) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 8855401031261475225664) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145161) (lf 6125057704176870785044) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 7084324427007554584600) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 936833944576983060) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 9445480653445977653284) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1204363) (lf 1007731) (lf 7305793459875714990136) (lf 1204363)) (node (lf 6510092305) (lf 954870333855924252) (lf 6510092305) (lf 6510092305)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1062977065811017832) (lf 1810587) (lf 1810587))) (node (node (lf 7379382255801213173892) (lf 3260681) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 1008911880586788928) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 9076861008551869251592) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898505) (lf 3195205) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703085) (lf 139647641436176) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301381) (lf 792718755695558664) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 7674674278363839266836) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 3211639) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 8855256894083166552088) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 792723697592205339) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 8781478931584518651940) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 9463472261) (lf 141304358953199) (lf 9445777908613570691140) (lf 9463472261)) (node (lf 99517413499013) (lf 13422362691) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 123156980039726) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 6789068426640514777096) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143965709) (lf 3326231) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 1144026463994478659) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 7084369475098456277038) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 9445480640251838119948) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059469) (lf 3211601) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030833297) (lf 7527136352371890192400) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845521) (lf 738675560435449868) (lf 16040845521) (lf 16040845521)) (node (lf 17114734831) (lf 7305649325995941199894) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 94568469331996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 882796796832153638) (lf 14295802005) (lf 14295802005)) (node (lf 13724904574675183108148) (lf 9445624768634053771300) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543626759) (lf 17249067201) (lf 9445840980998586548332) (lf 1543626759)) (node (lf 1035927981061849222) (lf 17047249022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 123157516910646) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587351) (lf 6789140484234552836104) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3375405) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122169894) (lf 1144046259834699888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 7822338320538517733428) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 7231862345302922264590) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7822122132363240767512) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 738675560569667598) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8560226081394077073430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893333) (lf 1008895936393117712) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719541) (lf 8264916049926136627228) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1098975076504469552) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 7674638259462424887334) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 548875) (lf 17248985321) (lf 7305739412282139934768) (lf 548875)) (node (lf 990895282651873428) (lf 13087506460) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 7822338307344378200092) (lf 1548459) (lf 1548459)) (node (lf 1008923978503880856) (lf 936857579513495579) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 1677860873) (lf 3227907) (lf 1677860873) (lf 1677860873)) (node (lf 7046832137) (lf 963869282075697204) (lf 7046832137) (lf 7046832137)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 9445561702846107680776) (lf 1892581) (lf 1892581))) (node (node (lf 9731956871) (lf 3440955) (lf 9731956871) (lf 9731956871)) (node (lf 1450033) (lf 9371648630159615164432) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 8855401035659521736776) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7305649324896429572116) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 9371720692151699734552) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206673) (lf 1107970730417373204) (lf 15101206673) (lf 15101206673)) (node (lf 132507192074417) (lf 7674638258362913259556) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1597587) (lf 16443613373) (lf 9445615772429915291704) (lf 1597587)) (node (lf 10625756967207180632080) (lf 13087637548) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 12953559213) (lf 116559775957036) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1153049058358591592) (lf 1728715) (lf 1728715))) (node (node (lf 900803498022609028) (lf 3244301) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238059478307651620) (lf 1144019866924638272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 8264961094718503436332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 6125057699778824273932) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957193) (lf 3162439) (lf 1140957193) (lf 1140957193)) (node (lf 4362477585) (lf 8264916043329066860560) (lf 4362477585) (lf 4362477585)) (node (lf 130305886822541) (lf 891787497707888648) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 7305793440084505690132) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632912558071889926) (lf 3309943) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 7896071238244798824472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 828752499644497956) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 7674728330355460833316) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000375941) (lf 1153061708313116862) (lf 9445669823322025230406) (lf 10000375941)) (node (lf 1026919682161262724) (lf 14228414548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 105565196386356) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 8559955857719852957704) (lf 1810645) (lf 1810645))) (node (node (lf 81000833945388945089052676) (lf 3473693) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1080980469741125716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 7527136368864564609070) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 8781478918390379118604) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 3391829) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080961229026328720) (lf 7822338300747308433424) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040648847) (lf 828747552983023628) (lf 16040648847) (lf 16040648847)) (node (lf 140203773485231) (lf 9002749780780306956310) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910037) (lf 878287698908119056) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1062940781927301158) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 9002947946860493013028) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4764917767) (lf 141304358904001) (lf 4764917767) (lf 4764917767)) (node (lf 2617548809) (lf 878307491996762156) (lf 2617548809) (lf 2617548809)) (node (lf 141300197695665) (lf 112163071557696) (lf 141300197695665) (lf 141300197695665)) (node (lf 8657838173) (lf 6494001586253917896712) (lf 8657838173) (lf 8657838173))) (node (node (lf 112711552835717) (lf 3506477) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524510375) (lf 6715299469142098378768) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490495625) (lf 9372026952319524274228) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 8707601871202370748430) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 94568200896536) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 882790748645785614) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 9076843001849941131286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094446217) (lf 1143993478645571600) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 14430150809) (lf 891813891691561016) (lf 14430150809) (lf 14430150809)) (node (lf 17114783959) (lf 9445525690541763067942) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1138821) (lf 16443580601) (lf 9445561724836340236336) (lf 1138821)) (node (lf 4362313753) (lf 878297595318222876) (lf 4362313753) (lf 4362313753)) (node (lf 1564827) (lf 9371900838335818137628) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 1062958374113345606) (lf 778267) (lf 778267))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 963870381587324982) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 9445615746041636225032) (lf 1876131) (lf 1876131))) (node (node (lf 783705509597364358) (lf 3350935) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 100065222246416) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 9371954912317672259668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986469458493610) (lf 6789149498030877360148) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 7379508360984463310872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 792718756635082774) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 9002803831672416895012) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1409359877) (lf 140753327849660) (lf 8781713129760258621496) (lf 1409359877)) (node (lf 1368227) (lf 12080930868) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 139649520484396) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3211535) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 918844288233209928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 7896125292435443646508) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 7305649320498383061004) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435957261) (lf 3293511) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 8264925050528321617936) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 1062934733338279944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8560181044298291658772) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238889312262) (lf 3219847) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802505339063) (lf 7527172385566955733016) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 1044925283906158628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 9002893903664964468772) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 70927023743041) (lf 9445777915210640457808) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 1810589) (lf 6051207670890045292552) (lf 1810589) (lf 1810589))) (node (node (lf 95117487743115) (lf 3309861) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 1080981565829988419) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 9445669791436188024844) (lf 7047274567) (lf 7047274567))) (node (node (lf 792713258540826760) (lf 3539285) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 8855401004873196158992) (lf 1466419) (lf 1466419)) (node (lf 1071971074081079438) (lf 891797947766325260) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040911023) (lf 8560036930209727168534) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 774698305241579536) (lf 3825410071) (lf 3825410071)) (node (lf 4362543159) (lf 117658213859356) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 1153012774474874918) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443416757) (lf 8781695104366632828964) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 2105537) (lf 11208302727) (lf 11208302727)) (node (lf 7046832167) (lf 918841537910636588) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620231151792) (lf 131954281152576) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821471) (lf 9445480638052814864392) (lf 17248821471) (lf 17248821471))) (node (node (lf 7527046280383705464964) (lf 3375413) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 8264825971336519286800) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 8265060179407863906358) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 9445525677347623534606) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 3195235) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987297813) (lf 105563317338136) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 1071941932995690510) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084153393) (lf 6789149506826970382372) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 828746454143238280) (lf 13087473688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 8855247889082935050268) (lf 12416622745) (lf 12416622745)) (node (lf 1761481) (lf 1071957876786708536) (lf 1761481) (lf 1761481)) (node (lf 16577650871) (lf 8707691956389057855526) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138823) (lf 2105529) (lf 9003056039848619868208) (lf 1138823)) (node (lf 6510092317) (lf 900809546141335580) (lf 6510092317) (lf 6510092317)) (node (lf 855787295240175770) (lf 9371954881531346681884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 104576584825608356753915930) (lf 1071971070926241872) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016811) (lf 954868685058244672) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 131956428636256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854093) (lf 3506497) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446959) (lf 116557896908816) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939107644646129676) (lf 698139315229851656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016382146554406048989228) (lf 8781442893991406600212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309074) (lf 3195253) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 8855247886883911794712) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 1062934734277804054) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 7305739405685070168100) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483134469) (lf 115457138711704186634747966) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 3557138469) (lf 12885450816) (lf 3557138469) (lf 3557138469)) (node (lf 1548445) (lf 109962840309806) (lf 1548445) (lf 1548445)) (node (lf 6241820749) (lf 8559919828922833928200) (lf 6241820749) (lf 6241820749))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 954875284275494988) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9076536751577721241612) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398537) (lf 3440973) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607919) (lf 9371756716550672252944) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040730827) (lf 1153006725885853704) (lf 16040730827) (lf 16040730827)) (node (lf 132507192090799) (lf 6125057705276382412822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 1153011674963247140) (lf 14295916693) (lf 14295916693)) (node (lf 1108019665060905138) (lf 8560181053094384680996) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1006706695) (lf 14167680482237615964224) (lf 9076861061328427384936) (lf 1006706695)) (node (lf 127005875298439) (lf 16107044931) (lf 127005875298439) (lf 127005875298439)) (node (lf 70922862534705) (lf 105565330604086) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523604055) (lf 7674521149379438624776) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720901) (lf 3260711) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060967) (lf 1080987068958376032) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 9371810779537410097204) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 6051207674188580175886) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256136) (lf 3490135) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308936883) (lf 6641530511643681980440) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 1071941932861472780) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8560117995003019984918) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759285257) (lf 864780748316999696) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 6715389547731715719196) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038151) (lf 936845489918836784) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086116386390070) (lf 9076861023945032040484) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13355835527) (lf 17248952545) (lf 13355835527) (lf 13355835527)) (node (lf 3825606693) (lf 1080971124496269356) (lf 3825606693) (lf 3825606693)) (node (lf 581699) (lf 117661166649416) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9445525674049088651272) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3506485) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 6346382602065745772560) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 7231799298206673846292) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 117657945423896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 792718756500865044) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 8560036937906308562980) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269899) (lf 878307490654584856) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 9371765730346996776988) (lf 499763) (lf 499763)) (node (lf 1843413) (lf 936856485035114564) (lf 1843413) (lf 1843413)) (node (lf 2023669) (lf 8560226090190170095654) (lf 2023669) (lf 2023669)))))))
set_option maxRecDepth 524288 in
private def p33427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f438287e50d5546be3f0809493233f2c7de89910dd646b67be8279235720847d0499180ca11fc40d880910423f4c7e88fa10dbe09e41458f7d1f1e08dc132919f05b63f34255870d0ec224dc39d8967132146a64989128a34f1c3c39a50c18776099a0f2c1e52181468624291a0a22b179c7a447e58a021c5a3f0d115124d1a0e3f286830fc1468602b91a0a34b1bac86751a38b56171c24a8faea34313b4251519f85ee43228ccc27b1f413ff67fe8119233239a403b8f7d04f63e840fa84ef015946760fa80aca337005401286cb0b8a128a7fecffd1cd246660918eeb00fa09f47be42bb858a0aec20f5197a14224c28cac0150042464e2e4838f03413ff602e8fcb1f5e01e47de80771ffa01d47a48f7d04f63e84261847d101a207c7e88fd322fa1db48c4c93723121bfa8c8c8891249463e350875aa31b0b1c07b85050a5e3ebc01d8492a317005400f86af1f961acc1638faf0a5e03da8c4c9671301441e24384d9220d461e0068102a30b11f403784c30baa45fe8be917f0369460e36585c5221141ee242907aa303267c3e2517fa2d624d28bec6df0baa12b28bdc1eb00ea02aa1e5c6f300f212f21e4c3c908260f2a8bcc047028645020d8c067036145de03380b3002545d64d588b8a2e71a9c34d91718bc612f28b7c019002a07028b6c015038545ae4c788c4873b13e40564399873a10341cc509f810a427a8b4c58d22cf198433e51658d1a1f744bb89b7134d458e3348747109142a622c90a8a2c3188422b884c8393011c052801f01ed07160e48021038943363f890cca2bf1b5435887b10dfe25ec4da89a50fbd457611a80510491456e27e855481bb009c06e907ca2b313d433e48ed933623b28abc20d02ce41f205ec55b0aa602f408b51558d9e09428a9c0b701e545460648ed4a29f2e0c1108c76a29b11541e1514b82ce070a8a4c68f0d221d6a89fc855170941de175882520ed23a689f88e89ffb1b5c36c8ffca28f059c0d05145816e045a8a1c6650c69450605b80f6a27f26e44df513d9706088c64f4269846e1bd4134513b97b608545c151358c4218942a94923a1c644d248ac9c70812248c48a5139875e2704483c9b3120d44de24286cb094a19442e5906aa26b2e0410a8bd8a26744cc89a822716ed44d65c091338446088463a421183f60842870d0e1044e088c10e8b60a26344c4110821b16b544c65bb8215179d44be0ff81fb01e944b64db899e911322244979126a257008c35551298dc6449e23f84aaa24b18b42aa512386b6107a890c1eb21b9447e02b819ca23b08dc37886aa8bbb05bc2ee85a8a2371bc403b8264a23302ac056807302b9445e444892f095544564db88a2a22744044a25111925e443e4da88a0a21b0a6c181495193662542885c759022e1552884c48509de441e02684a2a20b1114232510388fa124a880c9b5125d43fe31386330a6543f603a80a69d9704bc09e813b1d953bf60ed81d503c23bf287dc07321f301e42aa50f780fa43d26bccd791a42073c68f4d7983b607546bc50f5810a1552879c47d0d66133424950f189fa14ca15ec2bd083d43be3da8634a1db1f5c41a40fd82ce067207cc0f9002e03f23fcc6670ff22132875c86d1099439e229866310e2213437684330c9220dc38781a48a43198c873451b8a36184429050e98c7219ca873c87121cb114c42750e3844608745ad50e1a1c22da410d8bb0a1c308541108c06a1bf194c41b447b8a0219a43a6884f082a1c5a0d2c835106e1ecc36286aa833f067c00c81a488f308d402586cd071a093a057c47b081611e2056c0af002a02b286ec0750159436e02b849ea1b3004c446c88d1115148e05d852301ed435e8388968a12b0cdc84a50d588b22142869c6c1093943463618708a19f08dc86750b9890e42e2867c3b904cd433622b884aa197178425e50c9846e1bac13250c786c6107a862c48709ba1ba425e50c380ae0682860c167038d268e242823500b200c24c6c9b51319224e44989a28bcb14f42a085e50c6935de6bb8634a17f1b3c02c84a0a17b259c49550bb8f4a0d4a85cc5e309b612f246cc169083d225e44b88d8817f07fc05f50b785e60bbc20f50b58c8e13f42c08532a16715142a18308a1631bd413350af846e09a20b6c16d038142b60b381c0832f10ec1074189832e0624018420f8ca2083a855c6550421426e0fd909aa15319a43ac884ea14f08dc37b8268a14b10c423b50a3925222be4d588aea13310cc23b490183f6426245fc98f117d227e44f8900939726ac4e550a1936e249a84fc6f704cd25664de8958a13b0abc4b5895f937223a24aec97112bd226644c895c937707ec4dd509b8caa42662188210a12f194c29c506d8caa41b24ddc657087e08424cac9950efd266614d8304932b26ec4de89949137226c4cc5095885e11c2849c4190619424611c823b083d423e14d82d4a11b10f43998838919726e4465508b923623e64dc88f8a11312242458634a10f16842ec508586b6420e14d8435083d42065e88b7918a241fe21b818d20d541f6108820d086e068283dc6cb094541e64e384651243227c4904975911225d43465077908641d64e188f5933623d2478c9bd11e141ce0b38030a0e326f44dd506f885a11c2836c1fb01e210ec108489d913a2342107c1fb031e083a835c1fb041d41a638b841d0c69) (ReplayFast.packedGroup 6 0x443e0088e69099609f47be823705223e842f38f8f07761bd4131899f218324bc4da88a123dd269673481d102ca00447de84cb08fe09f47be823705223e842f38f8f0e163f448be85d5126a263c46281b5073e2694133470b846e1c2a7fec7651f93207c7e9494f9372253a5cdc2f513412e662d78a0988fa12524d6c80d1fa1269613086f105ea155a4d0c2f70aad267e17b91b6933b04642f38f8f1cd2004400f918b231a3ff24c9c6d7224d22d611b88b4930f044c01845e78bce39a24bbc06312ee08dc7be497780c601847be8f49116b0ee484f47c790223f4a385c6f521811b8688788b48d1b1d6486a45e7851e00467e48821002116fe0f791e48a9b020c8e144ab8b7e18d2251c54d0c69017624380830bce12f2008cfa100223df402e8fc90dd212ac25f8487094601e425e91150b9e432c7e886e1102a3f3c3d887e3134e26dc4cf890923ee3ebc78883750f8d128e00891f11ef9004602e8fc90dd212ac25f8487010a12f47d091c3103620542fd85ed1e923f3c0088e69121247dc7d78f1107320dd40e985af173100467e4805d010a432c7e891c31e920e947e787b10dd212ac25f8487097a176c33285cf046e471c030868d1f9a1b6c3f1801113623ebc48b8ce5118e4712008cfcd1f9e3f443d88fc908fa1ae425180110d7a3f2a346cfc900ba02148cf828b1f1d128e7e786b908fa3f443d88fd31f92017437484871f9a212436d883d175228248b2870b0d560d8c3df40118db61c343f189a7136226dc48b8977118e1a3400881b480bb3f2402e91aa87cb1e3c384405d87ca128c73480771efa01d47a483a11f7a1b8c02e847f1f92202440a8fd11f9e17543d887e323fa26b2251c3e5002a00947de84ab097e3f242628faf1042202440a86c119ca128c7d08fd11f9e3c441cc86050bda077c1ba827917363df42ea80811e9125e616e86e312f2264c48b88bd020d25e638687630e75237e4db898687cb3f244108fa11f7a12ac25f8fc91012206c40a8fd11f9e1b7c3d891ff1cd20f947c791f71e220dd44848faf0f8e26744da89a511be1bac3728f7d1f9a0e8c8e548df902a3f3c1ba8fbd10123f4436f847f240a3df403883a3046620247e888151f9e1ec435c87c7134226744c789b512f2237c4d2868d04ae472c3ef870b05b63f3441d878f0eb548168e0855ba33e155e2ab862b0ab50f967e4881b1fa6117c1398f7d0dd63f244048fd1102a3f3c3d884ab097e08dc13391f7073e3c441ba83e50f8e3ebc484c04d0d82442430280aa8f8f1ae42d787c687cb3f2440a8fcf095612fc8fb8f1106ea20247e887b10dbe26744cf89b5136e269448487e307ca173c2ea81cd1e92480e05592018032070a8ffcfcf1f4212ac7e484c51f5e1b046728f1107320dd41458f8f04f23df43758fd31fa212ac25f8fc9233e43247e682f30e1220f4425834101222cfa8fec98f126a12ba8fdc10523f326d445a43b785521ad428a83b6a3ef07c48f24ce58d82339205ec665017947d600681aea3e709948d0c111015933962e391a0921726f44858408914f23144c788a689573f242558ce5104202147be807923e339a413c8fa093230ea44c851b3a36644247d74ce59f9212ac4108ce4a3df048c04a51d1a3ae46d2254c03709520252672cfbd23a201d403b8ce51efa3e847a483a109f22e8e4048ba299cb01d47a4809b19c9474673491d11f7947b648b88c6a3a33e848f6808123a147b67d0847f00ba3d2440488151fa23f3c36f85d5074a45f43d88990a3c31af438787830e6919fe33f9126895322a448b893908fe12a28bfc5d5074a45fa8c3d187035d224e0f88049014d12ae2558e691f92224c41091c323c147ae11b909ea3c33e8437484e51e9247a405580491e22074c8f051e9890e479e2fd84bca3bf1fdc1e44ba38792075c5d14893895639a47e4882109f23ef48ef81eb1f4211fc40488151fa23f3c3d880ab006601340248faf1e221ae41ba85af092a224c3e351df89f23d247d091df039a074c78891e5809202aa8f1c8090791477e8ef80ab0092478640a8b979e223e847e7839906ea2e5a8efcf491f7a33967d08809102a17ec0f88fd11f9e0e6478885d506ea33928eec1cf1e21476e24284a2a3b3449c8ebc10523ab45d449951d38ca208328d4c927136e01c48d4440d889e0f0c2068470918326d446051d184f23df28ddc48500a646ea4c8c93713221f8a8d9c5c70b9246cc7d751cf87120e0c20f51cd89fa15628e5c81b101220547e98fd11f9e20f43d887dea3933bac08d8eb8a22b0e8c1d091151fa1471e0ec91c31e910ede386871e87670ecc1db82baa38b3c440b281b4a3871ba424384e122e1470617a90c8a37f1a7434f8030a37b048c77551bb8a5e1282865c4870dce138486551b98dba1cea8dbcfcd236b1b7489351b38d723f3a382c7e70d5512ae7e48705095646aa8d8c4d70e1112ae4048fd10d7a09e41458f7d1f1e08dc375826704ca1e641cf82f50e123bac02f919f1f9a1b6c270881b102a3ef47e98fcf08fe12ac41e87b1126e26443ef51ad922e26c215ec735105e0af24c8c967135d24ae11b82668e0b1c148d64893912624aa382c9910e0a1ba411b826704ca1154374848709c2206c40a8821097a178c1e3840d10651c16374848710163e8413c828b1efa3e3c11b826704ca467c3fb87eb05de)) (q (ReplayFast.packedGroup 6 0x1f747e8816d039a00447de86d708fe12b48be85cf17363d22497c16d03ba3e82470c00500221ac43598fcf23063eba3eec0770e150af648b88e082db05b47de800503e21f7425f801109863ebc24285c721b6442434b86c7125e3d248c18fcf215a1b5c4d78f7d057a3e844068fd10baa0ea43d887130fc6058c4d390c3136e0d9c8c042bd80221f7425f89af057924be0248075125e029a4d7c00503e20124249492f82ce03f401880e70caa13fc29b426784ce0ec420f4927926226dc49391a301fa195c8ab47dd800a07c402487dd1efa24bc7d0899103cb3d2403a816722f617dc30181e507d606823eed0ad000a07c400886d708fe01dc858870b172e207c40c91f71fa23d247e98fcf0bee181c2ea917d0f622efc49b8967130226bc3ee50b1800a01dc0f8804921623e3c0528119029e052475c8eeb12ee430605988b9926626ac45c8102a16306c47d050ad800a004435686b323653f2e10180ce935b09dc00849a189fa14da0b6c00500223ef47e584c31f5e460c7e7816d13423df478886d71ffa3d240b289ad0e271ec42ea83a90e253f2e0b689a11efa3ef47e58f491323004436b847f101a20647e88fcf0f6217544c8917c9f973ef4788800500221b5c23f8fcb1f9e1ac47fe8faf008612562d784949ffb0134277917a9f9720640b64495892a445c49249a1800a05b403b8fbd002207d44d08e69897e130c5dcc0ab009a3eba4d0c16d1e223ef400280770e163f4411b80110dae11fc5cb8f4902ca17548be8937126a259c4c78981118a06d41cf82670de226847e64b97800a07d403b823700221b5c23f83b904ce1bc47e681c50b9e12b449b89671302268640c8fcf0d623ff437f499f926645d408348a78cce43523afcf7d0bcf466400841b1851a00420b6cfa11e2200447de86d7000a05b425f84c31f5e460c7e785e703d63d240b2875f1fa20af4002804d046e01dc37a80a904ca06c40a489a08ebf1ec41d285d50e2706d43f191ad118d179e7d08011057a00440028fbd09863ebc02684bf092701dc055416d9f4200440b682bd84f63df20b6cf11000a179c7a481eb114e3ebc02180110d6601d47de86d708fe36d40d88977126224dc4db8967124e260424984950dfe14142d7875d1f9e1c4c3ae8237000a01d40088db504ce098434786990de20bcc7e6875f02da0af47e5482f814a005c08b4713877e0ef44ce8eb90a2a3f2c36282bd0e2620bc20f499d829e0aec0e443c1846e0f048584977846e267c8da82650de23f32453c005230613bc5cb45e79f423c447de800502ca229c7e8892f1efa01dc2f381b0925f09ec00845e79f7a1bd42f348a788fe45fa2f3c23704ce09941cf899f126a12a64c788c5035d06c67d0801101bb0a347c74037874a4612002c0111cd20a447d0800500ca25dc7de40059cd200441488fa104fa3df400288b51e9207542f38f8f002239a413e8f7d046e001404286f704ca0bdc7e682911f421c2c7e8909f073e00dc0f9881f103243347e98fcf0eca20f48af8bc501220d0457d40378bce3e3c0088e6904fa3df411b8005010a1bdc13282f51dd60bdc16d82911f42427c1d8839f116a3d242438db51e22059401b84bf09a2024425e8faf0b9e177c2ed81b50ab205c44628503131e00c445d8053020a02cc75c40379cd200441488fa104fa3df400288b51e92179c7c78237010a1bdc13282f51dd6427c1cf8165006e048c0d788a7012902f616d8104800b12a478880111cd209f47be82911f4207cc0028f49011b0ee404090ac800b39a40ea80111f7a1b5c23f8e69099603742e784ad126a263c462892f136a228449889b7124e09f47be808d00fa26747758095000a06c2046c0111f7a1b5c23f8e69099603742e784ad126a263c4628933135622e413e8f7d046e179c7c780bd0006001404681b5073e098416d82f5020a3baa05ece6900223ef436b847f099603742e784ad125e26d4450827d1efa179c7c78095023246f411b82f504ca1bc405e499d802239a413e899d1ef912a67348037002209f47be823705223e842f38f8f09523d241dc808104c20bd477581db1f7a004436b847f1cd2132c06e85cf218212b24cec01500fa26748e440dd802239a47de84cb04fa3df411b82911f42179c7c780dd077202040f282611e220bd44cf80371dd624bc4da88a1177207348f74bb9802239a413e8f7d05223e845cdc3b9038903767348f4903aa00447a484a91e2239a41488fa101ba07cc8ca8fcf0d6200847de84cb0dae11fc13e8f7d0bce3e3c6da8b9b0b8e430c1c18389216e2ee48878fd122fa17543d8893712ce207c3038981135e3f4c5df87dd8dfe21543ee510f846e0eec37a8262977307cc5dc85d513592e6e734801105223e847a484a91e2207cc13e8f7d01ba01f47758fbd09961bec7d784fb00762ee488785d51fa103767a48e6903aa0372502c4fd0aa5269611b826704ca0ec485b40dd9cd200441488fa109523c440f98fbd08fe132c13e8f7d0e163f448be8935131e23142ea82370df636d45028bb909f6171c02b89a504ca0984347839f094a06d40b18031033a195406e49a5802239a413e8f7d0bce2e6c7c744a9802239a47de827d1efa00dc0e889a500fa3bac254910f1fa112a60088e6904fa3df403e8eeb002a0744265847f22fa175449884a9136e046c493899d1d71) (ReplayFast.packedGroup 6 0x1de43b98fd49f9318a431785549f7b3e341468fbe93670f3c1cc8f0f1d6e26cc7e14faf81aa00c27d0c67110363f1a117c0b3040600f4067822f11aa22c27c7c64b04193df609581371d513d264de8f1184f60a347ba49bd9f2209cc7bf49b98aae26de17b89b58de209924d9c20313570dd45f8499b9e0e080c757498f8cc2456a4bccf13098e3c3a45fc3751fb106060c088bf002525c637b84bc92df1ba425e496780d225e24b2c1fb20f9242627689088023121400841e5808e0792493c073124d258e0f9919287cb1b941f243b78ec60eda4b0c47f22f914868738520848b08c4122420583f20812248c47d0921125e23e849684af08cc12b44ad88fe12b241fc825107d211641288449083209442044af88fe12ba421c825108525564b8896e928725c44aa491792e2250a44ac917112922f648b88bc9153245c45448b392ce22ca4a0c99b128123ee4d988fa91cb26cc472490f9372243a448c9b9112124f64dc893c922326f44884903937a240a46ac98f11a925264d58948915b26dc4564887936a221a30fc9650c3d24464b0861e921f258c30f4409921e1022486c91108112246486840880272244009488f911e004a443c8870025225644a80129dd707ec8e94eb980d646d2734c1f3232936d60419172873b07d41ce43cb890e0f2a5dfc23522a92ee611b911a8bbb122c2ee4b9780e244a24d7c48521b526b622890949323121486949838102433a4c0c083217125de37590d082e307f40b842a184720a82132c23704c9098e11b8262841707ec105420d83f60832109c1fb0425094611a8250849f08d4127424b846a092a126c2350499098611b8260893f121424f44a5890a129225ec48709790d9611d83648b53122c2d44249846a0922250c48509411276242849c878302041e0468d8cd21a3202ec6f300b9238604091a4918b01f48e047f988ae1fe2445c085214d06c624290be82db194c84640dd80d601c477040118a561282002c011000a037403a81b11f7a05b403580711dd63df444588c511c205247c7828d1f420ee48b785f701552386462800501ba222c2fb90dc918b222c0d88fbd02da01c47be806b1dd6001406e8011118a05240e28f8f07720a347d048c5800a037403a888b1189231e018869d04c9231690080a4911700140f580dc8f8f47e4492468b80ea452a0f2c14f014906c606e81b1000a01d424381e50dee45c20f2c0dd0bc607947be468380ea07a405541e58362001406e8011233201d40f492028363138c00240dd9e9223147d081d7118a3e8400281e51e9200440d8806f00ce3ef477586f701ba0b6603b823705ea09920d8c00503ca01dc0d884bf11c22ee400281e500ee06c425f91f708fa00444628fa1000a05b424a8fd11e920e9436a81e50dee01dc24381b1097e12f42ed88e10b9e08dc6da8f1102ca010c0da88c3118e26dc48b888b13621f8c341868b0f62004c7e780b105b23bac8bb8eb9008e00c40b8836116e90b6600284951fa2153c7e6883d0f8d0b4e169840f05b124de312855891c305b40f286f7000a01dc24381b1097e479a462c00503ca01dc11b8f4900221f747e886d503ea23140b684870dee427c2718265073e16fc05580ad097a0b6c8d08f110066013402381190b9e3bac0b28faf1d7202cc23e8105116e22f44db8917111626c44709176918b00140fa81e500ee08dc7a4806f00ce3ef477586f709c647ca3afc8c5131e22ea0f2cf491efa07943af492782920292446c149022d0796002806d02da01e427181e5000a16fc8ee41e5800a01b40b684e30022223477581e502924672446c00500da05b424a8fd10752004411981e5000a07d40b684e300f246742df80ab029e3c44019804d1d7205947d7847d035e45dc44688c291c31a2c3f144a9804e03ca0d8cf49095206c22f3c11102b912a600281f502da12547e884e300f200442f38233075209dc8fb80ab015a3e3c7888033009a011c0a481651f5e3ae4775847d22ee073c25488908bcf00140fa801102da12547e886d509c601e47be82370dee099405580ad05b6011c08c81111d723bac0598105117a245c4c18bbe83630044002816d092a3f4436a84e31e9201e42438fa104f60e947be82370dee12f42e785df03623e3c8fb909f04ca3c4417b82f305ea074c0b28559078e3bac0da850306c2230c4638031136e245c019804d008e222c4d88faf1d721f8c23e868b22ed125627184870bc20f2a1c4c6210c4a15520f2c2771f1d05b60b681cd1f7a00140088db50bce079425f84c31f5e121402689271f1e46747fe80ab029e3d2401081cf1e22171c861849f033a0e2485542ff8d8e46ea0f2c5e711c200447de86d708fe00140f28f1105fe3d247fe8faf0086206424a8fce83cb179c0b681cd000a01240f282ff8bce0bfc4c88fbc925f11548424927935a0bfa2f3c5e705ff05b40e680111f7a00147be80771cd20bfa489c04d01552346468840912e2244a17fcf7d125e3c4449389af126e259c4c080111f7a1b5c8568b9684cf01dc11b911b0de20bf417f8266924f3e840028f11009201dc0b681cd1f7a11fc6da90ad03623e3c8fb80a509de053c7d78eb90082075c4bb89271e9124be7be80111f7a1b5c49789af126e259c4c08bbf9efa00444708b978dfe3f2411b800500221ddc3b28f8f1f9a0bdc88d49af800a))) (q (q (ReplayFast.packedGroup 6 0x19b67bd84c71efd103675d84c71d6d0f2e01b90d5000a01e41e5896f217212f4368840d00ce02ac056804d008e046484f90d1016619b417188bd020a0ea48ba90d2917b3f6c2668fb88cdb3f5c2668fb4881b244c8c6422b820e15ec45e894a82e3013403c80aa806f00dc11581f103ea05c476e8ee5081a053c3368eed102a0e647e48ef08cdb3b9427fc28d1dc510360b884ff21aa08ac01b80470cda3b7c77081cd03e207d4772827b1dda3b941d08edd02ca3ba40378b97126a45ac0da85d510123bca0b8c1f503e213fc1158037008e43540028f85137a046404b814f1f8605c4035840d1eee267c7c4440d902a0e6462883d307ba31842068c6c9f873c3c7cf881507323f0c7e4c37518a13e160f880471f0a01dc336800502e3155c7e486f1149209940b8874b01b2140c6418c7b0aaa159c3308c809f6f1d2c1324f8583ea26f40a781ac937b26f40024f51886241aa4cfcb9705ba267a786cf431e7e09cc7a044ff845600dc86a800500f20f2c4b7897103ea13fc1e489bd029e31847a48f431f520ea47bb49bd82562c6a4d5cf4b1e7e09dc7a048bf808e02a2389cf9f09823e72115c00521aa08ac01b81f5117e3f4c2ab83890dca1c4c03b8265102a1d2c38486bd103620c2389c0050456435401b81f103ea22fc7e990e72332019c0e689ab029e2054404911509823c347dc8f791f6e059436f8712935700147e990e7025626ac4048f509357155c334874722b62c942b18b1c917f01e41e5896f12e20f24853918d213e46042668fa302560e844de814f162d08ae01b8047000a08ac45f911b215922fe03c896f12e23bb477081f504f63b92336c077015108ae0f8822a85e708dc018422b845600dc023911a845708ac002812b000a07d4858918307320bcc04b8077162a3e1426388bf1e250bce86a8fc90aae00140fa90b123060e642468485006e011c302849f22b61964334866105e6053c06c81711e910bce39b8b1f16422c8c58a8b270b4215b43368671164a1d2c589844d108626fc4a785b306ea16c20b8c2370de224ac018836102e108ae01b8047225106b67a48fa31eee09dc7c44037839a435400282f303e207d47be822b035a00dc7548ee71dba144410189aa9d7b195410649ab871208348788c0a806f435417981f103ea00147be81cd045606b401b9193000a07c47be89ab0aae464458d850f02ba3af435e83e4a327001486a82f303e207340fa822b1efa06b48c989ab9efa26ac0338eb51e1a3eb40598165007a11fc5214037800a435417981f11efa07340fa822b035a26ac03389b3232a3aec75b8eab1d661b5c0b29127006e09ec49989351d7e3abc8ba916b00ee041c0d782db073e09a28cac00505e63df486a81cd03e207d411581ad135626cc8c9c5112321266e4cd8fd8a3230e248788c7a9367019c75a8fb11f5a22e605986d71172449a4d5cead1e8e3d148bf80b30082144403580cf115622bc88089290cfd06b603c83cb12de25c40d684ff9dca13fc77641ad879226ac033918118fe31840d6919113663aea8c8c47d01660104521c1031486464a8c0d1911ef108ae7be822b214e455c873422ba32a4664033918109823ad478680b3007a080c08188b7117622b446a80cf0ac208aa8c0c0671f5a3adc8c080410a2202cc06788ab234747e408151999e8e13047a2519580f225bc4b890d1213e02cc1198069231a464423e84cd00823c4c0b28103232745d444751919f6209ec7ce518d9e9613347a2518b80821b5c7ec9197095945c60208fd90dae46427a7c077136d3bee7568f4b1e8e3d1436b806b008246447ec4bf1929224a24d9ceb304f63aba4d5cf4b1e8609ec79f499ba146033a179c04d05e6266c75481f103ea460c76e8ee51de20e64101837517e23bac1068655093d266e17990d522e2001402681f103ea460c4d98557071208344cd86010cc2456c24f499b935600147be81cd1636025c0ae89b700d62f44640821f133631b45cb833d126624d461f917522d609548c349ab87323bec7a18f4f22fe26aa4d9c3991d6e3e7c7878fc31fa226cc1ba820d0caa33828c0ceb704063c3a8bfcead04063bea8bec9b902b945de4bd86fea2e7172c83d5171809a44a603c9128a2af01e44b742f3809a0bcc88dc6c1223545561f2855685e7435400282f300f201dc8ab90ac85e7013400280a902ba0bcc77690ad03ea25c477284ff84f63b82179d0d5000a45544dc915685df08dc02684852212127c347826512560bcc17783c706c200c427f80bea2cb36cc31a515f9e96131c7a3515783ea42c40f881cd1f0a11fc263806b1e963aec7bf8f1307420594059803d046606bc009d16b002545560269129897a1a3c88dc60523b53e167df90b104f63dea7a8c3c916422c5c59387db1f523e141d083a31ea1445e28891028cff19fc88151159ef63e7c1398f8ca1cf3ba42608ee6a1bb01d49014fbd9f7a3e7a3e3c7c70205436e7df8f7b04ee3e3286ad17b003201d40f581c2a1a7237412b4fd39fa63efc2668faca1a33aec2668eb4a19f19c485fc81f1de942e637784bca1633e8c2638f9ea15b3bb42638ee8a1573e342638f90a14f3bb42668ee6a13f3dfc2668f78a12b1b5c3bc908da24e4216889857ca0fb1de43b58fd69fb314448794fd3898e13047d84fd18a0a14442898fad1f823f3e36384a09f9b) (ReplayFast.packedGroup 6 0x28242d785ac92271ad4059804105520344851910291c70b740968069016601042888105116e47e4456894501a20c9c2bc48bd806e13e406e803709c6436a3e3c1f5006e13e406e81ac8e2719547a845d3a1e615ee5f885788aef138c2e94163808604ac05985111f95037601b84f9006e001442381631dc23bb477488bd01ba13bc77384bf0c1a15dc0a7857b1d5115de35991a903523aa42bb897b220212b40f280751dbe09ec2ea87131dc915de35786ff1dde1d743ba827b058e3bd444a8ee4852b1acc37f4163908e00dc25f800509de058c7bf8f7b1ef201ac36b86b30256449c4988933220242848ba897b03521abc37f8eaf1f021d740a782c7069e08ae16d810682c712fc3e38295025612fc45e847f172e24c449c893322ea44044bd816303ea2524850806911c636dc7d88f4b020e040c16d82e3000602cc7eb8ebb008e053c0f2822b15d61e4c01085ab039e3f747898671034215dc2be83830a0a1d744ce846706a5238e0fa84bf172e44044bd893322ea24c48508069117a1abc471814f020e040c16d82e30006244c35990f30dfe14143ae877503920d4c163846f1fc1244e7d98fb5058e1e241a748e3972e44044bd8931214222f477d89b30352238a0b1c1f500d208cc03a81e51efa058c08180b31d6a238e35986ff0eea207c760429591c604ac5cb893522d624cc8ba8069052a3e8c7a581d70742461a14acb97220225ec499917500d222f4357827b1f3a0a547d286b3020e0b1c37f82db0eba053c1a748e3972e24e423f8069046601d40f581e5052a09ec0b147c780d222f425f8fbf1f5a09ec3e38f9e8f2711bc3c983528f8f04ac35987c71d6e053c4cf88e312f625fc8fc8949020e15f416d875d0eea0d4c2378fc691c71abc37f8fc10eba1dd41638fc7112b11bc1aa47c781661f1c0d4416380ea079475d80b30386452c0b18f13007a225245cc64910611abe357876f0dfd211e27180368d5b114423a45d389de3eb22e8c75d0eea1d6c4238f9a8b5b20a47cb457ba35206a2115c4911412141428786ad1faa0b1c3c491a6816b465c0d44037816a01dc01b80ad0156011c11542959f463acc8b88f9c845725c48be41a980823f6205ad0d5016a06a4115803710423b8476f8ee507422e8a05ac1a9045600dc86a88b9122600dc86a822b035215ec05681190112252c5cb8939057a24cc8ba893121421b8c03586fb12ce0f3c5bc88d3102e0e7c12b82dd1b56369c14a8f97039e238c0818c7f1e12000c05a85d30ba233944888f8b0b5a1ae635c8a0892cf2de408382dd03ae3e224a5c8211e19244e0d491570af6208488a457b835208ac01b90d50af622e679f8b7903ae20847bb457ba1aa00dc11581a922ae15ec0358005015a053c08c86e3172e24c44998939214245d415e88b916f2155c37283e50f1e1a44469839f04ae0b6c3ad86690fe2115c426881d0791234e63f81ab18c122e675680b3020a0b8c7a683e50d5a1b047a28041222d15ee7a38b7903ae20847cf41a983523b84776857b04ee3b8a2bdc1a91dc23bb486a8edf045600dc002857b1dd202b408c827b1dca2e5c4998949219e15f43ba90be8e272034779457b80f209ec77281e50b7e02ac7548edd009a3b9c0e782030a222d8c75e8bb68353001486a822b035215ec4d58067006e02b408c815d008e436c0d680ab16f2073c3898f7f1eea3c1c36b87791cd2449c7c191010d6245da389c067172e24cc49a917522d6040c083800d05ba09540dc85d50cdb20347cc457b806e02b40a78119035208ac002857b00ce19b43898f7f11723aba389c005006e08ac0d480ad023215ec0a7866d16f2019c5cb8933126a45d48b587130206041c00680b304aa06e42ea880d1d7d1c4e03381030166075c759466d80ce3efc7bd8eb704f602cc7cf8b790206073c8fc8f0f128a01247e8899f0aed15ee01b80ad029e04640d4822b21aa3d1c79f8ead0ab701ac8608b96835308ac01b90d5000a01e405680ab023200cc02680470092156c0338b7918fe291c0d48a430166073c755455b9e963d14756917f016614444cd440d844a3202115c037000a08ac2068ee100ee25c448990e6881b08ac01b8005081a20841158005006e10348ab90e70d823b9413991551dc510368568171214d08ae01b822b00ee25c420680770156011c056855b02b91036115807712e200dc00289131fa508ae206882104550f2e02686c1094108ae01b80ad023210341e590d5000a15ec7a18f770e263e7c033804d0d821284282915502ba3e2417f82dd1f4a259c3b98fa704561b9433887090f163eaa2bdc40d079600dc86a80050af619b426088d31ef2460c67281d71f060e644a58f0691a715ec1d088d292970dd45b948d38af6075c8f18b748cdb019c0568fa103ae445408c814f1d6e02cc40d8fc708c208b48d188d28af700148cc8f3f0d82155c13983e51e8110361e5800521aa00dc4a590b1081a457a257c62b0cf9103605681190cda22f40338fd3009a15ec206814f2156436c16e8277020e45d449984ae8af7019c059810323f245d44a289330af6131c257c4af0baa25e22bdcfbf1fa21bf42bd899f8ce2207c7e34979901a3f6a4a5c0ad02323f4c02680ab004219b48af806707423d240a7840d03ae02cc08188bb22d606bc0b289790b8e183c0ce864b12c922f636c86e31f7d)) (q (ReplayFast.packedGroup 6 0x47458d41b98f4a1c220dac04d09d602a201ec043200e01dc023814f015213d401e40dd8d9e093201ec013016a010c0dc90068027010c803807700263b6c023814f09c602a2009c043200e47ac1cf80770a763cec05a8ef9016600f406e815509be25c405480ad0b9e013402581cd037e41247ef8f7308fa08c40338165002606d206ec0b51df2416c0908043200e14ec79d803d016601dc27189710bc63dcc0338165148e290a021c0dd0a763cec11784ef09c613d427c904920a2416c82f8043172e24c485090f30352141476d814f07420efc0e443a1858218a2117c0dd0a763cec1d08155029e416c2ad903903ea08bc82f85d1039e3dcc8bd804b0c5309c47ef45d19e763b6c1018b6304e2082c7ef843b086e172e02582488ab70e840aa905b045e09ec82f43a181ba094c8ce9039015a07ac7b983c90742318206ec4bf0ab6416c0aa919d207203741368fde81bb14ec79d85cb2092010c23e84bf0ab6416c0aa919d207202d477c80690466012c054917b00f23dcc82881650742130c06e905f11861b0c86c824d01660b0476d45cb897e156c82d8155233a40e4129853b1e7602d477c85cb1fbe06c4367852b1ffa442476d8f7307923bac1d0811d04062c0a2e5c4bf0ab6416c0aa919d04da40e22e1c6652399156e25f8253016a3be42ad905f045e0e74056903903d63dcc1e4812b0aef0e8458b422f9036419c29d8f3b016a3be408c814f1db619c4410903903ba118411785050a220f2c824455b897e131c2669051209201e402680ab077f07d41df453b809207c429d905100f2138c055453b816a3be4035853b023205540a7905b1db615dc2ad90071e9e430475c90628ab714ec0aa905b0aee02d477c814f1db604642ad4577898e130482f8ce5209114ee0f880490aee401c29d80ac8aef01dc052453b89de412427c905f09ea416c05a8ef900d61b5c25f9127126242840d48edb009209ec81c82711fbe0b041c58248877f09ec81c40b580e6052405a9049009a13bc05440b5829201cc05a9039077e07d405243bf877e401c2e1804b1fbe09c427c905e877f02d481c814900e60bd40fa882e816b170c25f814900e638d42e58fdf0096174482f853b0aee09ec76d900705b20bd434786f704c20934127905106b60afc15c841f077e113c7b9835300de162489380b520b5174627c85c28b970a1c136905f118a401a2e1c073029202a40258fdf015a172c82f88c5200e09b42e145cb850e170e0fa90388afb013427880a88aef1b4436c82d9200d14ee05b8047029201cc29d80a51fbe0b048ae80f701e606360c684370caa41aa29dc073029209c480382f5228914d629a86250a7513fe87884fd095718842a94301860226d20d7c5c3095503760b281d3035d00de3e486aa8007001401b80dd0006211c77485770afa3b7c0378077097e13e42778eed1dce1b5c35984ff1dca1f7477989610baa44048c5897b1d52079477187790dfd16b6133855689ff000c01b80dd108e155c27c8eed1e9e13fa2bec00301ba01dc01b84f91dda15f442385568afb1bc47a7892b1dc60ee41468ee48aef183401b43c191da24321dec579128e251485091010cfd0bf60358eb905c2475a166c16721850a7e3bc87671f290a56301819c840f0a7c355412d8c5218bc2ac400d820e1d7c0db4003800a04ac01b84f901ba00343ee800300d6001403b8037097e13bc0968207052a1bc45dc892b05b60ee417e90951fb60b347a542fd80d63e647a082cd820e47544b0429580d60b3414a907d0dae4232166cf911f163e5436b86b30ece462475c412d806e13bc006800300d6001406e84bf0ce204b440f8fdd1f763e6c36b86b30ef24624893422d8c5a18cc2aa400d800a04ac01b84f9001904b625381b8801b000c035800501ba01dc01b84bf025a36dc7d1800d040e3e4422e82950de2099449582db08aa0bf411683c1077a3f6c20f86df224e24cc4a4857d1f9a1dec4158fdc845b3d2c0eb8107045a235445d42959fae41f48428eb884571834052400d800601ac0028037097e19c47ee800d224e1b7c4028fda801b01ac06e8077126645d400686f104560992103c003094e06e406e412d800601ac00284a701ba01dc01b84bf0dae449c4988933220242848ba897b0d5e04b435986ff0ef21d9c3ba81b91f263e6c7ca86f104ca16b416d8f09020e07c48a58f40837301dc4dc412d89de129c03b8f9d13720a347c540b18b961292006c4a70aad000e01b8577052a06e44238db3000a1de4359812d01ba01dc25f85d10fba3f1436a86ff12fa25ec85091f9118206a475b80470aae1bc45dc826712560b6c1cf83b91e8e019c08080b10006003487981af0a0a143c0e78fc11e1e0b3410380fa8ba31bec1878fbc820f019c083429589c613e47df41b981ba01dc42389b91f19040e0d485110af503760818ee1006e037477184f904ee3bb2081c8bd000a037401b81031eea06e427c8f7e837301ac25f86d70ef2449c880897b09de0a547bc4103806e13e401b84bf117a00145cb893322ea04ac035810305ba041a081c037097e22f400280dd0f8e13bc7c58f910d662e5c880897b126a45ac499917512624284371812b0dfe1abc3b387751f263e547cd870f0b5a3c24081868b1355040e3b38f9500d6041c08182db04aa00340dc85d51f321bb42e845ad8086) (q (ReplayFast.packedGroup 6 0x16402a805120923cec76d84d10086414403280b51ee60ee413082db05ea3be4059811b23a102d60098ea703a202d4083905b1df20bd40a6811680871acc0098ea709a20a247ef828f20460a4481c827d200e38d41de88b50dee3be47b989a500be046c0e882bf070e025412588a30d9a42845cc90648073418c0098ea71c6a00e476d80bd03023f7c021905f04fa0a4414784cb200e40e4811861f20a1010e0c08fdf097e004c7538e35104240e414582792046401c0218977010a1e9482884c920b506060098ea705120a14090c5ad20bd02f60098ea7017a048482f81811fbe09bc1429007207223841c0c1d51ee506060098ea71c6a1b0c12781811ee6174404080428303004c75381d903a240e41c58f3a8243004c75380bd011e073401a8e3504fa0a441478289200e40e48118fdf02420084042808100fa41447b98ef903a202cc75c8f3b12620e2c456824903360a8c10080cc824313744d2868f049e09341c082b9216e107c1da8260817b004c75380351c6a060482881211df2017c08d80951146228445691f9017a417c13e8291051e0a24803903920463f7c30fc0850dee269426ec2bf070e092205ec0131d4e046c059805f09ba3f7c1379007010a02f486444dd8dd2004c75380351c6a1b0c12682a301a2141430f90490a22416c26e87090f4a408c13a9007010a010a30fc4d7094104860098ea7077a417c0909023118a174680382790b5b208481c43bd80fe004c753827d051e401c81182f506971bdc132418180263a9c71a80b520b6041c77c818120be09f4148828f0512401c81c90231fbe01f417a826104ca0ec41da868f05f3093c126838705930ae420f418180263a9c71a812120460534462900704de09e47ef90390d86093c12682bf05720e0420f82f908ce42ea090c0131d4e38d413a8281200e3f7c03e8042820f00d408d8180816b1b740328035026601048934039a0c6004c7538e3502423f7c144826f05020a1401c905f200e408c81c88c511c21bac77c8f73020e0b144d2808520a202d42d18123030102d60098ea7097e132426280b48303017c0c0410780263a9c0908fdf04de401c14090230512417c4628ef900be0a1481c88e11ee600e483182c90d82412409181d506960b6c1de815320b6133c08386e101290ef60098ea70512417c3609049050a40e4140902304de401c5758b11047e2c541f983e906aa47ac3819051098a2c6a164c0131d4e231477c805f11c23dcc3759063024607541a582db077a24ac1cf82c91142025425f870907e20d04575434b91c23dcc0098ea703aa231477c81230dd64324131808520a23be40098ea700be0d2c0a9905b099206021a5c34b07da2baa2d1c01303aa3a9a1ded063118a3be4042905100263a9c4708f730dd60b6c1de905b024e132475c893322ea041a1dec7a5036b13cc384412180263a9c11790390242401c13e8275036908be0098ea705160a440dad02320be0b04114412180263a9c71a812120460a3c0da412182420b04126915d0d1e1a441c089a5216e007c13182a1076a107a0c0ceb90083444404a40139c6a004c8118181207207d40208047045e138c27a84f920be0a0c13b8fdf200e01dc05281430b5a04861c38120845f01040238181207207d40099023045e02aa020c1812072004c8118041045f01dc8038277036b208482f40418082416c0c0903903ea13d4056814b1df204640da8f731db6004c81185bf01563cec02581cf007e3f7a020c0130abe060481c81f50082013427791188083004c8118edb027206d47b9904908fa010428883bd045e3be405980670b4601e403b9051200e130447145a3836a3dcc76d8181207207d400990230b7e02ac79d804b02ca3f7c11882a5110e22ac068422f830240e40fa81b51ee6004c03985bf01563cec02581cf045e3f7a1dec013204612fc27184f920a2417c0378779077906d676d801320463ff482481b5097e13d427c905b20be04e428881a90ef215ea0dac013204645ec02581b51fbd156e0f590fc8303004c811818104e6401a177c81520c90606009902305de060229dc9510c3d0efe366824e85df004c8118e3505de09fc7ef422b845602a21d0c35b08aa0f1a177c04b00ee010a114c6c3049904062d19142807f02cc152803f00ce080c06688ab116247e446a8101063208a2164c06723f223048fa8100845f157c824823d20463b6c1698535054a14445c441c984062bfa0dac28304d609fc82f900711c240e20c0c28d20bd04861648248816b416c82486c10021010e37586c312560994127892f049900f6457888e802702d477c8013097e010c8038077007a055405480471db602cc0258fdf046206d4824847d015a0734019853b1e7646740f590391ee60dc4101806702ca060201ec013097e010c8038077016a3be482d803d0152013402390490a6a3b6c2888121163900f60219007016a3be400980770a763cec08c814f1db600f482484cd0982058c82f9051115643242a691f905b6041c7b9403d802612fc021900700ee02d402689091ffa02ac82f81f5098e0bbc82885ef12e1004e02190071e9e418c03b80b51df2004c828806b1d7224c449990a122ea252401e8edb0166072482d8121020a0b6c864826520be1a3c3b381a90af24124282804d09de12820e4c03d1db602d477c815509ea) (ReplayFast.packedGroup 6 0x227e06089ba881b227c640821f081a0aec61585fb0c0a31fc63e865b0b42255c75a4ebb82e616ca75ac63917a207342118a49148a195c21f89bb210241ac06080e701aa037c0b9818318f600c475a8c8306561c6c2b3867312d625cc4af894f12420adc15985b5080a0dcc2324eb58c7229245228873106a20dc3e087cf0f921c842da86ab129e25ac339855f0977043c3a184bb0aad255e44f8c81043e2f44429885910b632146418657087e20d43ff916292130a6461f489f8c16103615d845b12122de41128c81081a2de4325843f1d6a26ec073906b1856108c43a8c7b02e603046158835106e1c643e085f30fa61f4463f8c5118fa168431f85b512a6255c476889f1d6f0acc203837c9d6b0f7c6288b9990ea16de3e98834881b116c4848b79044a320432582bb18560cac4478c8285770aec22d85b7121224d45bc8b99081939a62818e689d5f09648a64841888e21024cdc3dd220916de2db89798c163202447c87f22d116de15d821f044e2f444da8b1a857731b415d8bd10b6e320410c821d16f22c6c438c3430e2b0fe44dc45b78e2a321415d8bd118da10bc43e899b0c9220ac6418837187e230439c873318f6190c43e8649106a1f0441281f90fa6230c2f987d118a2318463f8c7d0852197c2d087db02fe21144df88cb129e243c102850b0b6d1c5615d8bd118da10bc22987151902223c438834308ea2c6c10a83f916f11c56636845305762f44217821d16360d0c4bc42bb98da195c15d45d99102265215dcead16f210bc3708b1b04463204441916905763214441882b118230fc2178ead16f2320c39c88c30bfe17cc6308c7d11a631fc32f85a10fb6211438a85d8928b25743bf8615128a265a756c8771d5710bc4de87ba81c3164476840d781c2035a3acc29b067204443ac845906113aa61ee833108c93a9e39c884281af035c0184e69821602fa6d5c6c723b52fc61be889f12ad2ee621e88750c9220d24cdc64913352ede3788262973310ec5cc4ba384de3fa24cdc87913352e6632586e0972f0fe42384a438d92093a15dc42f111e07ec33f864b057641aa504c453085e219c23b89bd9376195c1638836937321dc057482b885e0cdc41549b581ca26ea4d9c255075926ae1a2899f91021eee1fc80ae8767163c8b3419383260e5a1c1c73912b90aee21784530cc621c415d884d08ea1eec0b4838307660d924cec6610b1e192433e499b8e5a20da4cac3f5015d25fe229897990da11da4b3c883106d25764ca8842929702bc4a4c8191069251649e851c926b2de41108b1a92132f44636821716f1238e1ac8255121a23d41734847904a1f6c1ac88469187113c46148d5889e10cc461c3ef08e923062268c3e917b31b445dc433105d22c620a82d0911f114c438847683330664835475f81961d7a423c915108920be19e882b88a211da3e3c64b1ea11ede3ed88408f1f0d64485475f891e1dec3af851a8ef7109c31f80cb0ecf05fc102475f9282233a38ac95d13891c0e366824a8dc3039410846cf889e0f9c83746b980aa0922357cc3501962f6a345c6c3049519fe32589008c5f092c124868f002a0992314c44f07da11d230fc04b0499177e2d684e5037e02aa2d6c4e522ad13a636091b08413013c0d181fb041218d21dac07b20e50c062b583b48087198c42640398b5e1ae2009c043007204840099006824301f4180401380263a9c13c827d02410ae648588e70565010e021900700263a9c15c827920711376028824c876b46a488142b990420ae482f42f98d9e13a215cc043200e004c13e8ea680870ae482f80430b590b1602a82c48087004c75380430516408a164c7b706c90ae60098ea700860a3c811422f80aa1b341c8824e8303014c24f404380721bc477c80131d4e38d417b826504c6007c00a80430f1e417c148828920723f7c1da83b109ba107c15c87150541010e01c82f70de2098c0098ea700861a443ad866908ae2134117905f0d860602117c03905ee1bc4132801504c6004c7538e3505220a2481c8fdf076211bc26e82c90699010e01c82f70de209940408085002a098c0098ea71c6a010c82f8291051240e47ef83b507620be2021d0511ee6004c753805f0086208481c828503b23f7c1178edb006a02cc08d809523462282021c0131d4e12fc26280430e11176e31a816b0b5117462f184d512e1168e1c6824e89d301648ed44a38a7a11ae2ef85db0c690ef62e389ae80231b042748010870f015c8b9401180a600421c0c54b09450bbe4a488a4858b1b0c15fc38b049d041e3d280bd89d21c2205ac6e90e11010e36090488073418c0098ea71c6a00e400a80330086417c05e80b51db6014c028804f20923f7c79d826f05020a1435d9007204640e437588c5134a238477c846b058a3dcc02f85a3020e416c09380951146428450485af05dd041e0a987a506a902f600a8019002e004c75380bd20460afc82484cf020e1e9482d42bf80263a9c4d1818190423f7c1429038820f12fc0098ea7098a414437488210e1240e436182851fbd02f600980bd1d4d02d6021905f00263a9c05a9023017b0a2c2d640b58086417c019801500263a9c2e880131d4e23148648ef905b6017c059811b23a2414405a809523f6228205ac0131d4e15341c040438066005400b80131d4e09f4148828f0512401c81c90231fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x41be34a848520de0aa453b8515049a36c2837c24d1a8d29ae0fe81ff14d629a40185067854e351a832c64f087243b2831c2271fad417e1c6824aa0b721cc21f86571f8a20dc3e487d4a0a308e411b8302a09326ec0278f82a08f087c1128ae8a073197441281f90c7a243a1c8c3911f71408e14e8308a00f121424485308fab1ca439086aa8f9b1f343ea86aa9fbf196c32e8d0888031cac29c42b78d960e1c8ed80ed04250ac615b840105613f6e32e8c789fb32c647ebc21d179d3f5627e85389fa7410474e84c520953f463c391a69f9b133c2668ea49d2f411474b84d3208d3f2632888750fa23f127e3c10f0972155a7e2c43f10693b7632b8edc9f07195c7c14fc38fe2115c7e0c66910993efe205840f1f593e7e21183131f3d3ef632b843f10e620d27ddc657087e21cc41b4fb98d9a09427dac65720fd141e30c85070b653ece22c830b8fde199c4264307861610541834eeb831e3baa7d6c1110e960d041844fa590d21fbc8b1468d8fde1a327d0c3111f3f0a641594f9d8e5614c27c9c74908b2213a7c2c0e713753e0e21f906a9f0303044bc4f7b887e3dec4dd4f7d864625e27bdc52d21bd223e324888e9ef3039c1064f738c9245a27a6c6f504c53d2e18889789e931c6477d4f47815e3d16228834e9e870fe479dc87708e93c3e2138327047e0ada786c8f111cd3be61fc8ef8881b0fe42064efb886620da4b3c6490866259a77cc88308e93bd611f83789de310b41f984749dd301f41304ee1862e0a6438d80cb05653ad614c825505cd395e8f58556990b23ec1bd450388a6219c23a40bf8a0602fa641c451067a11c263ec56712b93186364824c98a311ac2ae4c2b8d36463a3dcc7b90b512f4618b83829637242c47382ae94931f4c1ca43b38c960eca522c3f508e925e6213835907a608fc1bc8eb7056d23fe364824a91a71fc442648c184aa0b9245ec431118521e643690a88a43147430a8672881b10c423a42bb857630ac290842b17a2109c6288657081a31b484088c1190221e445e8c7b07ea10cc057847108a23ba2460c43310fa16da45ec2bb185614842158bd1084e314432b840d18da10cc8408879044631ec58d833d1dd216da290c40d18da21dc2904879881a31b410c822317a22c6c30dc0e7213514862908c810c36103463684330ca620d43e888c30fa631f46308c510c720d6445e8c85104a112c47f887916f230fc1fc86ac917b114c7794879857630ac14c85211902186c2068c6d0866437c3958c830e32194c41a88250cba215439c8843137e25e444880c103f23ad2290c61b081a31b421990df0e56320c32988350e5e1c6415d8c2b149229142908c8510f230fc46082991dc2230c2f987d318c231fc628865f0fb6211c77881f9137e2f444af909b01823b7a43ccc6d086622f42288475086620d42f98b1b086630ac46187d307f231441258b79038a02b411f88d3011e395a30dc40d18da10cc5248a4518f621e44df861b1902148443e8649190a20d446185f318c231fc32f87db1de21144779c81908e93bc661f88c11dc22112777c451067e11da770c73922d2320a4a1c2b712133adc1bf461b9de232144128eef18fa18ec43c88f3081a31b421982bb185621dc4618c61089623fc5bc83f9015e11d41878451187e0a6430d865717a2087458d83491906095439c82e68c370aec615840d18da10cc43b863b1dde31f47788c85104a230c630844b11fe2de41fc847508a230fc14c8ee1106e20d438c87c10fa6242462888e711d60d64485895103f2186c5e8906b02e616d247fc40d18da10cc43b88c318c20aec615821904462f4458d865720d620bc41a8173187e1f043e9829918a20d641ea88f786fa23dc47f890b1286186c2da4ef19dde31f415d8c2b1dc21034636843308a6219c23b8475079e230c1fc83f518c22de462883590432088c0be823f17a22c6c1bc8657105e0d2447e8837187e320c47687191dbd3bbe2068c6d08660aec7788bd1041e2de41118b1b08663bbc7728c3e9ddf193c2198c2b05b63bba778c64f057630ac2068c6d0866087458d8ee71ddf3ba4776c7d110693ba661f885310f6219c6418c850e36159c18b87390cba23044ae4ee788663b9643b882e90f31034636887710f13b7e14c8317056521e647c840d18da10cc15d8c2b10f21c6438d88371066320c32486570f8232045e8821d04322c6c5bc83491dbe02ba43cc95f11960aec6158ee1081a31b4219890910f220d432486570c9e32045e88c7d04321dec5bc83f318a121e615d8c2b081a31b4219895f1dc2242447c87c11dbe2de443c86490cae320410c8bd090f30aec6158ee1081a31b4219887912f23202770c0c101963ad64dd8bd092f31f0447c895f081a31b415d8c2b12120f3c76f8b7904322f448358173071e3ad462848798f8223e44af88cb086621f443c897917a2032c321820512123b7c5bc817902f631448768c7c9dbf0f3c31483f318c231441ac823f06f524260578475061e114448482b292f310cc835817312f13ad675a837d061e0d6423b844f18c125e63e0894f0fa217cc63e8c7f0c7e24d62d085b4881b103449a8b1b044e25e276ec43f106d3b6e325888e9d7f13f429848798e321c6c41b88791905100e2118eb51236119420284031d7b0acc1be8eb791f623aa75ac95f11f23ada4abc43f041d) (ReplayFast.packedGroup 6 0x205c41c450f8a1e022435b90848e1b104431388388d6f104420e82d50c4e1b0c14586b720be20e235bc2751b89143e14583b70dca04c405e8411083a0b540fe81ff0242099449586b713461a2c287873f12ee0fac25f8d6d1bd61b4628a89128d6f20846d6450f803a104420d80550d861a2c88e83bb0f960e5a1ddc41b0c621c2c39d43b7817a006c00e8411083a0b54319862d082e189c20d863120d21adc18283bb05020a3c14586d1076e36ec714850f1bed1b4620d86311a8e356c6a7850f8d861bac3858762876f189c31980bd0c5a18c4834841d082e1adc18283bb05020a3c14586d10a720c24019801b003a104416a8131076e1c3428a850e8e1b0aa40888b2a876f1c3470186b5076e14542628989217a440a386c6dd08fe0aa438686eb0e3e36b46f586c30d6a0edc28a86ab130a29cc3d789748e3f1bac20d863111c21c2c38f86c30ec71aac39dd05f0f7d1c7e31684a70c6217a46d88d911b7a14542ea8cb68da3006c00e841b0c6201646db871f1b590eee20e84170d6e0c14313862d0c6618c483480bd0036007420d83bb0da212345c4828304fe34d4694871f8dd61b0438586ab102e1efa368c3bb1a360aa4208841d05aa02f420b86b70612357c3b1870d05b618cc31385391a5a0edc28a8985131a044459591b920dd0eee20e84170d6e0c2408880bd009a104420e82d51abe0eec5c4828304fe380c1ce8dea8777107420b86b7017a012c6f286270c66013429c80490ec61c3418282db0066104416a862d0c620eec6a383b70a2a2614595898d02721cec00286dd216645921ddc763050609fc1dd85151ab60e746a744978b5e0ddc65443bb8d6a1c340fd8be50e3e26144c4898b131a42f444b873b092e091436886db02fe24ac6c083bb1b1d357e31981fb0c4e357c69c82a9009a012429c8e071b1a14546bb506f883a105c68d8d31027242cc6994b89971201640268d22971334b40258db094fb0ee48b747719aa613146a98d57099e15146ac450f9bf6151428746b78ee21adc53e8b88994b36c42628db29713348c842828f04ca1bac6db4a7d8d6e1dc48428281050609943758d348d6f1dc435b8d47050609ac6ad90c91a951e360ff906e8d6f189c31980bd009a14e4208841d05aa1dc453e8de5009a1d8c35b8db10a2a329465d82df063636943c68b2a8d6f0134141826b0d6e145470190c91b8d1ade13586b700921d8c386803303f632945f2871f19760c6c4c58b2b112e02743c68245171205e46be4a7d9b760a0c1358a7ca0cf07ec6bb4771817a104420e82d50c6607f40fd862703fe268c02a85390ee2381c6af8d8d0a2a0aa46bbc20317c929f66e890c91c511dc6313863303fe07f44d18539017a012c0198411083a0b543b88d1b04ea352c13286eb051e356a3b8c76305521dc428a86b5076e329465d898905be0c6c85e8b2b22061e3469284cf0b22372a3c6c2650dd616443d447719a5a09d46e382650dd60a3c70145e193020bce2f083c6817b104420e82d5212a02f4208841d05aa07f420b81ff0f1a1dc46f282f3060a08dc517803094d70a0469b42f39bca42340fe81ff14d6419c1798e3105be373c463c237118d0bce535908d0c6607f431681ff0a2614546bb8a7d1c3e154c16f848705e6372a6bbc63303fa18b40ff8d77046e00c4243855c94fb07f40ff81170b22162c84f80310d2e29f42509072a13f121453f90738ec6381a833ca6b03fa07fc6ae8d5f0ec60b7c1708d4b1a8208dc08b8031090a29fc2c8850e9bcb37948338d5c8ee31e3405e8411083a0b5431981fd082e189c0ff85370a7212140188237060a1dc46bb8a6b1bca427c6ae4de5854a0aa46dc4d779aee0b8416e8dd09aef18cc31686270c6235a416f8d768ee307fc3b8478d817a104420e82d50c6607f420b862703fe378c6a68de51b52428c15585370a7212140188237060a370453582e31ad61dc62c28116817b104420e82d50c6607f431381ff0ee2378c6a690731b52428c29b8539090a00c411b8dc10d3e1a5c1388de10f1a02f2851cda9055607f40ff908d0a2614546ef8ddb090a00c411b86971b821284275909b84de349a839c411083a0b5484a47718822107416a84170ee241cc85183032135427e6a58d411a8e0b741538a6aa1371dc431981fd0c4e07fc84f82a914d60c7484a9081214e00c453e878d0a6e426a853c6330c5a121c53f878d0aa942560fe81ff2129428e8398411083a0b543b886330c4e152429b909b213f352c13582771a8e08a46ad509b83fa07fc154908d0a1e144c4d18dcb04d60012444c4bf1111425612682350d2a00c2846c1fd03fe29d453b80308a1f4234289850f1aa542366ac85151bfd4216842826b05023492842cda504ea348a840d081050609dc6d250819b6e09ac6e650738822107416a877103fa07fc6e79073006208d484050738822107416a87711b9e41cc840c26b1b7141ce34a824ca0df052c08b47718c6607f431381ff046e00c424286950a721dc46ae906f049a36e2837c4851c0a1a5437882a514ee144470e82831c4e1e34140870909ee34da3b8c6270c66121429c906f054e29dc84087711ac70a0c6ad47718c4e18cc2428539054e29dc8408d530a1e3564208878d14fe1dc48398d62a1030a9c24284110c4e14542898dff0506380c3c68a7f0ee23834839c80f1071)) (q (ReplayFast.packedGroup 6 0x13142e28e128dab12fc70185c58dca1c22033c009083a07f420881ff00ce1b543ee889713460b3c2e248978a86235c26884cb112d235e69884c31a591f76033804103fa07fc48989a311ae238236ac06703fa07fc36a87dd1346244e48984d109a637fa489cd33099a34b23eec041051e238236ac041051e1b5447080408dab019c020841d03fa105c0ff89a311ae34b42618d310a8a0c2413b834b1a49019e020828f00cd171636387dc8af7171424e413f827e04c46ac40678daa25d40338d3900821da44898d2d1a3615ec69946d58daa019c69c80410ed2244c6968d1b0c66189c4c28d330a66144409c816116a5261626d82ba8dab01040338d390ed2104420b877712ea1b5469f847708c631da4bac58905751dde319862d0aa51b56020881f051a34a217ec0b3023e0bf2033c9131a36010400487770f0a09dc1468d251a521bc413281210e16260c16d8d1d1a7a3484059811f0daa019c4ba854323b234c24bacd1b1a3a047c69686330c4e34cc299815b0ef214445a9492d80d647623bbc0091a36244c69680411a7e24b469985430f0e34c469f87770c5a18c413b828d1a4a34a437881210e16260c68e8d3d1a4217a408f85d516ae162c687492d8eee15ee0d48511027215ea489c04103fa07fc4d188e18506348a46bc28f0081225e2a18dfa8fbb14a47e846d183fa07ec02a819c892f1c3c88e406f851236a2020c0bd1bc2353424b86d11bba1b5c0208d27009a012c6ed8da909860a1c13888971bb237046ef81f50fba06a453e8de9124a365c880806f0baa12b2020c03305120a44265827d00ca36a46ec8dc100aa1c2c6bf8de911ae07340f68d97025e01044b048d780ca00cc0978a7d1b2e25840e880408da3125c01980bd1bc235343688d270512235c6d480551afd1b463688497017a37840048633083a104431684170c4e013402584e3059e36a414382711bb237040fa86f7015a09948d088b31f5a156429991a691af07f40ff8289052209f46d48dd91b82268c45a873b0dee376c6cb826509a207444598ddf035204cc8d748b3883a105c85948ab83fa178c0e146d1892e02f46f080090d8e1b2436286d08e77019403180611bba370445a8d968da336a46ed8de70822189c20d86310512349c0248d7f0b9a0e6c2d7837718a9125e0fe81ff0e7600c434a8496857f0a441448dd9057e36a224bc6d1017a378400488871bb607fc0fe873b0062121c6ee84c3112e349c35a8291051209f46ec8da91b82125c127473b817a1cec6f0489789ea0aea443c6c709ce1dce29484a08da302f46f081fd03fe1b44018873b846a08dc38fcda904e23702368cddf1a9a18cc31384851bb614cc35dc51114991ad60fe81ff237d143e2bf8708876f18cc31686e50dd2154a154c4c1057502f62088627102a206c41a409d83fa105c20d81c3039607b41e24009817a02740048ddb00b201346d48d2705120a146f0824590423762004c09d1a9a378c05e8411083a0b543198627091a1ad428a8539048a0aac6d480551afe012c693848d006607ec313863105520edc8818929125a22bc454824b0d9a379c2e685af19ce303c062817900110ede268868b1bc10aa60258d2700aa104420d82a909a237844108815072d0aa602a8d7f0096349c0199103125224b445788a9055204bc004c09500123f2a154c0551afe012c0ed8d26848b189c319848d0a7202746a68de30822107416a85151859027605e8411083a0b543198627055235741db85391c0a143c69b804b1bca36e4368809d013e05d470e84f70506389a0bac1390a222caa04ece17009602746ba81751c3a14442608cb282eb07ec0a5817516522f8c0638cb282eb36e42618e27073a09fc6fa409d9c2e012c6dc86bb046201246c5847d006607ec059811f00d6080c57f80cd013a22ac4598b5d110e235c0ba82448da30aa4208841d05aa02f41db8e050a1e34dc02580491b16379431386330a72357436885431c3a144483346d1855202f42878d3700961b446dc403f839e00fa368c41d082e09ac13f82831b9e37d471386eb04ca139418481f52341143e1548411083a0b54287828f1c4d143e1408db90d8609d4145824b1b9e37d4375849787d624aa1dbc059009a29ac6dc40d18166047c06842a98822107416a80bd076e143c24b82a90c66189c368871f0a6e34cc28981390e751c7e2878411083a0b5405e8497055218cc313871f091a145429c8c2c8e3f104420e82d5017a0edc28786d1092e0aa40fd8d2d00ae347c09a82030e3e2bfa3b1c27f050634a44108d348e3f15240ab46d1892e0aa40fd804d00921b445c48d83026a080c57f809d16ba09ac13f8283039e371c6f58e0311c23662368c6270c66013429c804900960aa428a90671af61b446c38773197609ac6be870d8de23eda368c5150c4e18cc29c84f50a8632cc6c284c31b12205438644979a36013402580491bca351c1418d5b102a350c6a38d530822189c20d86311ac20e6c2e684968a1f143c1db828f1ab61b946ad8411083a0b5413a82810516352c6a38d4f12561b0c1f5824a8a1f0edc05e850f0e3e1d8c368828f0a9235ca368c28f0da2380c02c87af850236da368c131098a1b423b1c543051e384a38fc6330c4e14dc287813105520224208841d05aa1c7c39dc16116551c7e289828f1c35143e140850e8d6f) (ReplayFast.packedGroup 6 0x121c018804b00920b3c6db8d89054a419a177c1210c6618b4177413180ce018400486330c5a04840988d5b05df117c2aa41318082019c0308121007a08dc31981fd0c5a07fc098804b036b00c4243855482630a0c6a34061826200f40338237008207f40ff80611c361ddc2438031009605d6141800480c300f403382370c6607f431681ff00c2012c1774061808200f4033813100c218cc3138237048e14cc20e8411082e0b3c3bb834b061206d417e811102e90bf670182831b610bbe018815b890e154a030c2a3027e01840ad413f80964252030c237048e04fc03084cd1ab60a946db4061846e091c09f81fd03fe01841778487006200cc0da8139054a14446db907d0ba506d66b18d46826318cc01e8067083a18b420b86eb04ca24ac18481310aa5056e6ac82a5000904fe09f8d528263105c20d85ad09ca46841f881bf12e9019e01e804100121074208841700ce04c4167815b036a0c143bb90810d7a0edc2d684e50e1217cc3ca847705fa0c8c61142fd8c66189c5408ccd19a2091c2b08533199d06d6020813103690bbe319862d0c4e18c46ab82a522c9056e09880412102056c0048041007a04c4208841d059e42041db86bd082e1ddc272831906221c243ca84771851091e0fe81ff090a0134018423190c220d20dac15b210105de2608e0282b70024208841d02620b3c01e86bd076e47843c190ff09e21c2209fc2a51b6104c603381ff03fa268c31986270a6608d401e804b006204c4020813f1aa6352c26082bb09f209dc6ad413f83fe07f411a804b0062268c35d8dc7027e09dc4108e02827f09cc6f54131890e355c35d8dfa811b08d4025803080cf372c6ac803d008207f40fd86270c6207fc13b826b04e6386c0028df1046a268c02582c508f200c46ff8d871c4217342d78203144d01862538776807b0104033808d007a02f403040c39c0e35bc0908dc680c318cc0fe81fb0c4e07fc6ad8d351c36384c01a813f099211fc032806102620a946db8235134614cc27d8e0318162acc55b80c3006201546c4815b1146025413a828b039a07446e6898b1be5056e85090d902ee1242098cd5b1a6a386c709813f00c2019426480350c6607f40fd862703fe0a046db8235134614cc27d8e03181632cc55b803100aa091c6c48ce102f205fc04a87e1092101860fe81ff0a222624701403d80ce01040fe81ff036a34d44c4804100ce02340da8e1b007a38a43b58d35027e356c0ff81fd090e04c411b80310066380c2678511050236dc02a8d8902b601846ce415b916a2632030c06103a20bba01ec041011a019c0da8d35027e386c6ad81ff03fa121c0988237006218cc0fd8627007a14cc7018511050236dc02a8d890242056c1018b0680bf1f2441a403d80121c3c03381b51ab607fc0fe8487026208dc01886f7011a010420e84110c4e1b1c4d1911d059e36dc11882a5007a1cd43c281a5083618c417e403d80ae362469a813f1ab600cc0fd85050936153c0ad8d73165a2bfc4eb805f016603440bb803c836b04c400481b508bf1af4243870f223a106c31891eb0fd60bf63e487be836b20840da42ef8af20bbc04a41b5903604c42468b53011a18b431985590ee2189c29980410822105c4278473036a34cc69c8d2d1a5234fc288845f1a02432c17e41b5882e18b442786330ab21bdc09f81b521962cac857811116ae133c6f88e25169a388a5abcdeb1c1a38245a6c45f107a2d323b8c7711a352d4e27082ba92eb1fdc1e3448d808202340048131082210740ff81fd13460b3c4ba848c9657105c20d90cb0a9a0f1a4bac1ff03fa268c26bc82112e91236316863309ae15644b881ff03fa121c11b8031091a1bdc68d8d331a722e2409c82a5069647ac27481110f2a3e943fb8d3f16660bf641e8d3c82630bf46928131008209cc594c8211a51244e35e841b0c621c3c355881710161efa17ec131008209d414588211b8906d670f84cf1c0d04c60338912811b010403380bd1a6a023420e81b5082e1514184827506963732046c067017a34d40208d5b036a10740fe841703fe384c17e8305131238a470986dd1a6a04c401a8e03098a0232539c1fd03f601541c581f3033502360329127051624e46f988a9012a07340ed81d51b1202346ce498d851637ca4c5ca7d1b390bf603380bd1a6a06d47148d5b0082262c70184c505fa35cc3ee82ba931701040fe81ff1313268c3d7457b89ce15ea489cd35122601024c2cdef098a37aa4bbc6330c5a15724bac281051636b23eec1ff0b16045a36fc41108361a2c84a8055072d143e208862704fe34a41ddc81d102e20d20dac0090f0e06d41dd86bd1fa21b9428743bb801206d40338041077634d22e2c4c512e90e4602a839087771c3c13a8281051637346db8df3046e1bc436490950776007435541b58012019c020841d08220b3c0da87dd1ab61e1c36485c50dbd25d62a18e128dbf1b7c378891384ea373236fc5431c26019409889131c5a1b7c13a8dcd024209946b982db112d244e2088627100a200e3ff88348fbb104420e82cf0fba00243c3870f0c5a105c401881b1099200e372880309e625da44bc0b323b1200e20e84170eb6152418147dd8822189c36ac8030ffa20d20dac0670012104420e82cf1a6a1b943648787036917160ff81fd134612fc2a186d50b8a34d236ac4bf0daa))) (q (q (ReplayFast.packedGroup 6 0xe5c12740d38abe18cc31690f701a50b16028863303f6189c0ff80fb01ba14c2069c0631aba014411a855f0c6607f431681ff0062121c2aa80631aba07fc028855f0c6607f411a8031090e18b4090855280c7157c06086b71aea034c0318dcf00fa162400440d38ee6174c69b855f0c66189c0608537097e133c0d88e0480c7174c69b806304a61dcc01a81330d6e35d413c86bb1bea0b146c580d300fe01ec70b8d9f03a20254450910112c2202c71a40d38ee60b146c586c30ba634dc01a813303fa07fc4d18e050a22080c0ed809511464284456803901a638cc151905e8ee7174c69b8db90ee61dde1448e268b130bd403e89b70b111dce35b8d7501821dcc6e788c500fa00f23b9cdb90ba61dc61378d368ed709bc6e745d38d6e35d42af8633018218b403985d300120bec17a81491b9e154c243808d1b7209c4713876984da0e746fa476384e2389a046c1fd03fe023235bc7630abe18cc35b8d370c5a03fc27185548ec7157c3198627018214dc35b8d370c5a03fc2aa87691c0a144403c8009090e15643b18dcf03fa104420d863103fe1dac01880490096362c6dc82711c4e0f9435f8e33073617341bb85af19cd1dae34b8ab507ca1334713476980f2013412384d90d2e12823b1c6b71a6e03fc2af8633018218b403b80091e9e156235bc0ff0abe18cc060862d0d6e1d8c87a803c8ec71adc07f855f0c6618b42ac80ff0abe18cc31682f70922155235bcdcf04f21aec6fa84110c4e1ada35dcdcf04fa389a2e9c1ff00e6223400445898c6618b4248855288bf09c4691416382c61e7422f447984e2001209cc1fb08f207ec09c445f8c4e10444a4416382c6117c01e807f0c6618b42a9803d00fa01cc152879705f90b866f084cb1bb9058e22f841d082e0b843cf87970f360c242c482bb0ba6164401e80150082467415286bb1bc238a40b18e2e8d77134414788871bb5174e01e8d6b1ae6174c14782a48ba701ac03c8d6f098635c22bccdcd05c638a2275c4eb143627c41128a2889d728f410b89f2892302141a5448d91da2472170c2e108bf117c3c187870f1200f4319862d091a0a9487a82fc891b18cc31690f888f32bf410f8b2288bf1e243c1803d00fa01cc17e82a488bb105c20d83fb101a0f3217ec2fd1b820a3c6e642fd84ea09f46f042e18c6618b42ac42df85163712152c03d002a349c1528d1d00fa0bf4208841d05be0b54114908485bf0bf401e82a51a3a01fc03e807b1a4a349c20e841704e634a41db8d39060a0b7c40582e0876f008c01286e512250bf601e82a51a3a01f46928d2704ee34d2177cd31098e235c4438d3285c334846928d310c5a105c20d86311a7a0f342f485d507523322152c0ff1a36349c020841103f6105c0ab8afd0ec6080c6918d1f14e611c4694845d16310a3646b8d3482771af43844041807a01046a6812f023a349c0398d6a808304ec09a81291a3601cc6a0403d801200f4030806b008105d63b48ab882c7118c1708b3482733f645a441319aa6356c2618d56823f1a5434b803080d71b1c02684eb0ee501060358041026200f409c80490096047c035806100820a0c6a38d7b02ea104420e803d00960b3c020813504060aec04f816282eb42040ba88b30695058e0308041001210440fd841702c62bfc3cd832308ee2c1209cc11f008207fc0fe80310d2a121c0358061007a13d409c41c99aa637ac101838b1b0504e613b828d0d6a02ac15d8175049e07242618dc7027237aa0e4cdc9027237ba0bac28305fa130c6d9413987d224aa08fc03d0272091c08f413980d60104098c235046e420208fc06b1ab6018401e8041001210740fe841103f607fc09887870a9235cc09c8175059e36dc08f82a51b12284c024803082eb10740fe81fb082e07fc364804b049e1ad40188a2b063a0cc450b8a1d06061b3c495411f823e42046db86f104fe00fc6f989831b39058e01e8041083a07f420881fb03fe2c344e7832700622bfc02582ce8273080c6c4804903e213d4055413180d600f402080090262058c20e8417061204e20b1c06b1ab6018401e804103fa07ec0ff814b02c600c4054857f0b1227541998a2b018e2b120b1c03d00c2052c0358d5b00821074208804b00920b3c6db8d89054a04d40fd81c88273018401e86330c5a1e341a5855c826338a4701841d03fa105c313863103fe373418282df210209cc364804b049e37cc0188479071638ac2e68d890b5e2a12081c2031b1101ae030803d001218cc20e862d082e1af43cb84f70e121b9437586e9060a1e342ae406790ee11da030c00900ce0184035810305de386a081c03d00ce01ac03086f10082002449581030d92012c127828d07d637c2081c06b02ea0102035c03d00ce08dc12383b702c601ac061c4c7099a37ea035c163076e019c03086f104ca0b6c020813102721cdc01e8237048e094c0818dfb01861b5c0358896820707fc0fe8067046e040c018804100c2048409881390c66189c01e82470a6614440ae89e4820701041db87790012019c01e8237048e018417781310272040c22f416380820edc0048067007a08dc123806105de048409881fd03fe121c018804b0092117c0d48929115e0a0c6b381631af5117e02582fc876f002403386330c4e00f411b82470a6601841778121008204c420e81fd082207fc7018511045a) (ReplayFast.packedGroup 6 0x387403284f31c4e1b5c00480871141002601f80631c3a13cc71380090026012c69b806500aa362c01984bf012a1aec14881cd03a237d453e8d9e8013004c0258d37002a01440048d5d0232046c4468d748027018c70e803f002613cc7134013807e018c70e8013007313d469b40138df6004c70b84870fc21aea009c05b1c0a00ec37d803f097e018c70e86bb051e0a446f18df514e6362c0098e31011a38cc01c892522023ae46ba807d05ea1f72046c6cd0b45004e02d8e05136e1bc417b808104c6443c6cf839f002605940e89184810f440426c405b80c63874273803f80b6005401f8e05057602346e780871aea01fc0398106810f02346e782bb007e381402d8015010e367c03a8083020f34dc70b84cb1c4e466c3b88ce50d82174a043c0ff011a373c01f8e0500b600540318e1d083a104420b80871a6e041c1ce815102aa378c18182d505ba03746f28c22873b069c0468dcf007e38140318e1d03f6105c20d857d015a357457e82031b1607bc6fa83c30aed041e01f8e0500c6387408c857d023a3572043c08d034e016c07f8089010e00fc70280631c3a041c35d86e90f4a13a20dcc3871071041e04686b71b9d023615d803f1c0a016c00a80631c3a021403b8e171a6e132c71380110d821bac083841d0822378c16a8281045236e201fc2bb00b60054012803f1a6e13442628e271c2e1f846e7877100b6009400a87e11b9e1ba40318e1d0d6e1b0c0dc403f80b60054319841d082218b4039807700f201d46ba8dcf1c2e130c713803f0d8608a404682d507ca1572046c0631c3a05443c2839d1bc609cc6fa403f9b3e018c70e8dcf1b7200fc6ae81510ed100fe6dc81fd082207ec20d803f1b1607c40ce819b0b9220841ca403f823a018c70e81fb007e080c6f1815515f9016e20881fb0836016c71387731aba00243c6880b1c0a02344468d750576134469b8049009646746c58db91bea0e4c101811d06e22c02446c1ff022e0bd46e7827d04e234dc0258db8811b1e343b9800900b6389c0ff808d022e0bd46e7827d015234da046c80b1c0a1e343b98d5d00b6389c0318e1d083a07f420881ff0576130c2688e171a6e121c2a18031011a0b5c6ba82371b9e10740fd84171c620c3417189d9142a0314534480b80b6389c0ff81fd134636e4242880b006208dc1388dce901707fc0fe89a31b72016c713804d051234da3c6c7730012016c71380631c3a07f40ff81551a6e0aec2688e0513460a246dc477380b6389c0318e1d083a07f420881fb03fe1dcc0a881531a6e0aec2688e051346014c295878c8ee7016c71380631c3a15f47028773008e34dc3cdc4d105751dce02d8e270ee6385c24381fd03fe1f840188dcf046a09c46dc477380b6389c3b982ba8afb014c2be477380c6387426584c31a6e3814023857d8a5644ba160c41d082207ec0ff80f501f20144168405b80c6387402d82c101a634da160c05b0afa373c13a826f1bc636e402882c1212915f60318e1d00b60044702841d0822105c313841b0c621bac132857d090e42cc3f087a502a6014402787091b72362c35f8e33073617341bb85af19c6024459d457d80c6387402d80111c0a1d8c70b44d9898a449a02dc57d1c2e018c70e8545090e136437490c500121e940fe841103f6106c0ff84e90e121a5c35f86c30062016c41085fb0bda0e540cf44d980121e9420e8411082e0554056808d09b20b5c2cf8ef906a915f615d8009094e1e6c6e780631c3a22340a6857d0ee634da2bec0631c3a00243d286330c4e15f40568539101522360318e1d00121e943b98d3702aa1364056880b8c16167a3b9c1fd03fe13143b98e048f3718cc31688c5233e15723b9c9a30ee309bc6dc4763898a0aea26cc7a50c6610740fe8411082e189c0ff853913461b0408382d70dca1bac186834e81a7054445f40638c6618b42af87630aaa018c6ae877100a612140698db90fc2373c26c826b1bc513663b880631aba014c3b984d903fe07f4242807900621a5c8ed86b5097a053c2f780a68ee734dc3b987630f351f860fe81ff046e021401847718ec61dc43cdc62d0c66157c2aa477181a6157c31386330a62018c6ae87710f361dcc69b479b883a10440fd81ff008e053c3c6c2d101f51dce3b180d31b72157c319862d050209bc6f18dcf010a1daa3b8c55f0c4e18cc298876301a636e40318d5d083a104431682c5225e0b4400a80471a6e09bc6e7876b936e15623b1c0d31b72018c6ae855f0c66189c0ff87731bc605143b5807f0ec6045c29882f5225e373c02387708ed7018c6ae87731bc605140698db90abe1de40398d3700fa1daa3bcc6330c5a07fc08b82fb0aa51d8e0318d5d00a6157c3b98de3028a0b140698db903fe01fc08b86b505ea0cec6e784e90ec51dce0698db900c635742af841d08220c3c16882c5028629aa162c63303f6189c0ff80f901e6014c29840d380c635742af863303fa07ec31381ff00a2034c6e782c5134614c489780fb0582378c3bc81430ee51de60318d5d03fe01442af863303fa0b1411a8031090e4492162c2c50abe18cc31687790aa91e1602881fb03fe0b040a780f28ef3018c6ae805103f607fc3bc8de3028a0b04079477980e634dc06982751b9d1dce13a8d36858b01e469b80d31b9e018c6ae855f058a0b0435bc2751bc5174e208841b1042)) (q (ReplayFast.packedGroup 6 0x41e043804500d6023401f862d082e069c0da86bd0f320f9409d86e710a2041c6e88dd51b4a104420b841b1036205423a8dd7072a374c230883d06e6337a083c4170c5a01ac0468045007e069c0da86bd010e0f943cc813b0dce214420d83c5082209b46dd8dbd0746206c23a8dbf08c220f467a4087808a01ac046803f010e069c27c81b4810f138c043806a819b07fc17a8116810f3d3c319862d09ea154a022c06b007e18cc31680871e9e041c06682bb09c6154c08380cd057601142718def1e9e37dc6f986d302aa1e7c1a9835505b60bd41638d6d08ba353a066c077046e091c20b841b026247ac04fc5770bc60bca022c4e3013e12fc20b841108ea1e747a786330c5a37bc02282f50ab901160468dad00ee08dc1238deb008a3d3c6fb81ff04ca045c1a786b51ada0a8c16380491d72353c6c089310166047410188ad0199027e03b84111906027c35a8264820f3d3c319862d0d7a1e6437588c50e1213dc2ac408780d6023401f81a7017a37ca035c03f083a105c043807300ee0c0c0358097020e37646b68dc502520b745894107810e01ac04b803f0836105c1db8077078601cc00a841108e2041c09c8041025604a40318dde82732c641eb8b1680d7021c03c80730c6618b4035855c820f35a41398d6a80d7041c20b803f082211c40fd9131010e1e1c09c806b0dca04ea035c107082e00fc2088471010e07ec8988139015a163c15d806b00f201dc1db813103ca075c5c08b5b043e2dda09cc0990b0e04e2098cdf31bde130c6f541078262021a069c6c905960932043c03d008e047c35a80870c6607f431681ff077200c411b810709f2034a1dcc03d082e00fc20884710c6618b4243813f13aa01840a88554827f07ec09f43b7882e00fc208847103fa07fc03a803d008e021c1dc8107046e00c40f5807503fa070c05585f1076d0ee603a803d008e18cc0fe862d03d6070405580a50bbe13dc030855481a702a438480d300c21e0c2ac43b783f60d2e5208a0f043e296a0f2cd9304e609b46cb808d1b2106d66db826d1b99069e0d3828704f636920d3cdad04e2371201fc1f5007d04fe520821b141d018e296912e80c3050c0a4803c807f18cc316803f00c204fc039807700f201d46c98d9704ee018a09fc061007e00f402380ab0d6a021c27c8107130636446cb82831b39021e165813e80c300fc0fe808d00c2364403a81c303820ee40f28da51a8e069c6db8087000a22ac2e786330c5a189c3189165098e01c47fe918b1b61021e0aa808680c3018401f86330c5a01cc03b807900ea364c13880639b3a0edc2ae4061807e18cc31681a7077615f41a583b90b463ff403184f500c218cc31681490aa9018e05682bb02aa018c0da817782ee384a2d1c03f034e0eec455834b8c6618b43188d9d04e2364c7a7870b0bd20d2c27191a1015a05542ac457d83fa18b431881c11b3a09c46c9870b23d617a21ddc1e503fa070c6ce8d4504e2364c11b8f4f0e16091c6d08da31b321b6c2bb8d9b0776130c13082db05ea11746b245779e9e18cc316834b12e20bd426f8558877708dc1238d991e9e366c26182bb07760b641328d6505b61176059811d12590eee319862d03fe1ad412d809f022e15720d3c4110c4e0eea046c04b0071016e8988aea807f016c01f870f002a011c01e808d02aa069c056408d802a011c01e86330c5a069c05681490ab100fe02d803f002a011c01e862d0c4e023422e879f02aa02b41aa846f22b111763168627103e19f2046c015008e00f4024804d034e02b40aa808c82371e6435e8734811b18cc31385330576046c0e7845d039e07ec0468d5888bb2e042b08b7a87f71e6435e80b48237360c6c384cd0235069e00a8047007a18cc316809f09c613d4030c7790aa900fe02d8015008e00f4024804b0c5a189c03080ad034e1174237882b22b209941fd81cf1afa13e401f445d815a07ec89886070271069e030805b008e005422e8163034d1176056803d08de20ac27181ff022e02b427a822c87f707ec4918aea834f016c00a8047007a0d4c02d80490096069c20b841b101a11741fd825b07991176208841b073b1f4c1cd406180b60054023803d0092012c0aa814906860ce4030845d034e105c20d88010fa60e741fd445d834e104420b862708360e6c41a83fb100e0e761e686f70459018602d8049009600540d384110836099403086c507361172030c01b003a1044313841b0c621aac3e48835100e1efa02dc05b00c2249c1ce80ab09c608b208fc1fd03fe047a274c4110c4e1cd43628834873b01e4030892700b608b20dac271098e3722031cdcb04e2386a030c05b0262018c02d80ab014a01840a181b509f2041a0dac63303fa18b40ff8237036904c6319862d21f5041e840871f1bc1018e02d86330c5a1b2401c824d059643ec01e405b80d6021c0a88155007a026403b807900b61b24127838b020d016e20886270776420415d8de11b82016c2618062820f021c0a88155007a01e403b809900d6041c6be8d7f04ee046e4108d88820f07ec41082bb039e04c4046c20316b5021e27a80ac80c7384c1388db280b736c41388e02807f36241388d7a80730b0c630400980c6387401f8039001236e401f80631c3a13cc3bb40138afe03e2004c03f00c6387400484db1c2d0026009804b1a6e016c702803f00c6) (q (ReplayFast.packedGroup 6 0x18b401a855c807f023401f82a51a4e34d404f88e0806b1c3c046841b0c620bf437880bd1306010414782811c2635cc6ce8db708fe019409286c9013e00f46ad8025002a00d4059911d049e09341c5838d054636243df81d102ca443c16d8105116e45d445690d912662294068868709b202542828e03097e06c2020c08d017a0b846cb8ddd1bc21cec14486d71b52449c364809f127200f40208d4d1152005401a8095057e07446bf40bd817a0a441478dd8817b26346f0408d8822189c36a80bd011a027c01f82a50dd6208406182df1b81030e13a82791bb102f6046809f007a005411486bd049e009441082350d7a104420d8631102a1efc1cb86ab0e4604ec301860d0da1027e02880d2811b00fc0468d271a4600fc287408d811a135c6d4408d850a0a04122406ba10a370484d8da880c7003400440458b1201f40a680cc801b00fc208841b001a018c02286c900720b0c02a824b072e2054045858900d5022e04f8d351a4a09ec694406b8c6600340228039002a18b43b5404580c6003401f86330c5a021c2c480451a5201ac0458d34808b003401f8063010e1624319862d008a022c14a4045801a00fc03180870b1218cc3168045011704a42708554810f02346918d2504da34a2031c00d007e018c0458821010d022e20886270d920b0c82f88350f3a2252043c6330c5a021c2c4876b0c5a18cc87a808680c7208405e82c700c6005401c800d007e022c04340bd80c6005401c800d007e18b405e8821010e021403e915a817b018c00a8039001a00fc0fd81ff01f6022c4108086811701f40ac4063801a00fc208862700c6022c01c82c300a2417c05e883508de0d340888158817b0d240b1408b904200fc04389b7001a18b431985890ab1018e006803f0d1e1a4436386bd0d92047c031808704ca0d0440f833909d1021e0f281391a69018e319862701c614ca006c0630b16041c05e8063029a054c08c879f010e1b2401c82c300aa003441088150dbd003612581ff03fa268c0fd82bb0126003413e82910dfa13442658dc71bd607246fd91eb07d22daa006c2bb0126022c0ff81fd134610740fd84170c4e18c47018d5b1b1235cc2e284c50406384c0958df320be00342e68e2b0af20c342d78bea810f041c05e8063029a054c08c879f007e18cc31680c3008a079414a89b70576022c04980870206015c098800d0ab904c615d809303f60a2437e84cb1a8e35ec6d9820312e217ec5b541038576040c14484d11b61040e15d809301160794701800d098a040a043c1e5046e00fc0fe81ff0062221c243808702060a2409840c3818602f2083c0bd002a00e4443810702ee030e41080c282ef079404282bb020613142658e02820f162c03141039c260a246d940bd80c6162c01f80bd1a6a018c0a98d1b0f3e07f420881fb082e07fc15d86fd020605dc083823d00720b0c02a89a31712347c10181a70d92092c1c688111a5234fc23a84611811069e68f81fb0c4e18c469d85cd0b5e3052083c2bb0dfa054c68d81fb1a4609c46928491067216143578c8c820710440fd841b1a62235c17784c30a521b1c2bd805700b22e2469d8d1f07360ddc1018bf6813f027c0da40c382520236046828504f23692046cdc504de36b2031c79f007e104404684f309b6041c0d380c3002a01f4040806300720a34022829502060a244bb8d9105ee2edc3c981d506a618a45754103851a07ec6ce8d5b03aa2bac57e81f30205030e0d380c301190a566f982891b5901161488044851b048c0978d40834f041c04684f30f3e079401c82c300aa0d540d384f303ca1b241258411082e106c1cb881108e907960f28dcd04de36da0f2c27d051236920dacdf304fa37120d3c2c306aa1b24208862720be11bc41a4107811a139c279879f007e07f40fd86270c6234d469681071a4a09ec1388d291a461b2401c82c314e6417c028801504960d5468f85cd1a76346c1f383f3040616bc0e08d7916cd041e046803f03fa07ec061801500fa018c68e8d1b023a2bf41018d1f0c1a0a52061c4db0c6618b406689b70ab9023601f8417083602341fd80c31a6a05dc0838d2904f6349437b91eb0bc225c20bbc03f002a021401c813988be3492083c2bb07f600fc69a86fd0f3e107420b85430a8a041c692830d04e20d3c1618d22820f07ec8f58b2507e244ea061c08d07f61e7c0958107018504ae20b841b079e0a4413c8dcd0dee47ac042898105e612f2061c2bb01221e7c06186fd1649030e15d80930122022c1fd879f083a105c6f98e03001a37341378db705860d3c2e285450619003645a84910dee47ac0428d9d05b60bd425e839f1ae6173c006408d85761e7c01f808d018604ac0838087130a0a244108e1302631314701412b857602343cf803f1a52208414681078a521b1c24e85ff0b3d030e3cf803f0d9200e4161805904960d540618b290519030e1fa8984811b1e7c208841708360f3c04686c900720b0c02a824b06aa0e5c4148474813f0a4413c8dcc811b00fc03580bd0089021e6528d2280d70a1c1488d22808b34d41428db6807f18cc316806b011a011404382bb020e08dc03b8f4f048e04a401f86f701860554066855c807f01ac01f810700ee3d3c319862d05b224ac04f855c818704ac14380c3000904ae0bb8e1a813f01dc20b841b013d04a63cc86eb0275) (ReplayFast.packedGroup 6 0xaea076c655031603b2559cc7504362f62542d0790391242e5db8ff8908f0a64423436b83f2242c1b58204950309f47f74a7d9e3e2edc78a492b92e224ac5b4497182f225c2539cf4508e929ae38188ff10652526227894894d310cc514c44f12c1289e39c8a178532238a50ac4331289284e210837c81db03b41064351858e0d424ebc17d06f9273e0be8934937b0a642138890936f13d4449498d87aa0df24c5c017004e06824c4cf8320920682083c43d020d017e21e805e930f10f420f498590c225124bbc0290046045a2bcc4570af10ebe1ea83ae8f1f11243c7493186b224c23dec7bd0b4e0d924bac72d115620ca49bc17306f10dee1ac837a9017188449b44df89be029a0dbcd13018e306207ac02701e906ce32f880a801706dc00581b292e305f4609496190ee25261f78472928b193c77648e1835623821e3c361078d24e6221844719f924ce39780d29263321420442db890a122442282da8e5f194c397477d8e321df2496c8630b12102c2d1472f8e5e1dce3e78830806f194c86f88350e4a1cbc01b43c18ca61cac27e877286e31f44418436b86e20dac1e082ac9217109c485492b82f205fc5de492991f610223b5c76b1996112c66a436d86da0ab2493c4570fe221b47e0484788921ce432f884692172324467890b11da244e20383690559238622587db2272072246bc25906050bb61b0841e85d30bb420282e891a70a2481a48c5919a23ec1bc48b7867e114423948b39166335c1ee8cf291670f4c1eb8cda915f114419b847291570b541688051077d22a6014801b01e9229e1ad87d3111516de21c85b6914b014402783929147114419f814c912f10e41fa8f3a912b114416f474f88460aba1d3c74f074d223600a819c911710e43c98838910f0e5c02a839490df007c00a80f690a31e4c41948458056007407946c384f639da35fc6c30d7e0e621dbc3b719620cb4685483f83563262414ce57060d1bd638086f490171f6c42247eb8ea21d5c35547e1864a0ccc66047dd8ca608c621c87d304610406329872b02010e3e1c7828c8f971f4c430828c8d9b169c31a46bd8cca1af226ec6cd09ba0e4a3dbc45711a51b361c986cd072d1ebe3e9828c8f4b05cc7c14793872a1b2426b478d8c32145a0b4c44d11e205a23c2c07b03811cfe229873e8eef0a641564773934214c402991528ee312442ab476b8892113467e4769850e3fa23aace711cc60a1c73a473f90de168a39ec1f70bf6072a1c7c38f1f051bd637a88228ad715ac190844d0e72251239dc32f0666342a385c70b1f222e8c73e470b8e1609f41448f748e4706f4757416d8fa605b238fce7f1fde09bc7cd470b9cca09c47374705886a1f4c09c82c307291bee25985568b4b16943f487cb09b11bae2618e988dc339dc73f82771d490f0e1ad83c28dbf0294369804904151b5683881c88da7011c05246d18c4218942ae46bd89fa157235dc047014d18463088e76820719a40988103109d1ade7fc8e77050a3e1a35ac45308e91abe5db8f4d10951a4632f82ee8d0f197c64c4617976e185a326c6551341185e4458ee90aad184673682711d49180e316884c86bb0d741ca45f18fa63ef22bdc5650af5178621c88730b11177e212842317cd174e39688730271174643090a88b9b21843f891611069171684481a48b471d1c2bb45898e56437a2c3c4b10aad15f6247851a8af7123c48b851a82d305a4173457990a61fc47e045778cd2213a2acc115130d143e0fe835d2105141e47688ce8a07451400a9140832b061c0ca803089d31a5c34a8419081e0a741cb839500aa061401844d986be1efa26bc395072e0154126447995ba2b7c355445f8fde229a1fdc30507f60c22103d091040e107a22ec05122a5100603e870a87f701f449543e7842241ac027914082b712240ad43e588f240021e5c05309490eee03b82608773214c85443b7866a0ca466043a78eaa1aaa1cdc8692151066621b8198871b096c1e2438b8fd61fd435543858e7a1d0c35543738cca1562180c73f0e8a1aaa17ec44d17a10bde2b88300827f215c09f42f38c22141a0d3c6cb034d0bbe2268ea685c3196c84342df88663d0a16ec227208d0b6e329840085b310f44de42c9850e3c420e4c44b039106d633081b4827310e409c41318cd204c2095c64702550afe04188aa856f10cc28142a588761b820ccc65103310a5604185d081bb10c410740d18d920342066c385019902c636580b080b3016406e428d8cae3f12132c4f1079509160428970845301645df41e58422412407b41c98cbe1eda0dac4fd0b0215620d3c49d0caa0ada0bbc0e71dd505a68388843107e185c1d3890a82c70d0c23b414d90f6426209fc4470e720c7c4ae41398fa620ca098c7530fda2122095c4fd0b0214da094c7ef1091049632a8210820f1ccc86f41038e9a1aaa080c5831341034e3f6870481a301441658250819b05a416440b180ae02c2061c64d09fa040201fc1fd03fe00fa04ec08300ba027201ad0a1006902f6041809d8bc6027204fc57f22b501860398060811b04fc4ea406f804a44aa031c21f16b501060208aed02f62c02020c17f02fa2ba201fc23500a200c201ac6b3220500260048063011a00fc17e8041013e00f4042808d007e010404f803d05fa01f401a4041808201bc6f04041851e1eba01ac03f0c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1192104c8610411332e219887b0b1133261e88464942b21dc50a484b88b2212a272c4e5198f08fc0024cc18e560dc64398370922b209414c891505dd2d4e5a98556859710f416542d5883a002438c841105a9238e22488e29977112c6634cb7941e08644fb4cb397ba08645c24ca9889a28d2652c5e316b932165ba8219179931861ca83870725302e11289f297d713f42984be5979a07245ee4be398be072463c498d931a28f25e8c60d23d12efe00f801501f52e8e73d826f1fcd2e26520821f141d2d9e32e865b19391e8612285568f171e843c5855696bb020c25e4b57803e00540794b5386e612f21e5c52f07952d3e34784bc969b10e441c4b2d8826102c1ca4b2b804e006407b4b2984d60a04739476b846a1daa583c657107112ce25986f8960327942b089e293670654835476b84720b42197c76b065e26ca57fc71900112bc631d8639169d06c60d8849d135e1b2c1cc4aed8cae0f9a56fc6c123b52afe31e863b0c72303a53ec66b12462bac10c8afc8f9b18ec31c8abe828310e43e68838826b04d47658137028238e2298c6530a61290e394872b0949289e32a8530818f031c5e34a1781c600c230fc6c90c3d26ce58883230ed5005e00b8015022d263610f8a0a92ef31bc10f8bd280c7018c5bb8219179d018e112806292671b1c24e43cb8d8e0f2a025c079009602a2474c0c9018a2f4a3aac8e912ee24cc13882890ea925de474829104f61d52499ce6704fa3dda474c8e9126609b4142875492673fd41378e8691d33e8c7bf82791cd50b7633582dd21c22c1410c8af0917b06140c88558878701ec03e83c28fc3418c58c821f15f9049607381248ed730a41928b18875b110c1d64767889226ca39dc66b22662bac1128b188e4b194415247059dbe23a417743718c9e0dc2104c1310cd20824392847a8ad73e9c41e8fa886a7111c6504209806e24cc205884c80ab015462c416388a6058a02ac0550cd243943a6875308a6213410481fb08624244382420980aa114c104816306a513de38d897886a70154854866921ca114c1a986af193e1cdc18582df038a15ac1c78bd91866311c6338429064e112412a8d9509ed058e21781628a6b0c4439d43539f86015662c8ca10a6a10c4040835300aa2c8a1a9c7e1193e14d421888bd0c3620bc3b58c33064e30cc6238c67191608fc213876705321c6c1a9492b92be0aba45ec7e1193e14d404088bd168923562258327084e209451348bd81022cbc1938ade8fc322f429a405581ca0d0c10590a5082a0b3c16a8055148514d629a8c588ecf0c9c39c8eb48e770a641734535994214d43dd873b085e327c29a88d50ece20ac6238739063a09544a2819f125629f23b3c8d518cd1cee29a87bb193e14d42198a6b128a067c4958c33047e0c9c7844535841223541878343067a327c3b58ca117b2311c2148825071e1ce427bcc33142e319a272c05911fe0efe8ae853486a73c3415742f78c4e3d2400442439f121ae478d4241896e17a2117c4330c51082659180818fc202041048fb5226502063f080810ece115c459811908b20d4c205873b041204c41319133193e31641468edd1f0608bc120881703de1c2a120cfe51f120efc13782430482404c73c813b09e2139427b900d201e0bdc8084767841210fc3b34943837a09641e44767810208240fd90910cd2213c3b3884c91eb457435c820a8763107c1d88302907f3adc1bc47e18102114c104843103f64244334884d21ca1d9e3a687530e0b07ec382456b8ad6319a382c6570b891ad621886b48c8313f42bf853080df25dc03786aa8ad720fc5c044038eda3a7a104c209156504d67658e3d026a39ea1e6c3cd026e04f471d43cd9d9a04bc742420984120204229842f08ea0fe449143bf84e209f47c48e7900960efc12786c9106501be037802b022d0ede78b8f2904e23c2a174c23b005a008c0e183cc85af0d9420f42cb8e62083e3e7883284131f8455941b7881620d20d9c23f06fd02066508209036e06cc21f828d1dba41247c189bb041e1c640c180c10102041c16c80db226e327c19a88572032295c52d8c93191600c4247863f057615ac04d8c471cfe15640918ef6810306cc4dd80c1036e3e0c0b98edd0e320a343e08fb5041202041db8c9f10ae30cc62c83dd0805097e12f83c881eb10a407a4209810231d20dbc081226506ce0408ab281eb19043b340818866327c16586290fc220ac3b58eab1056311c1908739086618a4633810702320fe416f80af08261c1462c825507a6020407a82c70412047417488f5138606cc2fd81b684133b0c5db8ece81eb40dc5db8ff681030fe416f8413015e1c1420a8433128a20ac08386290e323bec41986230c42189407a80811ff21db4104408184c20eec04081f6841320547fa40f5845e0b5c104804f01e91f86165889505960fe408c834f015d0e3e0fc8bd88597327c2198119131a1f844158923051a3b7416c89bb071e0b2c23b8c47089e0c844a288171312008413086df0e151f863f08c9f131a0f3c491828d1dba3e0c4dd838f0f821c640b980c11866316411f8942931b10cc0578475089e1144623892318ce0a3476e82d91f0626ec3e08719186605cc060898d0fa631624c6c359084e3b7c4758b8111f6263256fcedd1f0626ec38c81731f01250e213894295bb3adc1584ab58c1a) (ReplayFast.packedGroup 6 0xbce76282711da50b5e1798910822f25840468117141e0b5c42c89ff10a600bc327843f1b350b5e16b8a0f196d0b5e5078555011a36645018a4105ae045c32e85330ce5280e16b81170aaa1cdc5014a278be22622501c65d088e210c4e28955044a280c31d8672941f045c2aa8a2710b2283c6ce89570f99289e04685551482283c4298a2695072a342428a1d1aea05fc7984a419b3a36646d14a279b4a2902507c08d0e960b5c08b865d0e6e35646548842932f2d4c54d43ed87da26b216bc08d132e0b5c4ffcd99196d265e4cb89f78ac22ad24cbc5551499258604689e51b3234ea2b7cb010ad215bc55b422b890e009400e84850e0e08ac27d48b187e6351a08bc08d022e299a299c08d0e6e25a4838853290233e6c7ee82771f0d200e21788b11a41193e50e821913fd1726192823f1d61155604685831aae0232299c843088e11343a58a828a63219c84c43fd891212144fb4389851a17247c142678c1603c66ad8a0e811b023407886630c92200a078ca5b054202365308267011a193c1c48267011a1cdc52d8a670ae6046442a865d0a62121424486550a660304513871901e215545178997065a257c4ae840507fa0aca2aac489090a289c0788719145e0cb43bf438984ce1a74351875b011a121c244848513aa04441c485550a6619840738a5b196e22545c4464f8cc2191c6a28719001242222a8c0a302bd0ec62b6856115890bee7e68e9684cf1a8c34e82fb0cc218841d885470eb61544316808d0c9e0ce421e815f0696353413389ac8c9f1a8c34e82fb0cc218841d885470eb61544046801d005603ec0ae833d0695151e3518695087e26d439a8839102220da1d8c69d0d461d6c17d86210cc2296c2a8862d005e1a9c01589e5087e3e0c0f2829b0916114419b89ad0762107c8e78364891734ec52d42fb8d3a1a8c3ad808d090e12242aa8d5d05f604446a990890c9207064f28a5a811b1a74351875b0d2a151c0e0848b0cf619e42c09089082220dc7e8882b0119122e0e0854714b627946b6860d1b3e167a0e0c5470b1e07046ae834a83831a8c34e875b0382104477241c18d3a1a8c3ad833d08a2151c2c5858f05be121c0178025091610cc844864f0c1e21dc4b08473101a07026dec65d14cd03c624484850caa03c42994d3b9a7629026ddc3371a9936e62188d7d90ee230a298c489090a21143998530908b1224242884513d7194c2994927924e27ac2b48ac493ef19546be49e59b76283a493c56713c90a8635a82a105af27dc1128a4085431ad4017886d08a6249c6dc86a30d4e00ac8548cb703f610c4852847506860fd415082d69b731ad46b6c9f704462752401c8612112105c208880310991ad66de81170d6a36e4351869510c235b2434c45310d136e63358db89b7b1ad43358f851b730d2c41dc45305bd1ad630681170cd619a46dc859f1b3e20ec335834b10da0fe435a8dbb843a27526dcc669090e0094244802b2216154a6dbc8611f8536c624384851b623f4c2618db389963a4a434c86d0819045e43481169b63121c242903d0dd6412a08bc669022d36b64a0896c9b3717c46cd4d83847e000a69dc22713a9045e7c98487004a1224015811685b7360c08382da8abb1674051834102bd045e3a3855d1a76045a6d2c3490f75368e31d8d83153934ee2c88d3a9b431cac76e4d9f83f619548444d3b890e12243348d3a9b3b18f431d8a229b3725144c44d9990f60a3476e872d1996195c21f802b03ca0d246cbc819015d36563e988770519364e0928d6d936a35b26c8c0e502b9363e24790189b1b0a343ce88389b171cb47dd4d898e563eea6c0c657087e3b742c48d809b0f10f439688329b0b08fc1918f889b0716646abc6531aad360639681e4838307042f44d7f8912121432a85991afb039c2994d7b869217626bbc735199d35d6017801d034618140cd4d7390f635c63968efa925324a41bc4d6f8fa6135a6b6c7351db935ae40a88191d0d35a632a8f789acf250428d4d658fa6358e21c83969ac321dc0404d5f8912121439980e9212d35760fd86572111145682285151dad356e520821713ed28865108ab7019629c255ccab70ace2ae24f2c57313c91ad650786b514cd348e32e8d229ab3435c3394d57891212147ce4d53804a0074897803c9a9b1144886499f8692267a6a3c349015d118e230846320192d4e54e848f15412b9e65b8a5a9563050c5a94aad95622ab442c8ae69563216c5584d1f8cd2347a558c85515613516323900682b719840ad4d438cc218d2375c4d10dd522de21688b69a83250428b4d3f919a25442d94d3d885a11da69dc7470aa534e633a867921111a6634786990e6916fe03b85be8faf10c477741938fae064a69bc56112ed33863248ce0926b168429d89349a6b05540564923924629f45914b498e7644cc59142dda1c20b7457b8b49042e2c2a698c145228134b63f08ab3164534a60318b811a4f31d4692c21717b133862198ce09a47216442048b791020fd445b4d21885e0d1423b4b99887219245cc4d1f88a643aa35bc6b704f209b47364d1d84da3fba689c5431f1933be42c8cee9a1f09b47394d0b843a2f6a680c4751186114c3fd48bf96ae22fa446c021111933d6219883299c721d41464ce190fa20d2470c35911c1064e1ad83e90325333e43b8efa969b1f4c5a64ccd8656)) (q (ReplayFast.packedGroup 6 0x15be00e88bc832b00740ca4209803a082201bc01d006d156600e87ea874f00741d34385803a0e12081c01d0205151e00e8558840f007410340d3803a034a180c01d06010e2e00e838a8a67007482d450f803a1f520c4c01d0311035e00e80d6834b00740d24497803a1aaa018c01d0061122e1638d308253199c094448786820c1a166c5c703ce0b32242c0790c0a2f4434791068787013424f42db805630ca0a8c1510d750a9e3a587aa83c7012403a81e3014d0a8617b841e84cf007422a829b06b624bc28781ff05aa229401883c311ad09460178c3281b3007406c8a1681bf007406f8fae82b73bf472381cf1cb103c600e86c9092d00fe00e803f0079038600c916c811b25dc645402f978e087c614402b978e08645b7402588423aa200ec15b003a29542fd802e803b00ac52d80f1005e00941338a4d0d2a00747da89b5147228bc128859113ee331a015ca5b00560a84533885901e20b6c32d802504ce1f34046848714c21a9c339896920e215bc08886d10a8d00960128d3a805700bc30680e1004a2a6c015848b005e182c2fd860514b62a9455082a70b4218e40788267153a265c2b090e912d6253c1a5cebb1f0503c6012802f0c160d2a070c02f0d6a0382015c02f005603863058a5a805700942dc8a9b0a662874245802f003a121401582a101e22ab43028a9d132e158433b85d314de03ec06580e08cef00942dc8a9b0a660a840788a9d0ac200bc3028aa1132e2ab42458591150516e6306802e8a67009424582db1542214c25f815b14b60a8455686391afe3eec32b843f1f0626ec41a8a9d132e1c640b980c10f82158428d85b90957254449f448b804a056c24542db8c0a00ba0adc60b005d03c6429802505b62ab2017c08d005e296c07881fb1a72056a078c02501e100be0178d6c87130a6c19c8308849f15b401ccd5905dd00be1278389005e26ec4c48657136a039c01c4389849e0e24127865110e626ec0738546849f2b9c2ff8025005e0074078864b12ca039c12743fd8cc62122133c58507f9093e01782a5131200e63518695169a17c439a402584ce296c15084ab04ce296c6de803914ce093c530826714b6009442a896920e215ba012c533004a093c1338a5b14c22b9c42a861b0d4e19ca01cc02510e200e22b7ca6705de28d2299c0250072099c52d86370c7a18ec1528d5f144500964ea826714b600946b644ab895600e228ac877020d0e0e190844d070512ae19b8877095500961338a5b13ca099c52d82a1007241b404680250a2a099c52d8dbd049e249c5338a3514c22154190844d0e72257438c83fb8cae333a1f6c65d05dd009601c808d0d3a0094228833705360fb41fd4025805e009400e802b118d14562288337133113fe1a287ba849f00e41a288810d2a007405783f5049e1cb440144ab807210bc4a4808d0d3a114414d83fa8763219c8724039876200e41338ae689130cf453443e590ee04e21d8c6a30d2a366432b8d7704ce00e452d861b1ad909fe308826f05124012126c291050e39b20d6c1ad049a09fc141826b1fe90936299826d0ed1070653980ae807307041268039003a00ac4dd865701ee14b466741c1849a099c0e042f3889a2452153c65d0cb62b6a126c87700721c540a981550d2a00bc0128433137618a41fc82df08261cf46b78d7480df0444183403980de183401c422b85be0fe443b8f468073099c52d8d6d0072099c52d861b196d01be15d806f0d3a1a541268709045636c2126c039004a093442288930e25093601c808d0d3a121c0128489090a2ac427f422b84ce296c2b68a6082eb114419f847080df332c01cc26714b60234243806f007244d41158175049a1e542198815106909361338a5b00de00e4115856f011a22044b0422b87622ae20bac26714b601bc01c856f069219da01cc06f011a1a7434a8487004a0074242822b007205d482690430e1222044b080a9054e131474f417580721a8c34a873502361e5441080ae807301bc3518695005e009400e802b02ea1cd433b8349067e366401c80f70152231c0028db114420bca0bac22b00de02342438485209a4164821905309860a9c126867702ea4072126c695005e009400e802b067a231c12683e4854f2adc538801d005603dc8a889e284571c640468487226a333a037c695003a01bc115824d000908ae4ff86a30d2a08ac39a806f011a007401588771dba12ac07d82a720b2414c76a8765158a29fc0658a2a854f21dc351869504561cd403784ab090a121c4ff84fb054e1db453042a7811a4154153876114fd0a9e00e802b05560a9c769901b029e03da255c01d090a00ac76e905d01f614542558ed694071c6c17e49ff903608ac35186950e6a205467a422b84560d244ff406f890e12140468557226a280c480917909f601bc38385469407099c52d860d196d1a9e526856714c101be243808d0aae099c52d86a30d3a1a54353892700de0cfc4ffc7070cef023443d87ac89570aac53b4267811a121c24482670cee19ec2a94267811a121c24484ab04cd25861a487aa895719e42554885898e134c7484267811a056c67084330cea422420b8ef2822f00145948ba2811b045c52d808d0c9607ec84481170cc2296a046c08d022e296c13388851ee5099e08b826714b5193e32491668aab3ddc7c482751ccd14ce7f282712025) (ReplayFast.packedGroup 6 0x18463e6887311c2235c0a786111db9235e4dd88e08557235c13890571db20aac83048d7846e235a470c8e110e61f341a48913871207da470c0290f9a0d1c00d80fb11a9235e80490031d8e0aae155851314e923561a4888f11a326ec0fb479d800a3b042898fe08c2308dc11a879d0f3209fe13f86111f0e09f47ee45558bba18d20f5c237046a155423381ea918f21dc2198036917b194c41c48b9976e3d3442448af90ea22e2454cb2b1311124e02684ef03ea124a452c68f094121463e88fbc860710fc58341c7803200540e340d788aa0ce482880d685db05cc10240d788aa0a6c1818259087a214406b81fd05d9214621e845505360b54089d0c70225211e1fb8d6488cf0c3c23346eb899a1baa407c3d511c10fb642a83ec86c7218c1b141bf87e206fa401c42f115d064e21c819286d710ac1b54169904a05a2400c427108d16e621b85b887ff0ffc489449ba0c62aca116c585018608b40ff81fd09720364018849b21fd0dce27e858506e50ec62198453034b219c0d283b08617114c436830a85d308ec11b82e88cc72194331476b861e28b411cc479087a200c11c4479887a1daa11cc2390476261c144c40b054211e4452809109d61a7c34b81a30506251438488a505421f3411b823b046a028c38f828901261f4c1fb83948127006c016809285132a7c1988ace850708dc14482831fde09c4810428384d60a0c802447988161f34352869708f21aa432b89b5024a1cd440988388fab024427546a98542180e04881f688f30a843e68237046a06b4407809105ee07da233c237046a155413582811ce10bde32b89b50fa90a8643b8433047208ec1508a5d0f9a22ec22981a314c61a9434f84530eb608dc11a8a310e720c747f1900b204a09b4233903a8347297417b866b10a611e430181a3087e07da0d1c85305ee19ac0d186038d4a1a5c11c823b08660adc22986a7083e2004301447985ee215453142f790a2214c3e686a50d3e08dc11d847901222a9c21988bb118622945438a99071e0c7417b82552122114c570875b0e723fac1a1846714f61a8c46a8a9088f3214c3e686a50d3e1a5c354899d08f12146429885108b622a436481f69153116c20581a3914a07da049c1a3012522963e686a50d2e364a428c853133a1f364e883218642024408c87cc908b0f441ac8a128ed71cb43b543c5846e08e41e24321812204640148321108a21ec66584330cae35c40f24321812221443648a5708a2114c220865714c628c452e865d0e7221542b983210e262572428c091108b295c10e8a0a870719741c14811887e195c6c646d18da22a2c1eb8a888f0f1e1c3cf830681232e6404847cd947a27441138a56878b11643e642e985d20fc41e2480395fe1daa3f7d1db1d7d1fae30484bc8fab1a9434b828d087e21cc41c81250e691f363a483048f2b19744214779904a0a6439c81688ed3195c10647538e2e1d4c205823b046a0fd45244761846e08d47cd8d1d202d1d4e38b8451089e28b451b8a3b14621d3611b82350622095411f8f748e7b23443bd4717847208ec219841f0c4e0024389c719199d1bb600d80230156167405246cb9cda09d47c343b7846e08d47848f0704ee3c4a144c237046a20420f5ce7904de3f920e5c0910396295c10e860d0bf627444c6869f0d2e1aa421988771a8e340438488228397024c0f58237102a1ffc1e48a3702fe08dc11a83b707a628ea049c0910126072c4f983f903ef263452b41cb94ae27cc36581f7131a20242fd8237004600b411d81cb089e0f12049c093046a0a243768e4304e209b472788211c8d1bb60f086ec851308dc11a8f071c8a0a241428f1910423c5a376c26f04fa3c2c4108f128713191c1c4462b83ba39021d7c7db075d0df63e0837c81230244079c8751339024e0bd817d143102462ff8607005a182c4c480911402278410a8a1e8123182c01685ff1312181c00d8023014e1bb434f85f3097a1a5c8ed81a10122024c4ed82151431024e049817d07c2392c7248e4709862084727409190ea182c01685ff131203cc303801b0046029c376869f0be612f434b91db034208dc11a89fb139a27c4048817f1c9639247218e451c6e130c136862b1ad62ee2262c713098a3cd42678f2e898b13142648f308e27392c72484c11c991bb62ff8a4e81e7006c01480f3020e22a2368c3d307ba2a520dfc1bf23bd1b2e11b82350ea91b2611d823903f610fc20f462b93e203144fc43af86b20eba1b1c72106c6213c310862b106e103c38b43638816105441b86250e2d03c622a829b061207ec21d841f06c20d8c07880db01d600c2258c4b11cbe3d740ef8f02896312c472681d91e4d12c60e981d11d09027e33284b1013d1aee28c86190b651aae2c289a08ccf0c4c88241a5834a21321c4c6610b0219f2167c7ef0f921aac33340f1853603c2089c29b07120ce4078c303211e03c416740bf8536036c08980be8d6b123c28b46678cce2122331c6630c9221340d2884e8d571d4c3a6849681431de4116409b8142026c01846a7906a1884313884d2122034a05bc4c70aea444c4c9401d816e013c00e46a388721f4c428469d887a017c16588370e4e125a0d2c6ed106e1c3c0d246958e1e1bbc24b46778b42196c2eb40678866019a1dac053079612943658838803b00741da45b9803a26ca0a0c01d0281))) (q (q (ReplayFast.packedGroup 6 0x85c30589f4846b116411a43018602256c2eb439d92b6253c2d9438b90ea19f21c2c0a302b10dde81a8ea504f2401219dc35b1ac50c8614d833b11550c062408483121d0bde2c0898e808721943248819101a20d4205804280ff01fc4b742e98306037a167cd3705750aae150877309390a862948932851f108c666428b887e2bb2144c71910a63b72141c72d0f55069622984330ca60692140c3f5142a067a0e3c1c70d0509de209909284eb26d47c286991db909ce43583fc84d719842c08a048287050c36942678d8a1c44014401b8036231a0d2c01b0349091e00d83b0845b006c116401d8036007204dc01b013508ee00d86948473006c34e423780360b3a11ac01b0cc503c600d80f08413006c13340df8036037a06cc01b01b107de00d85b88283006c0a041ef803615ba0cac01b032907ae00d8208806f006c01b41cb803615620d1c01b074d067600d83848207006c081419b8036151a0c4c01b0b89034e00d80d2822f006c18040c380360e2a052c01b048d024e00d85328063006c287402d80360622014c01b092d008e018801b803600b408b401b8052066c016881d018608dc00d8023046a02943b58092814b00a40cd802d103a030c11b801b004608d40ce80938e16029417b819b0126180a0cec19b012609cc1938aa88337030c11b8235035a206c014402d8052030c11b8235005a206c0d640918e0e476a016c3f7012600a4016876b04e60c9c4398aa8805b00a440e802d151600a44098091018608dc11a870b0d4a07a40cd8377100e0fc47ba8f411f320ea454a419b818608dc11a8f971fda09c480f4093805211a438b40918052030c11b823503de0242016c029018608dc11a802d01232074385402d83de3e0c22d8602805300b401482730c2100a601481a2805b00b40148289047100b601482a100520c844ef81a30052030c34f8697046e08d41418709014609ac38f40298126030c23c87530036008c11d8029005a024405584a10c0a2a7c0fa8f830396286a048c02d0642030c23c87530052277c536809301461c1c0ce89fd151608fc1db817d02f22a7c4288a1a805b0c8406184790ea600a44ef8093003600b404880a3033a066c42881a08123024c01191f68053024c0618237004608d40f581ad0e0e47dc0618237046a07ac0d6870708f208ec351809104e61d840fb827500520f745488859152509d6011801b012602a434b865319821cac2cc87ee83ef008c00d8093018608dc11a81eb035a1c1c054847904761a8c139875305d21b44014872b0b320aaa014c0c31e3608d47c4801b00523e0c2fa80fb04063b220f5c0c308f2024404981eb03de3e0c061875303ed07ae06182730126006c01180ab033a1c1c0f5828284e70c8c3b541eb8046006c05587070dda02440f58273140d07ae33881ea84e7024406184790ea609cc42884ea84e72a4400d802d03422b2c0be86a4833b006c016823b046a17c40ce41eb818608dc11a901b000a09c47f340938126045e06184790ea602441ce4093818611e43a98091012629b453d8117043e2842049c237018608d4139871f08f21d4c190823b0126277c4f3885913da0f1417484a113b227743a689da812708d411b80c304e61c2c23c87530476128408b81eb0f2e0dc404941eb8186045c13a8160822f08d411b80c304e61c2c38f84790ea60a3476e88170f2e07ac08b867108c22a9a13ac01b046a08dc06182730e161c1c34b86a923b611e401480fb0ca61cac2cc8ebe84e71dac19180c308f21d4c11d823509422a2c11f828104e609d413b8467104239aa140c237046a398c145828f08ce20847bf426b846e1adc13582811ced1ade11b82350d951aa60618479003600a4660885101f51a960618237046a3c2478a82711e391846061828310421d8222bc44d20ed0e763088a3c8513030c14486c8833b10e4832819d073908e606182390ea61f52174c45705d118b63d187991db9024e0498a9f144a087c56546119816295a2fec437024917d650c823f142112861fb86a285d31fe43f882e88237105c316884e81871aa400d811b0186290c34b872b094217f43e6834910a207da08dc7cd023619343548349020205142fa411b8d52030c34b801b06e21292061c7cd0d52164408d8beb0186214c08d86a90f9a3b741a3801b005203ec46b42ab8e8e168c8b187a708161ff4419411b81861f3408d85910345046e3e682ab0f9a184408d86a906921a92354c1a301851a963e680e70186214c489411b8f9a053c3528697046e006c016823500521cd408d80fb0eaa3e0c4b188108c2318443e686a50d2e235439a42fb9d2e0bec82b84d11d4117d62c281f70bea1f52326c58501ce1932308c65321e1030e30882a1018621d43e686a9029e2342354c0c3046e08d440d881f0ea917d6330869f0046456c2fa87ea85ef204c17b40c38f9a030c155c343136a180a0aac6b71ff23eac1378e8e818718443e6869f0d2e1aa40aa8149029e238406182ab07120a8446842ab8d4a1a5c39a82aa81871a5c00d82351b7e000c48a8fdd0ede13f404f80c323b627aa3b7c235000a1a9434b87351fc21e743b78ac2922b1a7c34b88e189f21c22354c237046a09fc47089151f0e09e43548faa922b238411a823704fe09bc14286a91ff1238611a823704fe39dc736826d1d1e1aa640b828d0d52) (ReplayFast.packedGroup 6 0xfe40ba448185221b0a003c00721b111fe25481c281df03bc0cd412b825636ac85a447d86b21d9a016c02d20d511e61118b7e88c7114c4368a4487f71c644bc43cb81963e7a1e2c4530a610ed632b8d7282072184165884d0fce040a1d3c88307110e76383896e86e304c411c434b847a1d3a123c883118504ce3808030800f091c0038133043a086410f83710906120451f8a6513ea0d2c32e9039137e0bbc44a8a3286e3001c099821f043208741238a6510aa0d2e51f89f513a6267c52f4247800e04cc10c821f147e20ec4fa4231846204e421c87d30c46188439487210d4e034c20987bf10921d0401842378fe61fa4014423581821c64355422d8e320dc20dbc87700a9062643181b70b45046e427811b0816062431a8711106d06f63988838834f422c422418f887e08dc0d3822d0ed1037e06f89ba816319a432b81fb10c20a3476e81310f921f3c11a404387ee0e62003c007008604cc506818f1376030432e882508fa12044fa822313a6186c525863b048e02c443d8a5f0ace0fea058c9bb01823e0c23e848309020a3476e80b10e32382c0de4247937603047c1817310a619c414683c50fa229420c7c0070266063c51f423780ae0e1c6d58302831f08944fa4007941a001c123818f10a6010c09988550bf62a8c56b8657087e3e0c4dd8fb51df61eec3148d8b02e603045478719061e2a5c4bc8a78831f091c0218133141a001c529865d1f0605cc0c7823708fa120c52886390b66253c4b586730ad20e72123c133141a001c1138a53046f274c4ab8f8514a2292c12385610bf20aea116c3cb0605033e32b80ce80872834003804282530d1c6c84043825208b4430823700862b1a116c22d14c9010e0218ae3044e3e144f7422d851a08b476e423790ee218455741298252010c11b886115c62b9456c8567048e17b456942478c7611f4240850f08fa120c49f8951069508de094843f1dba0a344a287190f8208dc116c22d14a508de28283a7008611f4241848115c62b4c57285b10ace35044a9422d8d8a08da094c505008611f424184811f7621447de809310e61c641d387c1048e16c44a989410a2e08b456a812915c5091e564812915a508b62b0822d02622b62116c1290bee2aea094c74102510376088822c800f001c50640cf8cd2091a003c13301ba292c00380cf13a615a47c18173031e26ec06083c514a1033e0038957019d06f6488893b0a3d06ee0dd81bd01bd033e00380dd019e0e9c0998a511f0626ec174809702e6030423e8483090216cc4a9894114960f1428f855f0ace158438c8a5f148e043c76e84b50f1613ea1d3c043074e2b3431f8ac0874f18e431d8abc81bb3e140038043076a214c6d084630cb6037451f88531b4210fc01b885b10b204c457240dd90a6368476e847d01ba3e0c4dd8f7b02e614bc23c847f074e2b4442a886915a511fe3388e0088f319c46fe43b5800e11e41da43a788fa120c2408639074d11e666580dd1f0605cc23c865b08b6141423e848314a218e42d9894f12d60e743394479808635844f443b580860ed452c446990c202021daca3f044e274a003c9f50266001c1da8225147d0fee3398dad0a310ed650a8a50873b292c51f861b1996274c2b98a5e860310fc4c241a58cd20692099c04314b1001e021800714b1033e21f8657076a1da402b80b1094a1b1c181400f9032207c41a400789d616ac2e7804308fa11fc23480071bf2183c271800f1a55001e2d585cf0086183c27583fb08d20c042d585cf09aa001a007c63908fa120c23f81d503b60e7433b400788fe11e400388551c32207c0f08dec800f11fc2768e1108f212fc34286810d121bfc4be88df115a001c2a383cb0e3a3852003c00f000e04cc067447989aa13bc69743018c7213ac32f882508fa120c18085ab0b9e010c23e847f08f237f46fc84db0c1d11e62d585cf008611fc24b84791c1d125e27385ab0b9e010c307433b87d60cea1fdc3fb0c7213ac32f847d090214cc06084ab0a3d11a631c865f104a11f4241830188d20c044a6849687f70fec2754547808611f423f8d5508f235421fdc5470ace1c641128a0d07f61c647dd8aaa8a8f18e432f847d090214cc06084ab0a3114ee2d981730ed114ce4dd8a0c89d7010c23e848114b2283453282230cb6089431c89d3147e186c52584ab09d6143e44f851889d7010c52c85670e7e297a255c47d090611fc49d893f12b225442eb8497839e16ca23cc4d50c1d118e04089e8878b11f424184810789010e24b8389095611e40218ce10f82259c38c846308fa120c24085b112a6250428b8a4a8957125c231863f0712292a24bc883008511e602188830abe193a234c4830902209432f89108087010c51f44678c96459a231c5ff14a10f1631f83b78a3212ac2d94301890611fc18040438c160f1402183b687fb1eac3e481168087010c7c28a4a878b182c4fa822113a5010e3058043076f27d410b8a0c8087010c76d8a5e8763127c24e8015169d0e9e29d85b286a326ec5958a2685ff158c15d4235846e099c31a85a902d63e0a0b4c16911cd010e1d38a0d087e192c3ae845b0c0e11f41d88a6510ca08d476e8a33063e08441d982ff06a2406402184628763215c41283a7141a10fc325860708fa1204835817310ea25142f98ce314a2069c52987c10c7e382c32f8934874f)) (q (ReplayFast.packedGroup 6 0x39621f80e50672423c3b4871902e6099a333c96b11f2317c3ae851f10a217c47de8c2918e2313c3e083d50d2908460ca85610cce31b20c5c22504221a0431d869b18ee159c0c5851b9fb619ca108c2250a35051e21f86570682024c43987450e02096c18387ad028e084234bc9370ed1146e4b5893d0d3e1a0434b8567136a26ec61480c10e36146c2f68c71091e17dc15d46978d02065434b8c768d4b04240868022822711540fd843b0536039408946a38682024c43987450e0216443d6469f8d02018a34ec69d10b2216c651469d98ee215463c469b832a1a5e1a081110e9616440af815d0b0e3f1c023c04701551a561ac842713ad161e08885868d132f6c342c85517b91a0e14b8fac8d033b9c0ca467782221d2c41440d78222035a333c1110e96161a103c21917b903ee0ae815f008e03ea0cac1950616081a331cb7b04322f4a2f4c71b0a6b159c18e88ef1dbd102e224840a8a432c741118b7a8817095429a42078816081c5bd440b832a081c10c840b17a5081e1038b71032a081c10c840b17910e5e335913d16490c7631d8955122e1482103c20708160652103c207032a17a45c2831d10aa2e0a18ec5e916b617a45c28a7d0cd62e0c2b383ed0e72270c44d824105b60d0c43b8a15072e067c5be8b7302fe0c7479045e9843218ec5ed8bdd0ace0fb442a865d1ab1081e0ca82070b4a21ec11b45a596e208645e442078cd6081c16383511245081e0ca88810cc6081c2d2840b0692019c2208881015e10cc535866b05020b6c5c28311053220945b9836f884e08fc6d38f09103220cc7cb871906de2c6a2d2c19511020d2405784330cc6081c5358a150432102c1408bc717962f54188823f02fa3c222a3c31712f10e5e2db86210c460fd42d287d3142a10cc1a185471a7a1fcc2098823072e1ba42f442838b2206743d54207869216446c382cb040e0a0a331c7d30b4a0f941fa85d900621e643f988228c9f08fc7844611942a2afa063c0c9018d118e209879280531f24014440b90ee08da0b1c86702c507a6646856d18f506563088195044a2dea0dcc0570371071e0f481c6832b14140ca423b985608ea1cdc05108150db6430836c806f0e6c01b428187f20a021c1c85507050ebe22583ae841f174c10740d390c6034a118c861046110d62168462828701cc0a143af83560eba104c435041118c64288a26832b18440ca85610ace087c1128b8310e617dc11b8b628c23018c2d386108b7320942dc4611832a183e637856718ed0a0e43982828b0f162c2c346038c7618e45dd45d786262e322dcc2990b8914060bd8cd884831c6c2dc4195832a089439d806316f62dc44da8b6f04822e1432e85011706169e43982368a031c6c09f424190c208da105c4230ccd065639d8063187a31bc1208500821710ec072834704160574085810f032914064da8237185221844398fdb0bae31e2120c24100c5099e3c685b28483214c11bc6650bda195c7c190491dba0a342db81a1228e1b143e485a70a6214041338237048117d62db8b2b0341175e5018c768b8b10ac0fc83590e7916e618b877e8477452411d45b1915226ea13ec00904fa0b521a2cd21082a0d1421789748903093475243778e1e1b943c1875a81e30cdc6dd825901e109f638c82c083733f3c0dc426f84fa3a141378ff284fb0a14687427186ee1204747827d1ff109b60028271050e09b47ff4271a06609c47f9441f8c62107a2d1c6930d361c222b7c1fd11b115666d590f0883f1ef420f43978fa60e5c44380fc8a8f12ac09c43838ae60e0a299c63d0c723012298c1fd0d99084e3298380837b10f43e781bc831721843fc404180822c2457a81791675036e21d802301b6062c109448189020dda297cfd30dd636cc81e40eb888e113465d40db81b603aa1b0c361130d137e03c84de8a5b18e431d8c868a3f362c63b451987e6225c3e983e50e2a0b0c59643ab84aa0eaa28bc90b20750b1e33582c70bf6248a287c33708a2019a254c56121d1117e3a4845e858f0b1c199c43b10ee195c16c894a858f17ec39d428b87da159c6ac40d18cae040c163890120fe0ccc77d80d1086618a4824871507f20b7c16c84510952332c049879f0f121e64145886f04c21bec275c0a90ea912a61638103066611e638a82d907f210cc0e0433390ee040a163c65702060b1c6658d7306a10b1e0818d95142a262432b8ccf12020b1c595852d10ee2c8423c916701010b1e081843310ee230c32b8901199e36540688f83142a11641468b2110560b1c05788170dbe0ccc130870a88b3008400a81a0806f195c01b440b9f720344181410382062c8463982210c162dfa1b1c87507110c8638d851a841f21cc21e872d0642361a069c7470b46458c098836308161f9c0698031041d0db616580d286cb36b428d435190a20d42103c7c90339040e0818c988347257c210844505320db44de40eb81d6008a081cb21044e31ca066c4a91a0e2154684405f8cd2040a01bc05f08b210fc0fd87cb10c200dc1468edd0f921f3c34c81a3040e4334066836516561da201bc43f10c20a3439780370f9213aa058c43f130a02c202fc861059608e402f84eb83461fb442544b58cae0dc6430837087430fac1d044ab8e621c9c01444a990b6216468c433386360ccc669440d91021032252c3f91359125e39c84568907) (q (ReplayFast.packedGroup 6 0x20bc23b847510de0f9c4d2830c8a1721d42fa446396ee215c5c24361853611541b0443596c22eb40bf8b94840f081c1338099044a033c63743af875e2fcc0be8c0e875f05e40bd8ce684cf0264647809904ce0894637426784ce0264072811319120ebc42a8c8c875f197404c866318c6072440781ab0fb6270462988990332421c64342678132323c04c8207075e2164290826718dd0ebe04c8c8f040e17c407280991912089404c852118de314c1a4880f029a113c631439b9686031465642a582721f4c21c85d307ea118c44b42078cc602661128098828f2c3c42a8b0c8133051c04c88530c76039410382a5087e3b7414687c10d8a033c39d8f8318e626d40b98c290e6a1c3c3e58945219a313c6388c5f084e273c1ea835917e10dbe218882e854b081c0a380630132214c072866b0432248c0ae83c517b622ec1a18bc905b61c6c1528435179a0dbc5e542a588661edc2e690cd0c421f3c8d38efa840f051c04c8207054a0ebc34e809910a63b7438c843f073622ec7c189bb186e328c625817301823654461831718ba25e428d43af8132051c103869d01320394285863b10aa214c14687c1087e365450a8c5b192a273c4a6890311860ebc28d42a5828e081c04c856f0cae0a941cd456f8cae215415283968a77307442a8c1a840f02640a3820710aa147e10c8bda8a3731a442a8c6a8a17326c42a8c9c891310b4461414781a6051a1b7c1ab03110d460d58c5e83ef0c443bb418985320d64213823f03ee0c444958904828f0dbc2f8818906de0d4431d80e50e7631cc63c8c29189e3eec7de88511376109c38c87c118e203044e7894d12a6240c47683af18be051c7d08c3c86a302641a882678862214c1a4826688bf0f84785436f83120dbc031444b88721f4c09c841587d60d6c3c9436f8132214c3358433142a086416d8923040e228c6be8bcd17920d246bd882508960c4414c80af033e29ac1b78bca87cb118c1f241898132214c335872d087a3b742e9892300c634841a3841512e9058e21f865710c61d1c0c48591106e458c3d980310dce1bcc3d68557028b05144dd4099844a088c0b180990a16018c3e581630a16018c0728c730cb6026431d845f0c1e19cc4b5894f0911142e04c843501ca0264285865b019e086431d866b15fa0b6c5e584270866219c1e2882f061e0d245e48bdb0532159c38d823f213a19ca285c0cf02b9122e0d58b16891310fc4308945051a1f042c3445f81a602620b1c16300c626d458c41638132282410c816315f907de22481f682c7058c04cc22501310a7614e8210878f1bc44c140f18182142c29d4099813203c41118b188757451c1e381a086771f4c19d40f1813203c41cdc223164d07de1ed83aa81e302640fb822301e20d4432e8b251622159c38d82fd0a362c4a078c0e501a20ed48248f830862197431d8b250ace19cc4b4907103920fb458b8b13089e0a6c078856f033509fe2188a2883ef026453e4113886635f204cc09903ee044c63c80e51dce2d9c31d8ca30ace19cc4b5895f189626d461b89bb0e360a6418b80c10566109c6ca8c5c82270264072827f0226197431d8c770ace31cc3398c5f0daa25a2089c27f03ee026432e863b18ee159c339896912d641c44af88f907da30f4088811318521c6c32b843f05c2313c1ad87d3169a0fac3c942e1884e0c9c1f0823f1e1e0abc06084070d2d09fe0fb80990736197431d80e505c2159c22f867312d241c41f6827e88bf0394170845f1dce311222fc5670cba18ec01c42e198d2326c0e487db101e06ac4e08c5b113206641708c94873736e40fb427f83923b9c61d41f7840e03945b3809902ba018c31d821917b6159c339896920e2117c1f684891791057610c8bd681ab1e1c3c88edc813303942d8868118e63f7c13f83410736157c2b082bb02221d2c28f87070132057c0ae880b0f5230a430f800301aa07dc11f8c4e873731e431d867312d241c42d3427f8a3e1a9c2c88873012617c47dd89bb20920e6c38087430916053c3b8827e8d4f164443980930e021a7e3a187ac8a3f1d7428f468180c616c61a485b10bb310c4440826784ce02ba2d8c3490432039444085d9015e0fbc5eb8bdd1796203c5e645a78392051c62f4587989e273c6384099821e026222fc1c9179903960728b7b044a1a7c0728c6e86cb21dc2db43218642216c42a8bb486432f1442c8bb2832b2e3442a8b8e81cb0654072832116ee0d9442c885b08bd0d9619083650e75117e5c2845f17050d962d880e506422ddc0ca8b850cba111c2d38b830ace018c4dd89b501822dbc38d832b12ba1cdc2c38b790bda2df4247836509510c860ca845101ca1a041638aeb043a0c845ad469f832a114434082c7064229f22d3c5a700c5026604c815e8d3705fc77a4695964e216458c468d964e215459245f5887e195c4dd90491f0625142fa46679666215459845b18d1a0652072c0e5058e065439d8a7d0a371144190ca15112e16c2133c657001d084622a912283172c0c0648bde81cb065407288531f660394340869b0d3903961128681032a03940c58c770d1a159c31d851a83170394340863b032a117c7ed82110ce503960c5868118be1a7c0ca896912d641c449e894f0cce1a3463b85670c76065463c8fdb0896210c39b85870bda31b4638848f01ca26ec61480c10641) (ReplayFast.packedGroup 6 0x4fc49c832b0e36108c22d85050086319c65083d910ae119406f891b193224f44a785ed192603c42fb8c8081e318fc0c882110c3203c2108c5630d6904fe09f845b0a0a349c021413f8cae090c38d845b0a0a010c0e682111942215c11b85ed027e0d6c3e983eb111504fe4dd80c120923e0c3fb81cd18b20f7c40f813f07561154623421184860d4c21f81fb06561c6c211845b0a0a010c4dd8ca11932030442b865f0e0a0f8c232891b12be23e417082b3052e0842121c45b0a0a010c0588d268423311c1088c58827f108c1f34139887e23d208bc873059601666c387c9050500c602180bb027e0164439834118b20fdc3e9813909421ca4209841906be00c408b86f5060901666198243027e010c02c82a707a2319a153cc6706b2108411f829310e6324c7df894485271dec0bf88c484bb0c8c1b38d8522ba3b22121c0bb008604fc5ec80d58cae10fc83589bb01260ba43a2810d04ba121a02cc043027e02ec0c28c5901aa09441ee834101aa0fc4302818500b2324c191823f02fe090a144c591054d01665f38c1317ea08fc19183dd1f121ae402c87031e3640342d7901481ab0d0432b843f20d626ec1748097021a09640af80d5090d04fe09f8c46845b1dec0bf88cd11f63bd20d1cca70cae10fc83589bb1f6a3eec0b980c1198a1c647be413f8176010c069813f034632841168caf195610e443983f70bf625143068cbf197a32d40d887db091e0f5c6578255051108b605d8043027e068c11684250c8607e40698ca1104a11141898299019621cc62c83f702721c6415982b911de0d5c44e82ed1ac908b611680d31942097c5fa843910e60fdc2fd8255128a183460c8c13181a06c43ed848f07ae0a268168f4d1fe108b65fe8fb519ad068e05d80430346097c12841bb86b220944718409107a241c3b341a3827e111402180d306260a641738643019606ec41281a306d6246c1058c6706b2095414441bb819607e414c831308421114021875d19fa0d641e881bb10ba272489682930b8a0ae41168d168527032c14c882704aa08fc15688eb11de239447d889d05260dec3bd86b10f8506ee14c83130842082c48d895f03750b9e0d98bd885130a64189844511e62414173883d075906ce21083670cae10fc83589bb1f7a05cc06087c1116608240d9425f8b22195c21f906b1376024c25d82e884130a6418988fd11f223b448d82b30512082a09fc0bb008604fc104887308963162104cc33084a0c4c14c80cb0c0a324c3bd88cf11da06ee11f82ac83470c4c21281f91196068c102413f8176010c619813f17b23ed462c413f827e2f620c2c873089504b632b843f20d626ec0dd82e910e63b74390872901260fc4096413f8cae10fc83589bb05d206ec0608173084221cc76e828d0e321f047cf88eb11f606cc3948721079e024c096c0c304bd046e43185910cd2458c096880b0aae1bcc08d40438086322a087c10f0045010e63a81850176327c021813f06720cc41e7834d07ba082462c433190ae26d42238bd906621094232891920e2035c63381c902d1064e2c58550827f010c4da836917b20f74212864303f2215c4128c47069a31642fd833b032632640b98c930d22197c2d089bf1196243c10285090a1a04fa1b4c33110ae26d42238bd9084a119448c9071188e1a440b4c5fb1931037e2238a848087327c223885702d20cc406f85df008611941e7834d18661c6c012800906da3162021c5df0662246c4af88cb18662f6438d80cb0c863c3c158820518b208f40b987d30085037e19889bb1f063ed4060817301be22cc1b48c3309ee31621b6c4390fa60d6c10884d70e4613a21b4ccaf06d212341474369995e335c0dfc71b1e1d037e7c1818301be0fc44a187ff100a0a320b4c369037e05a21b4c857088e26ec7da80c1188e30cc62c84230e3600942468fa082d3215c2ef8c4718662f64633831f0e7205a20dfc8570bbe111c6238c3317b20c7c39c871b0532032c1b4870511ce197c4788c9905ce094c0df4169853205a41b4c71b079506160c28c74869b0f5c63342c382a60012150c42112be22441b4874e830b0614650802990c200a20c2cc9f030a1744650418599420a84212820103f202ec1288c4701960cac38d8669088a3e7c477891710c236dc63382c3192641940c28c58858706443068c8085432f6405d80b1183e335466189bb12ae1c6c0608d171f3e23bc48b81910c1a34420c8c5630af906161ac825105320d3445c823f04aa370c58d4131830a0644011405f8b160e12014c2cb087a04c402f837108260a8423d802910650a863118727095620b41b687be83cb32c40658c0681772e040dc8503111e2dec50a80bb03ca0ecc5be887d19c2259c324843322ce181c15082bb001e205424780af058634d437e902b1d2a0a147d843b390fa1924219800f0381079689d8af8817721f4670850b05b2365a05cc67f19c2259c362887d0c9210cc0f286990e6a02e405d86a10e1e0eca0dccb81111e2e0428d8b7716f603cc2908aeb066a016c30382bb096a118c325843b20d621d47e481b905b2363c5be43e787ce3b7a2b7c3dd1741146e5c085030a3514868a78af88a37142c02d450381e62e0223bc4770bae2eca23bc31f062e2e1a1f3c48d04150ece1f387c70cfe07ec33083b30c6a06bc595850318a216a21f3c1fb08a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3eaa126c285049a3f72098c35b0e4604c40ff829c862f2f0c42c8bae861b2e1442c8b7685431f4c181843908290576153815d050606461fa887703210a0e6ca8a7c8373196c2b98d590d210576141815c82171644085415d8cd61cec13880630be21f2c4da832102ba11145bd8b83170a06e45b7428385420a0a182cba710aa2ea2175c6930d1e1fea104cb7503922e120aecbab04122ed2078c15d16fd017e02f80f105c321ec15240f185d6017c1538c9b01e2322417083050a3230c2182c3051f6a0b6c5eb430590a62154778845319390bf65e38bdd17b611340dc4191815e0d0c0c842f399960392175c5fb05d5038e22680e30f290bb66858b2485d7017c07880e48367147c5c1405f80be06cc639821f0be22f5a170c09916fd06ce0d982e085cf0a6418888c08597195432680e70ab106ce2f0805e82db18f431c8bd480bf017c0d9816d193506ce42d8c7302db06cc170405f8596326c165805f18e605b47da818d843e2f5a0b6c20716fd017e16582a718e60c7c08184390fa605b43ee88bd18622d9c64e87190532108c39c82fd0e0a115c2b680c1031a018c07f805f18fd06362fe818c85c317ec072418d8e7606343f042cb85c20b2c2fd806285c31cec7da87e085b710ac38d80cb0a690b2e7da85fd01c90ae615c831f062630d215ccc77062e30a2153cc3905130a24153851903210ad65e4821d16250a9e61e821f1f6a2f22144cc3905122dc4150c0f1040d0a5e2e9818485132dc4141c2070cd61cec138c5fd1a51090e21c858884772e7c04c8cea846f337442a8cde846b21545fc415582aa1a2c138422d90aa06e618b81b884132e1c2268bb308ee06e20d9c8530365079642d8cee8373197439c871b18f906ce32985b683470d642248928833b3e6c34585cb0c5e408454086e081bb457406e410f8b0a39a40878158828308fc619409f8106070a02ccc33047e3162021c167223d00c60188043068601644ca8877008501660188043068621dc16581b70e5a0162021c043013e349a021c031008604b61a381178e5a045a021c03101aa00c428188710085035607487330281027e4da8031813e03542f080d5013e21cc1528031039a027c06a811b8be234a2018c09f01aa21cc28188b10be2023404f80d510e6140c458803118e904063a3811a81d716740af406f86821d2c03740d5813e06e44cf80d501d6362412840eb8372027c4cf80d5196207340188cb881ab027c06a809101d5038e83a840a81231cac439865310621f24660872f0b32040475f819d01c602443d340eb8372027c4cf8cdb039a00c467440d581aa18140dc40d5813e21cc0dc899f046e03543298d890e5608d441887c1025a22cc4cf80eb104a311c1c784270532319c11f8930825b0354329809f10e61cac41887c90b12103c39782370372267c63a83f10b32082411f83dd1f5606743f280c30ad50356213809f0372267c09681a31a0633fc679835901aa301c459822c81ab06e404f899f19e6035411d8c46834704b40dc809f133e07340188cf7011a06e404f899f01aa06cc0d1412d884e027c43981b9133e04b41218d0319fe301c0f2877b119e23b411f81f719a20d0422a82830e320a22141c4270d060ad2121c1b9013e04b44cf81cd0062023211bc09f046e24b46504237813e034c11b423b813e3eec7c189bb0e3205cc0608f4a846f06e404f899f039a34340188d14841308a41df41098212408a0dcc1b9046e0b6a0dccc59013e06e41a48237142a067c66580bb086621ec7778c4714d60c4410442378372027c108c87b069202bc1468093102e08420dccd29013e1a8c0dc423590e60d04329872b0b321cbc1fe8830841325c432741b9837232c466d823f19a20c445d883e10532027c2138fbb1f7a214438c87c11a060abc0be8908837334a404f8d891f7a3e0c4dd81b90f8205cc0608c47186631641f1823f084608241bf42118b221a7a0abd15d0b96055a0a0c6530d55027e0a0809f03230fd40b4c433112e1f4c1f24141836e027a09fc42b1dc1027e04f8c7481e3194c1b2409f993e027c078845b04a1027e04f80f11a49037611488ff0a71027e09f819108b6010c07885df19420d4c0b48c6701ba316442b865306561614088834d051e037c48e8c991136170c04f87370ea21d5c64081410dfa1df206ec85717b20cac1e88359051e037c48d8c9911f2037434d8c9282d306446508353170204fc22d804301e22f6432985df02d231641f488a682d3215c19583dd047e009448c891b20e2257c47c8169052e101c1bc817f0422324c39b85ef0d0e210a108c1110b0a11548e685570cb20fc442087d912860c3412d8bd082d31d3c11a82ac827f0644078813f0656177c6508c4718ce215c3bc8919069a1194882844719a904fe11b819108b6010c32980f1188e04fc62c83e906b605a421c82991942215c1958691137e257c108413f988e0a64650885706a60e3c22d80430656177c11d8c99027e2464012413f988e328439c885706a641c4478884305d6196407f84fd027d08ee14c8857104a0cac32f869105e626fc4e3895f12421194150823507fd08de22d80f11a5104fe29886650b0a0dcc8ad823b097204fa108cb4d0fa61c641a58394812b12fc04a419188b607ac021413f81b22682078c43f024a322c64f8c3308b614140218d250486) (ReplayFast.packedGroup 6 0xfec63440a3937603040514155819e10cc1fc8d7d190605a20a4c0250866039c08d8149004a0fe415b80250866039c1fc82df1afa320c220860d02aa2f5464a82db188505560aa8bdb194631a42dc8c4882ab1c6c2b3829d17921d7c61f41499796316c16d83f919060a9a073c025133e039c0128db9004a3e0c4dd82e9012e046c21883f910ee320c13a826302a9039e012899f004a10cc08d887714d60fe415b8433190635f40b6814902d2039c0b682df08820fe415b8433190635f443b8653106a1f04104842717b631246348c9519460a641ac817f07a6209447b416998ba0a9c62d8c4d0e72038a0a4cb670ce625a4838819d198e1614073cbd31912323c6468c63188207e440040a38e36159c0b4402581463e0c4dd80c102e6255c0738025024b049463840e7804a039c63740ff884e08fc07f4025814600940738c2d12ae3e0c4dd8c2f02e60304092cab50c761584247812512d619cc30a8613076d049649e894f0d7500962fd8024821f069c0924025821e0092092c4431991043e05880a2804b089c087802502062c7c2d080e706960a0c5788b6701463e0c4dd8173018204945928fbb01263ef438c87010f8216d44a68953129e41c4476896b0e86348c0e48f9f09521f6458b8b130576096c25941258ace03b4339410f92ae028a012c02504be028a012c0a312ae039c29680a316ce046c01286730c1a061415d402592e624840878c9718aa009464a410f92d6253c7c181730a5a043c6468c9b0b4216cc2478ab4821f08244b5895f1f0626ec060817301da32240df8c5681db0cac4b9892112da226c4b5894f12be108c2d085b50f820c0c38c82b30f020ac42028287051d039e07380ed067630a207fc3d306f503b60768d89014503b608780ed187a0a6407380a31f06046c09c8c7716320cb4627812501fe08f2076c0a31f06060c087811b027231dc0738b19065a313c076819b024b0d5411f8ee3024607c4732410f81ce089c08d8b1501463e0c4dd80c106aa0f740f9825c81cf028c092840f1ad2060c07680e702ee1614734810f01360b2a051c2410146082c0a4811b0cd60944098860512ee034c06580f5119625ac466895111920cc40bf863d03f23f6c1af84a9104a0aec2fc818d0b420b5c33940a38482028c0f482308483028c0a4820b06a61f840888c3d0cd6094408d8131048225dc07d860518e1090605180ff02920d4c3f08111187a0ae43358251053208f60f58fdb092e31e2118c5830781082e5e78149843e05220cecc5b18ba0fb415341498fc22f1c051811b179608c40888bc9088a0a6418980a301fe046c11f83dd0416246443988f1033a0b94173814904a60dac1f88154846308c45e98bdb178e046c5e580a301fe08f40888bc9088a36dc1b583d1051e246447882e6847b0bf411e423184621f8211ec111179108c6048823103d60d92118c66b04a20d4c19580a301fe04445e48299092e07ac5ee40a381461f820fbc23f17f105a618e88ef1e1d028e30280a281f71dec283813e81d70f746c24025888e0092051c0a303d2046c3358251026225dc07d80ea82030c4414c81f7055e030428981590b96001207dc42712ee2afc5e7833101961dec46788cb11da25ac08083650ce608fc0fb82cf0aba30f2075cbcf06620d4c065877b0e36233c4768f0e814707a455f81690202046c098866b04a2109c4bb821f06ca028c5e4831305320f7411f820b1236247c4af895503ee0abc289867281470d941a080a3059e19cc1a0835f088e0d944b4907110861cdc2c8882901f6115408440a3814603aa0b4c11b0cd609440f48977043e2afc1a9856702d217445e482310ce6196c2fd818c84631114098897312420a3c1e88db706d505a60f4897706a6159c08d8169026107a604881e906a608262b68ab483d3161408d81e881eb2f3c07a833083d304c433584e504a105a60b6836506be0d4c339844712e624840124131989e087c5e540df88420f4406f411b823618f431c863b026205a40f481990bfa2df41118b1e83d304c43358d2906ce0574216832314f905a61038b6503322eea098c11b0c6e41fc31c863d0c0a2f5208dc16902621cec09881690cd6046c09881e901ca081c0b4866b17062dfc5bd8d290ace196c339896920e20a843e5820883d304c40b4866b04e104c67da8130830b15840f44131826208c40c2413182d206141b3813100be196c144866b04a20d4c15c860d057615b411e87dd12ed08f6339896d113625ac4af829905b61c6c1208bcf0e6e1d3c1fb87d310c215dc11e8b2c830b05a41b3813100be196c144835f0c1a0aec1278353030a05a41b3813100be196c1af82890c1a0aec127835306d227144aa86730bc20b3a1b5cc5f043e2f32098c5d102610d7e1af8c7886632f5410f8c70826305a419885fb0c1a063409882bb06ca0da44e289550ce6157c2b68353068219da1b4cbe3043e2f921b2c65d1fb60d7e10f8bdc86a72f6c1a6c21f18ed06360c68c7286633ed4198434b98de089c58e433b844e2c42198c1690fc10a0e63c8227164d05a61b3816902ba10b4141832387ea320a141c16905050c8658b822316e90c7e5e3821d162105a61f98168853b0b6c17e4133887221cc3e988350c4620cc41184d9026504c61fb843902620cea142c0c711d230b2126c24d09023a3a126c24d11a6)) (q (ReplayFast.packedGroup 6 0x622088c09700de03d40d9408d8af2044407a815d012e03540468b5e81ab086406a411181ea025c2d28853005e114c357809701ea0adc1e28343190a00bc219885301ea05745358097142a067c0888433142a08640a6812d8ca6003a088c5cf038a00ac12a823f1e0e3cfc0e78b5a81eb00bc429822f01ea044442a802f025a064462e412d805e214c3dd834307f203d40888855012e0d9c2198a1514d6312c42a8bdd18d6325c61b81f908520f4c0bf8299047e36bc0d1411190a600bc117802f00de04440c88c5a822300bc42987bb06860c3c07a806f012e0b7c2208c4917b607e42148ca3186a31a414c83d3037503d641d802e811b07ac0a4402f822201bc04b802f10b60d4a017c09710a600bc04688551f860d7a046c06f012e0d34604402f8ce219bc03780970d3a0dac61e802908922f3c0fc83530cd600bc215829903d60234065813f0e3623bc476889d122e081428e81730c3a181448680f506ae211c098406f80de267c09688b702b904b6096806f11461644429809700de267c6658149086629ac099414d88522dbc5bd8b7502522df40a2c35907a60a4a099c6710056331c06a412981aa08fc5b74109847e2f1a037c0970cd634a40848853048641941fb860d0362025c069812906be216409985d3052e19ac338808d005e0aec63880cb091e16442e78ed1205201bc5df880904d2410413d8ffa8253025c0948859179d042608488590253034c04b835e822f10d4085850082130424088c66b012e34a2084c60501221834084812d012e14cc3358c710b4204c412882bb18de05fc2478d3f0ef50426338809710a616440968c0102120014114915d0b961a2c47f81590a5e153c3d3406f8e9601bc08887a0821705e40be8c0482132f8411f8bee812f214c08486571dba1c6408581170c36033c4da89011ea205540608173012e05740898305025221545c98ba10a8e2e3a094c15d04762e347a58b908133055489f8098812f214c76e828d0216045c4da86571ea20e44480843f04ea042431482e904c60fe404b860d02761d5208bc10b01621a72085c21102c6214c6d0815504be0c3204ccb8301323232084c8532152214c1b786a30d3903ee2d085b50576254c2478d6681db07dc5f440d7812200b2031cf85005b0524051802d00c60d0c19e83490236035406b8b7b170604245b740d7814605240168063067a03541a4834316f62d6c5b88b8316de03ec50a8b7c80c700b407683390236035c031814901462dec5c18b6f16e604262b3823f020326ec09c82c281db035c03180a3029203545bd8b7716e22e0c210810881af028c0a4802d068203541a3811b00c62dec5bb8b6f16e2108411f80e91236257c2c88145020100b605180e5029200b40bb80ed01ae10c45bd8b7f0cb6045c085882f1706159c339896920e209fc5ba81c910da2e1208bc0a3029203945bf865b16f605dc5b886a71706159c3398969019e41c41f68b8481af03b40518149005a05dc0728b7b16fe2df45ad865b022e2e0c2b3867312d225ac1e2907111962e140e482ef16ea2dc436780d716e61dec5b7411781460524072802d16fe03b44518b5b16fa057406a819f02fe0f140a6887b170a113c0578c85101a1f6c79e40ed81460524016817701ca19ac5bd8b7f1a522ddc5be865b022e042c5c185670ce626ec7c189b5018205cc0768b6e8217028c0a4812916e6042c08d4129814605240728367022216440af812916de055c6c14117814605245bb8b7b01aa2dc421086a7170604264dd89b5018217a45b7402d942a061408b80a301ca05243358b7b16fe2e0c6948b770cb6159c0c1872516de0cac38d819916e6194422380df12ba2dd4088873708aa04241848307081e09640164185942a028c0a48b71022e2e0c5bd866b1a522ddc392844516de08b40c1c3011709045e50a885100c503560ae8b7280c7018c051c02510e200e60128029004a060c01c80d518dd00e60c18fdb004a028c1a38c77067230f463c82ef138a255401c863d0ace19ca051c025022e028c08b81110326060c0128c6f022e1d647ed8c6d0c0a31c4254896920e2035c5f185fb18e5045e01280d5030630f46378025007218f40148c791fb6045c1458c768307087c01c40e988420c644cd4039807204b40124039804a21c401c40a381d216140c14039804a26d401c8029004900e6051897706a606142b3836517ba18ec0c580391791062e012856706ca18ec339896920e2035c1b441858bf62f5a051c0250a0a41b405141838672179a0bbc603017505b60fe836082bb0d9c0ae405f86ce017a0aac1cd04cd026628280988293073410340e789ce0aaa051c02501aa25da012c025142a028c073811b184a00941fc8881029210c43eb88c31846309c47a825507a63fe41dd82630e0209320a4c025133e0c7a073c149014630d4012811b184a0fe421988771afa0adc6418c27186e308c1e982550e72145a051c60d014605540128877209226ec0c787151dba039c6c4862d0f3e21bc05482fb0575039e01288770862039a0aac1550146009466580f9086622041fc811b02d235f4535823f1f563b041e9816d01960e6a0b6c18b17f505a658a821d17950556051814984560092073c3f90381028e2fd8025133e046c01280e70292055405189bb01823e0c0b9865708661c546be8ccf061e) (ReplayFast.packedGroup 6 0x2dc45c281b30226145439c802b190900be1008a7c804f006c013801f01460094100866b1a5a14640b44027803e009401784a5004d00be00d8027003e028c0128201056a26ac014821d003e028c5938025058e2c8410082ed07da27044838113162e1f6c03740278036007c05182010fc1006e00d808d004e438c046801f004a26ac01740278232026401c887b004d00e608c8038811b006c069802f011a438c08c82ed01220ad422880d48123046400f8025058e2f5c28a861103710236017801b01a6036c00f809102363e0c0b989bb0182195c1118119072e2dcc046832d0226333c1fd8b748123143c32b811904460e5c5b88713070500be00d81190fc2046439d8f8302e626ec060801f004a065c836801f024a31ba00dc01b0122007c0178ccb10f605240168ae909fe0092017c01b005e024600f809101ca024401cc01f00721cea00dc0d3003603b457e8ee701a6044c00f80a3005a06cc5e48739179a1454015c0e3005503b6069801b005f007c3358b05014634a200dc0ed01b602441cb80f116420b1c08980fb003e046c00d802e81f7007c08d8f8302e626ec06080910cba2c545898aeb06422c441f683d506b2109c38289bf0e3223e41be830281e3036c048801f01e241b408d8113003e2c54575880f064103c60a48aea81db024439d80911696197400f8025032e41b41638af1168e03442b3867312d241c41f681c9166a02fc5a040e5876a21ec012802681a700a45ee80d301ca088c01480db170903960148c7881a7007c0698029164d036e00f8ead0049034e0518029012232ca00dc66509fa10c4228865503f6006c43b86350eae12dc20f86bd05e2003c23940cd90e6009a05fc657003e0094058c1bd017e195c14d843b03f611540b690c7130e036c0e58259022a09da04cc01f0073362c0124029816200a400f866b1a5200e4696409786520cd461a4091803e018a046c01f004a2dba017c01f01ca0b1c012402990f2007c01788670e7e00a40a48107012d00a60468029003e046c0128b72811b0234067809110762d6a048c08d142a08041b388670866114c06a82b7078a0b7c0898b7116fa0a041a18c850d5e05fc12a812914d63c1a046c1a5029100be0d2802c803f214c00f808d005e03b404887af03ca08da048c08d020100be0178227012200bc04685f11fad0246069808d003e317442c8c4e805f034c046802f012217c43f04091811a007c0178b3910b22cfa046c08d1b2a02440668099005e087434282ec8123033404c8090811b0264046801f18b6215462e408d811a007c10e80cf1795026642982a50e7e332c0aa801f16e6214c1a2808d003e332c62985690866120c1fc885301322f2c20687bb1dba04e4227862d0f3e185c1364099843a023600f802f1629007e076808d003e1a72046c09901f603b40aa85150446023204cc0fb01e2007c07688530212041c04c40fb86ce03ec1518139142a03c40178853047e19c44dd8989000a3dec5954109803e03b40ca40fb81f6088c07d80f1043a007c0768b6b10aa2db207dc0f1003e03b401781470432007c076802f15f2215457d40f1803e00bc429847901e2087400f80ed0d1103c600f80ed012300bc346408d803e03b40178666803f00bc429808d004e03c4113808d137603047c188531dba1c641468da112ae007c0b987c10ce219bc0178c7101220d2a078c0ed003e00bc34a40918bf6040c30680fa803f02340178853003e009e0138d80803f023421888530fae0d9c01786290f760fe44d588f51b024124306862d003e02a41308754811b00bc3f0808d06ce00bc4298345063d0236017866b1246023410e802f02120a8c07c843306ce214c31483f914d60a14078408d884e03b40848155005e02445798ae902262854577808d15e902461518433021200bc4298629142a0242084cccb020300bc3f040c387e2030c1c640f5818a1722078c109179a0f4c7594027804e18c2076c0cd005e02c43f040cd8052033206ac2df14f9033642990a9005e034c04bc433069e25fa048cb1f16222c5c58e809715f901be1e9847c80bf2c4c1138c3c805f01bc4298101015e01bc06680f501ca186c07680f1012200bc19e805f01a9040603780cd01ea0394219812c81db01bc4298433019a03d40728653106a0d9c083872f0496186c50a80f1012220641b381b310aa2e1410c80ec81eb17ec06640f180de03344cf82f2819b01bc01788530ce20644066872f020e092c2c2800518ae08fc61840cd819a0244017815501e22f0c42a8bc081e3214c017806f012203343388113032222ec50a87bb07f20d0c078853b191230c46328c91012e315a078c275137604041318153029e09ba066c09100de00bc4cf8ccb02aa2dfa048c06f061600bc04880cf01e1024641d806f812201bc34e4091812203340f580e4819b17ec048c06f005e0334058818c80df03d4037809101c903d62fd806e812f109c046c23f028901be04880d3005e055418b825f031900be429802f117601bc42a8097011a0d7a037c09700de02341a68c2110b23022046c3b9005f023407a815d00de025c01780d581aa08d45fb402f805e10cc42988c3022103b60cf8b6d182e03b40be845e822303d4017808d0222215404b88530262086407a808d227e0442098c43316da2fb45ff81490356041c86f8be90e32))) (q (q (ReplayFast.packedGroup 6 0x368418188530f821e9401340298176332c10d80de803f019c0718091003e26ac0608066803f030400f8097023221ec21985d914d603e403780290162036c5e383d307f2120c0438ec88053025c00f85d900de046407c887b086629ac19280591d61007e08c8037012e046407c806f01820c3c43d8433003e29ac051811b00b2352407582990856039401482ad0f1e239a04bc2e1016902460338119006e038c0338ccb093501be08c809080cf00b4071803100de026443d84ff006201bc1708031017e332c219887b021e035c03380f9012e29ac1e9823f07f23aca04cc031005a01bc01880371a5900b607181cd005a00c404c82dc818f00c40664099806207340664091818e025c04c402d81c621ec0718ccb086600c40e68eef01a60a94016810f021202fc03380d7012e02441ac83d502f204c2016c2a5039a034c2198eef1996085405180eb00520394074802d05320c5406484271dba0a347c1835907aa1c643e081731d79034e01883b51245032e32384fd1a85030608c8037093502d608c8fb51a59025e04b80ff0196024204bc0c9018a025a052c11702162fba01fcc5b02f200fa050c58d226a45a204dc17b01a5022e3ae8012810f0c3c18d80f5020d010e2e380428097012c29786eb110901f67248e4d099a393a035c0f3006101861f183db19e101462c78030809714bc02584cf09823a6a025ce95099240fa022c625095d00fe62d817d182900f62188246805f19241c5402397323f240d0401f805a0cfc017802308da007a011c02308a23cea017c877085a1ab4011c33f08de0fd400f401390ee0202007cce117321f443058988801b056c77e862a8013003c00681fd0822114400486a5021a018401e8471009e036405d8d7907de1e12004c00f08221144238800f03fa002413e80ef05a9002600783f50012005403e8073049201aa004c00f00121c6400681fb007a00fc16085450a9209ac491400f867a003420886270046003c009402383f6248a009c883067e0cf419b8411038100361fc841108a23be4228841108e201144d681751906008c009859f022a00340fd8627001204dc38c80a5117e3f52006c1150c6607f42088627083607fc0f7839309ba268c0068538804707fc0fe81150046004c208841b08a200fc17a833f014201440258049072600bc2088ef8807f00f401f809a80a304540098051007a0cdc19f80a1026e022c0f786bf016901460ff81fd00460144043409b883a1044004871905a20b12009c41108a22e5c0fe833d05ea0cdc19f819b03fa07fc04d81fb0c120404040846f018204cc009812f1a6615fc14241018c4e02fc08080090e361c6407f84990c8104de043868b0115004e0098d4b04f2353a099c1fb08ba021a009c1fb1a66004c68d40c18abe04dc09e8d1b00121c64162406781ae043c099810908a226ec0608f8302e6195c667887700ce1c64415830f12f202fa099c9bb01823e0c0b98657021e035c1ac83d3026202fc6b9802e8263109c14c8311047e20fc156412da0da0b72094c53d0c690496278804d23b5006e00d89708177006c05d40b7803602da040c01b0101046e00d838e8223006c5c5410f80362d12084c01b166d041e00d8ca68203006c5ac40ff80362d4207dc01b10bd03c600d8cfc81db006c5de40eb80362f62074c01b1915039600d8c6681c7006c64f40df80362ec206dc01b1955035e00d8b3c81ab006c5ce40d3803633b2068c01b1749030e00d8b68817f006c59740b1803632ba051c01b1865026600d8cb8812f006c608409380362fd2048c01b1615023600d857480df006c57b406387c60f6c5a040558c92015202fc54b08d500c600d803080b3006c02c4037804a17ec06840278842043a012cfb50c1600a40128895004d009600d8025006e017c031803900de36247de8fbb0f821c646198c6719160cbc0a080c915ba03fa037c01b00720204429809701be319a031c01b00be009401b8027041e00e40408853193e319c19a80de80bf009401383f100be04e4037801b00c630ca037c3f108aa195c0fd88511f7a3eec04987cf0f921c843a2825b0e021fd4061827707921be42ee838080bf017c01340378036009c01b8ca080c70d54075405f8cae02c202ac8750471009e30580271f6a00a600d8c58804f00a476d801b188e009c76d8028804f006c0148027007236244288fbb1b16322c6498719186603247cf860d11de15ec640403980362c8a014c0290c1600b600d8c468053182c00d80270052197c64f8857005a0bba014c01b194211a45914027804e00a4218887b0c5226ec66583b510de09844dd8ccb076a21bc1b3904904920fe438a860d0c5a13aa017c877003d00ae3da85a88053182c013801b06ce06da013c60b004b006c63a401f80aa006e00d821f044a00945ad801f00c6009400d8225044e2baa012c01b004a007c051845b0fc1009600d8227003e028c01282c71642009c0cb8029164e116c836834b15e2196c0158b250ace19cc4b49071039202fc58b402d938e248407440278036089c00f80a3004a0b1c590865b08b600a43358d2d00be2c9c0cb906d15e20d2c0138b250057006c00f80a3004a116c3358d8b1a59009e00f828a8037006c00f8027005e035c00d8027005e0804015866b1dce34a2015c01b004e007c017802d04320804014866b1a52) (ReplayFast.packedGroup 6 0x10040918ee2803b001c00084f51cca000c04780111f220a447c484e71f1600ec35984db1f1a019436b80f512fa25ec850910101e603bc28285d5017607b47a04005800e000427a8e6500223e44148881f1f11000e00380010b16000400380bf09ea39940088f9105223e2438580390c1219ec2cd80bb1f362c940ea87651e820f1c7ca4001800e181c00380011f1a138c732800500223e4438582911f12000c77181270161000e0028121053e038c40f87ac800300747c58005000e0044253804b003e000c0008eb10c1a050a000c0111f2214440198121053e0002019c0111f2206a449291010dae001c7ba807101d9007e2fb8006803b001c0088f9109de399400e82911f11007600e800709de399426a8f8d00ca00447c886d7000a20342fb8819103e3e647cb8f9b0d621dd407a897b220203bc2ea8f4117361c2a00ec60d000f00447c8800700663e2c00e800501a603347c684851cc90076003860b00663e2c00f85290a560b4c7588527000e00447c880691f1a036473281f503e2460c7c48f09041a3e5c1cc801d06ea024a034c01f00663e2c2958eb100d239940978585007101a60198f8b009a01e401880a88067001c2fd800700223e443cd8e6501a23e340fa8f89048a0b2200fc0111f22007c73280331f1603447c6800703ea3e2403c8bd10dee0b2202fc245079100ce003801f1cca18141e1401f800e00447c880d90f3603347c68f8b000a007c2fd83b0803f36a42e085bb001715040944007800e004438580111f22001c73280cd000a1e6c7c580d91f1a36a414a82451e82128c2e08527017626bc042400780223e4403a8f89003e001c7ba84930b7e02b47c58f0901a23e3445a858500163d02003c0070b9e00447c886d9003e01d47c485f3101a20642f6881f1f323e5c7cd87b1011a00cc7a0806d07521f8c4d882bd04ae02b40a585991dc60f0c1718f8b1f2a034468940338be600447c885e31f1a034404a8f8a8017073c05d400780223e440038f8d01a23e2c8c18f970d621b6403a8f8900be3ff47a08033101a3e643d885d50fc6269c4d8912d23da1f0c3e2800b0b560d9c0be90c31e1100ce03a8f89075219b2003c0111f221b64119801f00ea3e2424a85431f323e542a28ee305c601a40038257073e0ea40e38f40800f007c03c81511d62151477180b311b623748ba81050232137c449803301c23c2400381651e81007e008801f1f2101d60088f9100ea007e00f800480eb01d40088f91011201dc7c580d11f1a01e40a88eb10a8a1614771811d007101de03a83cf002201340d680770062029a04ac04d0062156a044c0111f2202ec04a8f8d01a23e2c1de8088812b0f3c00881d71e82260437b81ac80eb01d400285810176075c0ee8f411e12163c0f1407580223e4400fc0df01a63e2c0b88f8c8023007c7c680111cca13e404a8075000a0aa47c580c9009a18042f5800300e602aa03ac095017201d42c080ba80eb004473288211f1202e404a84f903ae07747a08f0900ea059c0248151013217ac06380fc8173182c04ac81b1f360094046408983ba3c2200ecf891e123e5c1cc837501b6031401a401181120074002801f1f1a13cc3b18f8b00223ac4097803481130074002801f1f1a13cc3b18f8b00223ac46728f091f1e076c101812f0172165c3058ae8803b007c7c680d70c0e007c7c680d709da3e2c01d855f00ca022409e803902be0074078809511122282078c6dd0dc63e540908f74810b0744784401f89c2007c0428e6501e203ec00280e51f161b042f985ff073a00548ed40fb81e2163400f40f189c21ba440a801f027622ba042c01f0be616b200fc54d1e821ba440d8821101220547cd8f891f323e5c0468097074a1ec40788f95003e0f24042870c81e3025c04686db107a458c3ef80f113520f244e58085092203ec5e883a107c615ba00ece6502be05840ed81d51e1200747a041078bfe181c6d541019d3a144c71f40ff81c22d5c23f40f98dde2d7207ac4bf0dfd03ce25f910281df12fc25640ed897e449a075c565057503a62b882ba81cb133c15d40df899a0aea06cc4cb0575035e26482ba81a7131c15d40d189860aea066c4d3057500062638000810f0d6c0434091812210d205cc4ed0171028e0e680a28087079c02140c98d82049203ecb9900f9031e3258f8f00922592061c081007103062ff86790cea176a05fc5950b2600e205cc0bb0c02264201ec5f3007a071205bc389017102d61d380ba8163057c01c40a58dca478421e84ab0f6a20d2051c1fb005b44c40168b18813707740eb8f04813301d40e1405f80320084055402b8702017c2de802a80cf0aec033896f098901f6018807c812f1d74046c853010200d601880388003023405b8947000200d2048c1cd0149022e79581db1d15021e1f58c60809713ec02582ba80fb01f45a48d95124501f601c8fb51a5a01f47da81131a5901f6045801e80df123c15d4037806e2d22033c07d00ce3cc42698f3280cf13442678f3880b3056c0eb800c804b00943ae888f003d009644781130062016406380250bf6040a02cc0311a59006e00d80c301aa05fc076401b8036026c049402d842e2bf2014c5eb093d009e09a846f0799007e071802d00ce007c05d85e10176332c06f8119004e0ca40968110804f02ec66580df01aa034439580290186)) (q (ReplayFast.packedGroup 6 0x394c23080e31f06015402780e91ca201bc00e4011802a005c04480bb010a00240128815011602540088051000a028c01f8809012602fc05b806903b616bc015853f0c6a0294071402b9d1a03a4744883d16aa088468240258086076c0ee8064802f022404280f6802b022404280b521ba01ac00a80850012012c40a8089002e013400cc089016e01f4064819e802f0024025881b01410056004804b102a038a007c06101d6018a004c009010a02dc0c74009800a0224035801e800b021405a80b700d600cc00280d5076202348cd907b21720064062802b0012005a002c00500d600f401d800f010a011401440058066009404c806b007a00ec0078089016a001404280b7101201fc4b78d1f002a00dc446401580d6036c2588015006901164dc809900d600f401d800f0112001404280b701aa01f440a803103a6076402284b11c92037c7274045804a067c16c8076806701ac01e800f0066011402540338066011640a80d48067021405b82f9013201ac01e803b001e022405a80050066015c1c391db104601146dc80cf05d501160cf911f085a0d7200ac01515be01ac07680c501722d5c4018376807b021404480ac8077022404280fb011200f40078099010a02d405b8045004a00ec035819f009a02340e288c3085e03fc04f80c2801f10cc0078099016a022446181c48077026405a808909120712007c05101120214056809901120014057805100b2014c0fd8081001e0b6401d4053816e0224002805900fa067a021c059005a00fc0f08e4f1c920344725402d857e00b2019c033008612c40e881df01ae3d6a021c03301fa12c40e98e6101a6397200dc0b5003500ce019809b1e6e035c79c401b8112017404e801b1032038a00dc0b7010603e402e801b030202c405980e500f6014a00dc0b70112020c07c805d00ce010c7fe8769003602ac043402f816600ba00dc0bb0362006c019809b03c23ca2055c0ab008a023404fc09d0a6d021e02e8ffd00d6019c05b80430112013407080ec80a7014c29291db023e1a4c2aa4083811202dc02e808300ce010c0358ffd010e207c05580e7009b02ec01a804d01e1021e05b805d01060114043409d81c203ba043c0b30aa5010e17c8043059a10dc043409b806603cc0668f3481070a546da83b1013a03142ee821280cf02d4063405d80d6448402585e300ba07b40e2881f07de0104048801e80bb012c2f1809f0096178c05b8db50bba091402e80bd019600c4041816700ce077404d409f8112027a063c089038900a606380290f3603347b040fd9d0a3a0c0698e8681431e0c05040f181e23a12026c1db03c23c9a016c0930106013400581cd005902e604680a91d7d026e04480ba809b024c05f8db50a7a02a431a80bb01721772009c0850176075c0f08e4100263c04080804c802702ec0f081d71c82004c026c0f71e05004e05d81d703c2390400980fd01be026c05a85ac802701e402680128203034c154809b04ca3bfa07ec1d71dfd00ce0198e4c81f701ac05640f780a202b207ac417082211d405140558dca01548f040f381b2034c72640b1816202340c04013914a004a078c1dd1c99031e72f8e5b01be398202dc4df02a20064063402d82de00b2027c04f163900b62f281c2803f00b402d4013803e004a01dc03b002500be017801281df041c009403d807a004a063c0c70025030606080128197032c00940a18142004a011c02300250116022801280ab015400940ed8256004a074c2730025039e135801281cb0bdc00940e3915e004a06ec3890025036e3e3801281ab338400940c999c6004a062c1b50025030e85a8012817f19d400940b98c02004a05bc5ff002502d62f980128167198400940b18c8a004a055c87f002502a62c08012814f21d400940999106004a04bc67d0025025633d8012812719e400940918c96004a047c6490025023632380128113182c00940858c0e004a03ac58d002501068b38012806f119c0094035808201d458e4013806a00940098119006d020643b8119004a0ccc03bc0b7018501d617f8041164901c60f08e5a807322344494037807200dc24d406d805a02ea032ce831d0e03440324011a0620044817400f80721f1c0c3800e80d33a040ed8f2280cb3a0481380d92055017e0688e5c809f08541108c02808303a40758c8c807700ec33f403f9c8e3c943b18f228077013c2c785810cc2148c07b81af131500ce72780d31c9500c6019803101ca037c7434033a0523a143cd903280633a04066902a80533d9c0728f62804f3d8c7b287631cc1007e26a80290979006e0e6801b00d6010200dc3c30036007c0c081cd03ba009c1108090803f0ebc49983c3093a1a3c00d801f0062009401f403185fe00c42018ea08063074406c80310eda3dac652904e806341346528f68803f006c1e18181126626441d781db003d006e0e6801b0cf619e4073401f82023a8a00ec83d1a0900463b18e8e800f43bc4114005816a00c443b80b5007200940404001800a000401280bb006200e40408877025a0d52000c0bb0ca601f4012800501c600c401c808110ee13f409680d50176044406e8000800b0d8c05d4001864e08fc0004003892a017a000c007000213d47328003011e00147cd80111f32007404b86090b2602ea008c003000e000427a8e6500223e441488f890e16) (q (ReplayFast.packedGroup 4 0x2c2d6896f001e00540fd888d0019003e04280b50022091440483c912de16b404480bb000a02dc0488093111a01ac0ad800f09610056005881b0166025c009c011010a02d42d680890176016429e80750b460302005c011011202ec0048085002600a40288007812a016407a8093017e025405a80b70a7a002c060816b0f72001a009c011000a021404480b700f2004c028805b00d9004e0428011016a01e485c8003092a004c12280151eba037c7af401581d2021405b80a7002a005c06f8f571ede3db41d1883d19f601bc67c40179ece09ec7aa40159ed6037c7b84013810a02d4008824500123d647a9801304f63d8a009c0b5011202ec2d68070802300bc0088089017600240428019002a005c0108013003a3d6a009c0bb03ba004a00bc027002e078402f8e5a802f3d6c06c8e58802b022405d8011002e005402c4019800a02d40288103011202ec0e781d703aa00644048023004a17540108f24804b008479640239d0617547464019811202ec0ea81d7039e002404280190042019200cc0191e4900860288085011202dc4db803900920084011401d9eb203447af40199e52034479140118112004405a80b7229601f422c4015902a0062008c015002e00140288095011202ec0048085016e009440a8809002207740f08e551c92) (ReplayFast.packedGroup 3 0x2f0002206406480510112007c000881901a9000600180a90006000440d80dc8003000c0048085011202dc003804b001600a4002800080170afc6da85dd019500060448000800f001c03c800300e60392003c089010a011c001808d001243c2001c08f000500160eb8030800700340058011011202ec0028085016a02dc00780510006028c0098006800702ec0288103035601e4001805b06a2085c5e64007801e014400680110112001c05d400f801e2014020400f810a02d40088245001a0f24005808901760014035810306a20884245400d810a0224008802d0a9a006a005c011011202ec04280b5016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33427 : (runProg 6 (evenMask 217) (s33427,get4 s33427 0) p33427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h79 h80 h103 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3082 124),Z7607,(R u1 Z3 1)⟩,⟨Z671,Z4082,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2281 108),Z6539,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z3308 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1001 20),Z4378,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5272 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6829,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3570,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1193,Z4755,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5724,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2659 124),Z7179,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z480,Z3799,Z480,Z480⟩,⟨Z1335,(R (R Z4932 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u103 Z2058 103),Z6190,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2866,Z7496,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 (R u108 Z3098 108) 124),Z7677,(R u65 Z25 65)⟩,⟨(R u16 Z794 16),Z4152,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1501 29),Z5189,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6618,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3351,Z182,Z182⟩,⟨Z1091,Z4528,Z1091,Z1091⟩,⟨Z1761,(R (R Z5306 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6862,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨Z1211,(R (R Z4778 u15 15) u79 79),Z1211,Z1211⟩,⟨Z1950,Z5966,Z1950,Z1950⟩,⟨(R u126 Z2762 126),Z7237,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z509,Z3847,Z509,Z509⟩,⟨Z1368,Z4990,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6278,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,Z7514,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3234,Z7742,(R u1 Z42 1)⟩,⟨(R u20 Z897 20),(R (R Z4212 u15 15) u79 79),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1553,(R (R Z5226 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6748,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z3422,Z247,Z247⟩,⟨Z1133,Z4603,Z1133,Z1133⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6958,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3675,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1237,Z4838,Z1237,Z1237⟩,⟨(R u103 Z2008 103),Z6030,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2818,Z7308,Z2818,Z2818⟩⟩,⟨⟨(R Z559 u79 79),Z3883,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1406,Z5043,Z1406,Z1406⟩,⟨(R u108 Z2173 108),Z6402,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2946,Z7534,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R u124 Z3291 124) 126),Z7836,(R u1 Z90 1)⟩,⟨(R Z983 u84 84),(R (R Z4240 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1625 16),(R (R Z5248 u15 15) u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6773,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z285,Z3506,Z285,Z285⟩,⟨Z1158,Z4706,Z1158,Z1158⟩,⟨(R u108 Z1852 108),Z5608,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2590 49),Z7082,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3733,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z4910,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6090,Z2041,Z2041⟩,⟨Z2842,Z7354,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z582 16),Z4010,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1427 20),Z5091,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u108 Z2223 108),Z6470,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3022 u60 60),Z7560,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R u108 Z3086 108) 124),Z7626,(R u1 Z8 1)⟩,⟨Z715,Z4117,Z715,Z715⟩,⟨(R u29 Z1483 29),Z5144,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2286 108),Z6562,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z141,Z3318,Z141,Z141⟩,⟨(R u20 Z1005 20),Z4422,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5279 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2500 49),Z6835,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z329,Z3582,Z329,Z329⟩,⟨Z1198,Z4761,Z1198,Z1198⟩,⟨Z1928,Z5742,Z1928,Z1928⟩,⟨(R Z2677 u84 84),Z7203,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z492,Z3816,Z492,Z492⟩,⟨Z1345,Z4957,Z1345,Z1345⟩,⟨(R u103 Z2062 103),Z6210,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2870,Z7501,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3195 126),Z7689,(R u65 Z29 65)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4170,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5211 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6658,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3359,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1111,Z4538,Z1111,Z1111⟩,⟨(R Z1787 u39 39),Z5436,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),Z6887,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3635,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1215,Z4803,Z1215,Z1215⟩,⟨Z1962,Z5986,Z1962,Z1962⟩,⟨(R u126 Z2771 126),Z7242,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z516,Z3853,Z516,Z516⟩,⟨Z1380,Z5001,Z1380,Z1380⟩,⟨Z2133,Z6354,Z2133,Z2133⟩,⟨Z2889,Z7520,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3258 u125 125),Z7761,(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R (R Z4216 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5231 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6754,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z263,Z3451,Z263,Z263⟩,⟨Z1138,Z4651,Z1138,Z1138⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6971,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z385,Z3691,Z385,Z385⟩,⟨Z1247,Z4854,Z1247,Z1247⟩,⟨(R u103 Z2013 103),Z6047,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2822,Z7312,Z2822,Z2822⟩⟩,⟨⟨(R Z563 u79 79),Z3888,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1410,(R (R Z5059 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u108 Z2178 108),Z6414,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7540,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3295 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,Z4314,Z988,Z988⟩,⟨Z1639,(R (R Z5254 u15 15) u79 79),Z1639,Z1639⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6798,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z289,Z3528,Z289,Z289⟩,⟨Z1171,Z4733,Z1171,Z1171⟩,⟨Z1856,Z5620,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7086,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z4916,Z1309,Z1309⟩,⟨Z2045,Z6118,Z2045,Z2045⟩,⟨Z2847,Z7372,Z2847,Z2847⟩⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,⟨Z1442,Z5101,Z1442,Z1442⟩,⟨Z2241,Z6486,Z2241,Z2241⟩,⟨(R u124 Z3028 124),Z7572,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R u108 Z3090 108) 124),Z7635,(R u1 Z15 1)⟩,⟨(R Z721 u80 80),Z4130,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6577,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3323,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1009 20),Z4450,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1734,(R (R Z5292 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6839,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3594,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u20 Z1202 20),(R (R Z4769 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,Z5782,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z7207,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,Z3824,Z499,Z499⟩,⟨Z1353,Z4975,Z1353,Z1353⟩,⟨(R u103 Z2066 103),Z6238,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2874,Z7506,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3205 u125 125) 126),Z7704,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4198 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6674,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3376,Z194,Z194⟩,⟨Z1118,Z4552,Z1118,Z1118⟩,⟨(R u103 Z1796 103),Z5459,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),Z6947,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z365,Z3644,Z365,Z365⟩,⟨(R u20 Z1219 20),Z4809,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1971,Z5994,Z1971,Z1971⟩,⟨(R u126 Z2778 126),Z7249,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z534 u15 15),Z3857,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1388,Z5007,Z1388,Z1388⟩,⟨(R Z2157 u44 44),Z6362,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2895 49),Z7525,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3263 u125 125),Z7789,(R u65 Z67 65)⟩,⟨Z934,(R (R Z4227 u15 15) u79 79),Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6760,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z270,Z3456,Z270,Z270⟩,⟨Z1143,Z4659,Z1143,Z1143⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨Z2575,Z6993,Z2575,Z2575⟩⟩,⟨⟨Z392,Z3710,Z392,Z392⟩,⟨Z1251,Z4871,Z1251,Z1251⟩,⟨(R u103 Z2023 103),Z6061,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),Z7318,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,(R (R Z3982 u15 15) u79 79),Z567,Z567⟩,⟨Z1414,(R (R Z5063 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7544,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3300,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z993 20),Z4332,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1653 u80 80),(R (R Z5261 u15 15) u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2455 16),Z6807,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z293,Z3536,Z293,Z293⟩,⟨Z1177,Z4740,Z1177,Z1177⟩,⟨Z1860,Z5654,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7092,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,⟨Z1321,(R (R Z4923 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2049,Z6134,Z2049,Z2049⟩,⟨Z2855,Z7387,Z2855,Z2855⟩⟩,⟨⟨(R u108 Z606 108),Z4050,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1449 124),Z5117,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2273 108),Z6502,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3032 124),Z7578,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u108 Z3094 108) 124),Z7651,(R u65 Z21 65)⟩,⟨(R u16 Z790 16),Z4138,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1493 93),Z5178,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6597,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z174,Z3333,Z174,Z174⟩,⟨(R u29 Z1044 29),Z4494,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,(R (R Z5298 u15 15) u79 79),Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3614,Z353,Z353⟩,⟨(R u20 Z1206 20),(R (R Z4773 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1946,Z5859,Z1946,Z1946⟩,⟨Z2734,Z7221,Z2734,Z2734⟩⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,⟨Z1357,Z4984,Z1357,Z1357⟩,⟨Z2072,Z6254,Z2072,Z2072⟩,⟨Z2879,Z7510,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R Z3209 u125 125) 126),Z7725,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4204 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5222 u15 15) u79 79),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),Z6719,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3385,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,Z4576,Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z5476,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),Z6951,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3651,Z369,Z369⟩,⟨Z1230,Z4827,Z1230,Z1230⟩,⟨Z1975,Z6014,Z1975,Z1975⟩,⟨Z2796,Z7266,Z2796,Z2796⟩⟩,⟨⟨(R Z538 u15 15),Z3875,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1394,Z5015,Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z6382,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2933 113),Z7529,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3274,Z7808,(R u65 Z71 65)⟩,⟨Z979,(R (R Z4235 u15 15) u79 79),Z979,Z979⟩,⟨(R u93 Z1594 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z6768,Z2382,Z2382⟩⟩,⟨⟨Z277,Z3496,Z277,Z277⟩,⟨Z1147,Z4691,Z1147,Z1147⟩,⟨Z1848,Z5601,Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z7026,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3716,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),Z4894,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2027 103),Z6070,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2833 103),Z7343,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z573,Z3994,Z573,Z573⟩,⟨Z1419,(R (R Z5068 u15 15) u79 79),Z1419,Z1419⟩,⟨(R Z2212 u44 44),Z6450,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,Z7554,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z3304 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z997 20),Z4347,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1657 u80 80),(R (R Z5267 u15 15) u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2472 108),Z6818,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z297,Z3564,Z297,Z297⟩,⟨Z1182,Z4747,Z1182,Z1182⟩,⟨(R u108 Z1864 108),Z5679,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2626,Z7165,Z2626,Z2626⟩⟩,⟨⟨Z471,Z3771,Z471,Z471⟩,⟨Z1328,(R (R Z4927 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2053 u39 39),Z6170,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,Z7491,Z2859,Z2859⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4062,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1458 124),Z5126,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2277 108),Z6533,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3044,Z7587,Z3044,Z3044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3083 124),Z7611,(R u1 Z4 1)⟩,⟨(R u16 Z682 16),Z4088,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1473 29),Z5139,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6546,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z3309 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1002 20),Z4380,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5273 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6830,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3572,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1195,Z4756,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5733,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,Z7180,Z2666,Z2666⟩⟩,⟨⟨Z486,Z3800,Z486,Z486⟩,⟨Z1336,(R (R Z4933 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u103 Z2059 103),Z6194,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2867,Z7498,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3100 124),Z7680,(R u65 Z26 65)⟩,⟨(R u16 Z795 16),Z4156,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1502 29),(R (R Z5208 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6622,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3352,Z185,Z185⟩,⟨Z1095,Z4531,Z1095,Z1095⟩,⟨Z1762,(R (R Z5309 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3620,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u20 Z1212 20),(R (R Z4779 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨Z2764,Z7238,Z2764,Z2764⟩⟩,⟨⟨Z510,Z3848,Z510,Z510⟩,⟨Z1369,Z4992,Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z6286,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,Z7516,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3235,Z7743,(R u1 Z44 1)⟩,⟨(R u20 Z898 20),(R (R Z4213 u15 15) u79 79),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1554 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6750,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z255,Z3424,Z255,Z255⟩,⟨Z1134,Z4606,Z1134,Z1134⟩,⟨Z1821,Z5502,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6960,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3677,Z380,Z380⟩,⟨Z1241,Z4840,Z1241,Z1241⟩,⟨(R u103 Z2009 103),Z6034,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2819 103),Z7309,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z560 u79 79),Z3884,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1407,Z5046,Z1407,Z1407⟩,⟨(R u108 Z2175 108),Z6403,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7536,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3292 126),Z7844,(R u1 Z91 1)⟩,⟨(R Z984 u84 84),(R (R Z4250 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1626 16),(R (R Z5249 u15 15) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2411 109),Z6793,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z286,Z3508,Z286,Z286⟩,⟨Z1167,Z4707,Z1167,Z1167⟩,⟨(R u108 Z1853 108),Z5610,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2591 49),Z7083,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3735,Z406,Z406⟩,⟨(R u93 Z1293 93),Z4911,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z6098,Z2042,Z2042⟩,⟨Z2844,Z7356,Z2844,Z2844⟩⟩,⟨⟨Z593,Z4012,Z593,Z593⟩,⟨(R u20 Z1430 20),Z5092,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u108 Z2224 108),Z6474,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3023 u60 60),Z7563,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3087 124),Z7629,(R u1 Z9 1)⟩,⟨(R Z718 u80 80),(R (R Z4122 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5148,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6565,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨(R u20 Z151 20),Z3319,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u20 Z1006 20),Z4426,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5280 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2503 49),Z6836,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3589,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1199,Z4763,Z1199,Z1199⟩,⟨Z1931,Z5743,Z1931,Z1931⟩,⟨Z2681,Z7204,Z2681,Z2681⟩⟩,⟨⟨Z496,Z3817,Z496,Z496⟩,⟨Z1347,Z4961,Z1347,Z1347⟩,⟨(R u103 Z2063 103),Z6214,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2871,Z7502,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3199 126),Z7691,(R u65 Z30 65)⟩,⟨(R u16 (R Z799 u15 15) 16),Z4176,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5212 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6662,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3372,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,Z4539,Z1114,Z1114⟩,⟨(R Z1788 u39 39),Z5438,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z6903,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3639,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1216,Z4804,Z1216,Z1216⟩,⟨Z1963,Z5989,Z1963,Z1963⟩,⟨(R u126 Z2774 126),Z7245,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨Z1381,Z5003,Z1381,Z1381⟩,⟨Z2136,Z6355,Z2136,Z2136⟩,⟨Z2890,Z7521,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3259 u125 125),Z7770,(R u65 Z64 65)⟩,⟨(R Z931 u84 84),(R (R Z4219 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),Z6755,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3452,Z267,Z267⟩,⟨Z1140,Z4654,Z1140,Z1140⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6974,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3696,Z386,Z386⟩,⟨(R Z1248 u84 84),Z4855,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2016 103),Z6050,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),Z7314,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z564 u79 79),Z3889,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1411,(R (R Z5060 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2182,Z6418,Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z7541,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3296 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z990 20),Z4316,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1643,(R (R Z5257 u15 15) u79 79),Z1643,Z1643⟩,⟨Z2435,Z6800,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3530,Z290,Z290⟩,⟨Z1172,(R (R Z4734 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1857,Z5621,Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z7087,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,Z4917,Z1310,Z1310⟩,⟨Z2046,Z6122,Z2046,Z2046⟩,⟨Z2850,Z7376,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z600 108),Z4036,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1443 124),Z5108,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2269 108),Z6494,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3029 124),Z7574,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3091 124),Z7637,(R u1 Z18 1)⟩,⟨Z722,Z4132,Z722,Z722⟩,⟨(R u93 Z1489 93),Z5173,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6578,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3326,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1011 20),Z4466,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1735,(R (R Z5293 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6840,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3595,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1203,(R (R Z4770 u15 15) u79 79),Z1203,Z1203⟩,⟨Z1940,Z5802,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z7209,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,Z3825,Z501,Z501⟩,⟨Z1354,Z4978,Z1354,Z1354⟩,⟨Z2067,Z6242,Z2067,Z2067⟩,⟨Z2875,Z7507,Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3206 u125 125) 126),Z7706,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4199 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5217 u15 15) u79 79),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2326 109),Z6678,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,Z4553,Z1119,Z1119⟩,⟨(R u103 Z1797 103),Z5464,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),Z6948,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3645,Z366,Z366⟩,⟨(R u20 Z1220 20),Z4812,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1972,Z5998,Z1972,Z1972⟩,⟨(R u126 Z2780 126),Z7251,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z535 u15 15),Z3861,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1390,Z5008,Z1390,Z1390⟩,⟨(R Z2158 u44 44),Z6366,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),Z7526,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3264,Z7803,(R u65 Z68 65)⟩,⟨Z936,(R (R Z4231 u15 15) u79 79),Z936,Z936⟩,⟨(R u93 Z1583 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6762,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z273,Z3469,Z273,Z273⟩,⟨Z1144,Z4671,Z1144,Z1144⟩,⟨Z1837,Z5573,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7010,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,Z3712,Z395,Z395⟩,⟨(R Z1252 u84 84),Z4872,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2024 103),Z6062,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2830 103),Z7322,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z568,(R (R Z3983 u15 15) u79 79),Z568,Z568⟩,⟨(R u20 Z1415 20),(R (R Z5064 u15 15) u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2207,Z6438,Z2207,Z2207⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7545,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 (R u124 Z3301 124) 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z994 20),Z4333,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1654,(R (R Z5262 u15 15) u79 79),Z1654,Z1654⟩,⟨(R Z2456 u44 44),Z6810,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z294,Z3538,Z294,Z294⟩,⟨Z1179,Z4742,Z1179,Z1179⟩,⟨(R u108 Z1861 108),Z5658,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,⟨Z1322,(R (R Z4924 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2050,Z6146,Z2050,Z2050⟩,⟨Z2856,Z7390,Z2856,Z2856⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4054 u15 15) u79 79),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1451,Z5118,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6510,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3033 124),Z7580,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R u108 Z3095 108) 124),Z7661,(R u65 Z22 65)⟩,⟨(R u16 Z791 16),Z4146,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1494 93),Z5179,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),Z6606,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z176,Z3335,Z176,Z176⟩,⟨(R u93 Z1070 93),Z4516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,(R (R Z5299 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3615,Z354,Z354⟩,⟨(R u20 Z1207 20),(R (R Z4774 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1947,Z5954,Z1947,Z1947⟩,⟨Z2750,Z7227,Z2750,Z2750⟩⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,⟨Z1358,Z4985,Z1358,Z1358⟩,⟨Z2073,Z6258,Z2073,Z2073⟩,⟨Z2880,Z7511,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,Z7729,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4206 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6720,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3386,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,Z4587,Z1124,Z1124⟩,⟨(R u103 Z1810 103),Z5477,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2532 49),Z6953,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3671,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1231,Z4831,Z1231,Z1231⟩,⟨Z1976,Z6018,Z1976,Z1976⟩,⟨(R Z2810 u39 39),Z7285,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z541,Z3880,Z541,Z541⟩,⟨Z1395,Z5022,Z1395,Z1395⟩,⟨(R u108 Z2164 108),Z6386,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2934 113),Z7530,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z87,Z3284,Z7810,Z87⟩,⟨Z980,(R (R Z4236 u15 15) u79 79),Z980,Z980⟩,⟨Z1606,(R (R Z5243 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6769,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z281,Z3500,Z281,Z281⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨(R u108 Z1849 108),Z5603,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2586 49),Z7029,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z402,Z3718,Z402,Z402⟩,⟨(R u93 Z1281 93),(R (R Z4904 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2028 103),Z6078,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2835,Z7344,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z576 16),Z3998,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1421 20),(R (R Z5069 u15 15) u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u108 Z2217 108),Z6454,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z7555,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z3305 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z998 20),Z4350,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1658 u80 80),(R (R Z5268 u15 15) u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2478 108),Z6821,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z298,Z3566,Z298,Z298⟩,⟨Z1184,Z4750,Z1184,Z1184⟩,⟨Z1867,Z5692,Z1867,Z1867⟩,⟨Z2628,Z7174,Z2628,Z2628⟩⟩,⟨⟨Z472,Z3793,Z472,Z472⟩,⟨Z1329,(R (R Z4928 u15 15) u79 79),Z1329,Z1329⟩,⟨(R Z2054 u39 39),Z6178,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2860,Z7492,Z2860,Z2860⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4070,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1460 u84 84),Z5129,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6534,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3051,Z7589,Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u108 Z3084 108) 124),Z7622,(R u1 Z5 1)⟩,⟨Z696,Z4100,Z696,Z696⟩,⟨(R u29 Z1474 29),Z5141,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6550,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨(R u65 Z130 65),Z3310,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1003 20),Z4396,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5276 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6831,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3574,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1196,Z4757,Z1196,Z1196⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u124 Z2668 124),Z7182,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨Z1343,(R (R Z4936 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u103 Z2060 103),Z6198,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2868,Z7499,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3121 29) 45),Z7684,(R u65 Z27 65)⟩,⟨(R u16 Z796 16),Z4162,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1503 29),(R (R Z5209 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6626,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3353,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,Z4532,Z1107,Z1107⟩,⟨Z1763,Z5422,Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z6873,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z359,Z3632,Z359,Z359⟩,⟨(R u20 Z1213 20),(R (R Z4780 u15 15) u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u126 Z2768 126),Z7239,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z511,Z3850,Z511,Z511⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z6350,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2885,Z7517,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3237,Z7747,(R u1 Z45 1)⟩,⟨Z908,(R (R Z4214 u15 15) u79 79),Z908,Z908⟩,⟨(R u29 Z1555 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z6751,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z261,Z3427,Z261,Z261⟩,⟨Z1135,Z4608,Z1135,Z1135⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6963,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z382,Z3689,Z382,Z382⟩,⟨Z1242,Z4844,Z1242,Z1242⟩,⟨(R u103 Z2010 103),Z6038,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2820,Z7310,Z2820,Z2820⟩⟩,⟨⟨(R Z561 u79 79),Z3885,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1408,Z5053,Z1408,Z1408⟩,⟨(R u108 Z2176 108),Z6406,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7537,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 Z3293 126),Z7846,(R u1 Z92 1)⟩,⟨(R Z985 u84 84),(R (R Z4251 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1628,(R (R Z5252 u15 15) u79 79),Z1628,Z1628⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6794,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z287,Z3510,Z287,Z287⟩,⟨Z1169,Z4719,Z1169,Z1169⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z7084,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3737,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z4912,Z1304,Z1304⟩,⟨Z2043,Z6106,Z2043,Z2043⟩,⟨Z2845,Z7364,Z2845,Z2845⟩⟩,⟨⟨Z594,Z4016,Z594,Z594⟩,⟨(R Z1436 u60 60),Z5093,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2230,Z6478,Z2230,Z2230⟩,⟨(R Z3024 u60 60),Z7567,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 (R u108 Z3088 108) 124),Z7633,(R u1 Z12 1)⟩,⟨(R Z719 u80 80),(R (R Z4123 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6566,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨(R u20 Z153 20),Z3320,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1007 20),Z4428,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1712,(R (R Z5281 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6837,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z332,Z3591,Z332,Z332⟩,⟨Z1200,Z4764,Z1200,Z1200⟩,⟨Z1934,Z5746,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z7205,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,Z3818,Z497,Z497⟩,⟨Z1348,Z4962,Z1348,Z1348⟩,⟨(R u103 Z2064 103),Z6218,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2872,Z7503,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3201 126),Z7695,(R u65 Z31 65)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R Z4194 u15 15) u79 79),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1527 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6666,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3373,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1116,Z4540,Z1116,Z1116⟩,⟨Z1789,Z5445,Z1789,Z1789⟩,⟨Z2522,Z6918,Z2522,Z2522⟩⟩,⟨⟨Z363,Z3641,Z363,Z363⟩,⟨Z1217,Z4806,Z1217,Z1217⟩,⟨Z1966,Z5990,Z1966,Z1966⟩,⟨(R u126 Z2775 126),Z7246,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z528,Z3855,Z528,Z528⟩,⟨Z1382,Z5005,Z1382,Z1382⟩,⟨Z2153,Z6358,Z2153,Z2153⟩,⟨Z2891,Z7522,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3260 u125 125),Z7771,(R u65 Z65 65)⟩,⟨(R Z932 u84 84),(R (R Z4220 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6756,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z268,Z3454,Z268,Z268⟩,⟨Z1141,Z4655,Z1141,Z1141⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z6984,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z3707,Z389,Z389⟩,⟨(R Z1249 u84 84),Z4858,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2021 103),Z6054,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2827 103),Z7316,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,⟨Z1412,(R (R Z5061 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,⟨(R u126 Z2979 126),Z7542,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3297 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z991 20),Z4326,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1647,(R (R Z5258 u15 15) u79 79),Z1647,Z1647⟩,⟨(R u16 Z2450 16),Z6805,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z291,Z3531,Z291,Z291⟩,⟨Z1173,Z4738,Z1173,Z1173⟩,⟨(R u108 Z1858 108),Z5633,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2612 113),Z7089,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z4920,Z1315,Z1315⟩,⟨Z2047,Z6126,Z2047,Z2047⟩,⟨Z2851,Z7384,Z2851,Z2851⟩⟩,⟨⟨(R u108 Z601 108),Z4046,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1445,Z5114,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6497,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3030 124),Z7575,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u108 Z3092 108) 124),Z7640,(R u65 Z19 65)⟩,⟨(R u16 Z788 16),Z4134,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1490 93),Z5174,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z6581,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z163,Z3327,Z163,Z163⟩,⟨(R u20 Z1015 20),Z4470,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1736,(R (R Z5294 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3596,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1204,(R (R Z4771 u15 15) u79 79),Z1204,Z1204⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7215,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,Z3826,Z502,Z502⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨Z2069,Z6243,Z2069,Z2069⟩,⟨Z2877,Z7508,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3207 u125 125) 126),Z7722,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4200 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5218 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6682,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),Z3382,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1120,Z4554,Z1120,Z1120⟩,⟨(R u103 Z1798 103),Z5468,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),Z6949,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3647,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1221,Z4815,Z1221,Z1221⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨Z2783,Z7257,Z2783,Z2783⟩⟩,⟨⟨Z536,Z3866,Z536,Z536⟩,⟨Z1391,Z5011,Z1391,Z1391⟩,⟨(R Z2159 u44 44),Z6370,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),Z7527,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3272,Z7804,(R u65 Z69 65)⟩,⟨(R u20 Z941 20),(R (R Z4232 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1590 93),(R (R Z5240 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6763,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z275,Z3472,Z275,Z275⟩,⟨Z1145,Z4675,Z1145,Z1145⟩,⟨(R u108 Z1846 108),Z5580,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2577 49),Z7011,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z398,Z3713,Z398,Z398⟩,⟨(R Z1253 u84 84),Z4888,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2025 103),Z6065,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2831,Z7324,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z3984 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1416,(R (R Z5066 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2209,Z6442,Z2209,Z2209⟩,⟨(R u126 Z2990 126),Z7552,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u124 Z3302 124) 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z995 20),Z4334,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1655 u80 80),(R (R Z5263 u15 15) u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2466 108),Z6812,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z295,Z3540,Z295,Z295⟩,⟨Z1180,Z4744,Z1180,Z1180⟩,⟨(R u108 Z1862 108),Z5662,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2616 113),Z7094,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z462,Z3765,Z462,Z462⟩,⟨Z1323,(R (R Z4925 u15 15) u79 79),Z1323,Z1323⟩,⟨(R Z2051 u39 39),Z6150,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2857,Z7489,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4055 u15 15) u79 79),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u124 Z1452 124),Z5122,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2275 108),Z6514,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3034 124),Z7582,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3096 124),Z7662,(R u65 Z23 65)⟩,⟨(R u16 Z792 16),Z4148,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1496 93),Z5182,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),Z6610,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z178,Z3337,Z178,Z178⟩,⟨(R u93 Z1082 93),Z4520,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,(R (R Z5302 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3617,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u20 Z1208 20),(R (R Z4775 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R Z2755 u62 62),Z7232,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z507,Z3842,Z507,Z507⟩,⟨Z1359,Z4986,Z1359,Z1359⟩,⟨Z2075,Z6270,Z2075,Z2075⟩,⟨Z2881,Z7512,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3216,Z7733,(R u1 Z40 1)⟩,⟨Z883,(R (R Z4210 u15 15) u79 79),Z883,Z883⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5224 u15 15) u79 79),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2333 45),Z6723,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3390,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,Z4595,Z1125,Z1125⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6954,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3672,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1235,Z4833,Z1235,Z1235⟩,⟨(R u103 Z2004 103),Z6022,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2816 103),Z7292,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z546,Z3881,Z546,Z546⟩,⟨Z1400,Z5037,Z1400,Z1400⟩,⟨(R u108 Z2165 108),Z6394,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2939 113),Z7531,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3285 u60 60) u62 62),Z7811,Z88⟩,⟨Z981,(R (R Z4238 u15 15) u79 79),Z981,Z981⟩,⟨(R u16 Z1623 16),(R (R Z5246 u15 15) u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2385 45),Z6770,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z282,Z3501,Z282,Z282⟩,⟨Z1154,Z4694,Z1154,Z1154⟩,⟨Z1850,Z5604,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7039,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3719,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),Z4906,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z6082,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,Z7345,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z577 16),Z4002,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u20 Z1424 20),(R (R Z5072 u15 15) u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2219 108),Z6458,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3020 u60 60),Z7556,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z3306 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z999 20),Z4354,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5270 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2485 u80 80),Z6823,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z299,Z3568,Z299,Z299⟩,⟨Z1187,(R (R Z4751 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5701,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u20 Z2647 20),Z7177,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z475,Z3794,Z475,Z475⟩,⟨Z1330,(R (R Z4930 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2055 u39 39),Z6182,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2862,Z7493,Z2862,Z2862⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4078,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5133,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2279 108),Z6537,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3080 124),Z7597,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3085 124),Z7625,(R u1 Z7 1)⟩,⟨Z714,Z4102,Z714,Z714⟩,⟨(R u29 Z1477 29),Z5143,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6554,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z139,Z3317,Z139,Z139⟩,⟨(R u20 Z1004 20),Z4402,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5278 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),Z6833,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3575,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1197,Z4759,Z1197,Z1197⟩,⟨Z1925,Z5739,Z1925,Z1925⟩,⟨(R u124 Z2671 124),Z7202,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,⟨Z1344,Z4955,Z1344,Z1344⟩,⟨(R u103 Z2061 103),Z6202,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2869,Z7500,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3124 29) 45),Z7688,(R u65 Z28 65)⟩,⟨(R u16 Z797 16),Z4164,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1505 29),(R (R Z5210 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6654,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z189,Z3355,Z189,Z189⟩,⟨Z1108,Z4534,Z1108,Z1108⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6876,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z360,Z3633,Z360,Z360⟩,⟨(R u20 Z1214 20),(R (R Z4783 u15 15) u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1961,Z5982,Z1961,Z1961⟩,⟨(R u126 Z2769 126),Z7240,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z512,Z3852,Z512,Z512⟩,⟨Z1375,Z4998,Z1375,Z1375⟩,⟨(R u109 Z2122 109),Z6353,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2887,Z7518,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3242,Z7758,(R u65 Z62 65)⟩,⟨Z926,(R (R Z4215 u15 15) u79 79),Z926,Z926⟩,⟨(R u29 Z1557 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z6753,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z262,Z3430,Z262,Z262⟩,⟨Z1137,Z4619,Z1137,Z1137⟩,⟨Z1824,Z5521,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6970,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z383,Z3690,Z383,Z383⟩,⟨Z1243,Z4850,Z1243,Z1243⟩,⟨(R u103 Z2011 103),Z6046,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2821 103),Z7311,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,⟨Z1409,(R (R Z5058 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u108 Z2177 108),Z6410,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2970 u60 60),Z7538,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 Z3294 126),Z7848,(R u1 Z99 1)⟩,⟨(R Z986 u84 84),(R (R Z4252 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1637,(R (R Z5253 u15 15) u79 79),Z1637,Z1637⟩,⟨(R u109 Z2420 109),Z6795,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z288,Z3527,Z288,Z288⟩,⟨Z1170,Z4720,Z1170,Z1170⟩,⟨(R u108 Z1855 108),Z5618,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2603 113),Z7085,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z4914,Z1307,Z1307⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨Z2846,Z7371,Z2846,Z2846⟩⟩,⟨⟨(R u108 Z595 108),Z4030,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1440,Z5097,Z1440,Z1440⟩,⟨Z2235,Z6482,Z2235,Z2235⟩,⟨(R u124 Z3026 124),Z7570,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3089 124),Z7634,(R u1 Z14 1)⟩,⟨(R Z720 u80 80),(R (R Z4124 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5158,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2290 108),Z6569,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨(R u20 Z158 20),Z3321,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1008 20),Z4447,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1723,(R (R Z5284 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6838,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3593,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1201,Z4767,Z1201,Z1201⟩,⟨Z1936,Z5775,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z7206,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z498,Z3823,Z498,Z498⟩,⟨Z1349,Z4965,Z1349,Z1349⟩,⟨(R u103 Z2065 103),Z6226,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2873,Z7504,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3202 126),Z7696,(R u65 Z32 65)⟩,⟨(R u16 Z803 16),(R (R Z4196 u15 15) u79 79),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1528 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6670,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3375,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1117,Z4551,Z1117,Z1117⟩,⟨(R Z1791 u39 39),Z5449,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z6946,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3642,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u20 Z1218 20),Z4808,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1969,Z5993,Z1969,Z1969⟩,⟨(R u126 Z2777 126),Z7248,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z533 u15 15),Z3856,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1383,Z5006,Z1383,Z1383⟩,⟨Z2156,Z6359,Z2156,Z2156⟩,⟨Z2893,Z7523,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3261 u125 125),Z7775,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),(R (R Z4226 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6758,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z269,Z3455,Z269,Z269⟩,⟨Z1142,Z4658,Z1142,Z1142⟩,⟨Z1831,Z5533,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6988,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,⟨(R Z1250 u84 84),Z4869,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2022 103),Z6058,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2828,Z7317,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z566 16),Z3980,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1413,(R (R Z5062 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7543,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3299,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z992 20),Z4328,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1650,(R (R Z5259 u15 15) u79 79),Z1650,Z1650⟩,⟨(R u16 Z2451 16),Z6806,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z292,Z3533,Z292,Z292⟩,⟨Z1175,Z4739,Z1175,Z1175⟩,⟨(R u108 Z1859 108),Z5649,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2613 113),Z7090,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,(R (R Z4922 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2048,Z6130,Z2048,Z2048⟩,⟨Z2852,Z7386,Z2852,Z2852⟩⟩,⟨⟨Z605,Z4047,Z605,Z605⟩,⟨(R u124 Z1446 124),Z5116,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2272 108),Z6498,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3031 124),Z7577,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3093 124),Z7642,(R u65 Z20 65)⟩,⟨(R u16 Z789 16),Z4136,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1491 93),Z5177,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),Z6582,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z172,Z3328,Z172,Z172⟩,⟨Z1042,Z4491,Z1042,Z1042⟩,⟨Z1737,(R (R Z5297 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6847,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3613,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1205,(R (R Z4772 u15 15) u79 79),Z1205,Z1205⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨(R Z2731 u125 125),Z7216,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,⟨Z1356,Z4981,Z1356,Z1356⟩,⟨Z2071,Z6246,Z2071,Z2071⟩,⟨Z2878,Z7509,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3208 u125 125) 126),Z7723,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4202 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6714,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3384,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z4556,Z1121,Z1121⟩,⟨(R u103 Z1808 103),Z5475,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),Z6950,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3649,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1229,Z4821,Z1229,Z1229⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨Z2787,Z7259,Z2787,Z2787⟩⟩,⟨⟨(R Z537 u15 15),Z3868,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1393,Z5012,Z1393,Z1393⟩,⟨Z2161,Z6378,Z2161,Z2161⟩,⟨(R u113 Z2928 113),Z7528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3273,Z7807,(R u65 Z70 65)⟩,⟨Z962,(R (R Z4234 u15 15) u79 79),Z962,Z962⟩,⟨(R u93 Z1592 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6765,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z276,Z3495,Z276,Z276⟩,⟨Z1146,Z4679,Z1146,Z1146⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z7015,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3715,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z4890,Z1254,Z1254⟩,⟨(R u103 Z2026 103),Z6066,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2832 103),Z7326,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z571 16),Z3991,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u20 Z1418 20),(R (R Z5067 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2211 u44 44),Z6446,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 Z2991 126),Z7553,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 (R u124 Z3303 124) 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z996 20),Z4336,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1656 u80 80),(R (R Z5264 u15 15) u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2467 108),Z6817,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z296,Z3563,Z296,Z296⟩,⟨Z1181,Z4746,Z1181,Z1181⟩,⟨Z1863,Z5675,Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z7117,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z3767,Z466,Z466⟩,⟨Z1327,(R (R Z4926 u15 15) u79 79),Z1327,Z1327⟩,⟨(R Z2052 u39 39),Z6154,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2858,Z7490,Z2858,Z2858⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4056 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1455 124),Z5123,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6518,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3035 124),Z7583,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u108 Z3097 108) 124),Z7675,(R u65 Z24 65)⟩,⟨(R u16 Z793 16),Z4150,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5186,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2312 45),Z6614,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z180,Z3339,Z180,Z180⟩,⟨(R u93 Z1083 93),Z4526,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,(R (R Z5303 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z356,Z3618,Z356,Z356⟩,⟨Z1210,(R (R Z4777 u15 15) u79 79),Z1210,Z1210⟩,⟨Z1949,Z5962,Z1949,Z1949⟩,⟨Z2757,Z7234,Z2757,Z2757⟩⟩,⟨⟨Z508,Z3843,Z508,Z508⟩,⟨Z1360,Z4987,Z1360,Z1360⟩,⟨Z2082,Z6274,Z2082,Z2082⟩,⟨Z2882,Z7513,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3233,Z7735,(R u1 Z41 1)⟩,⟨(R u20 Z894 20),(R (R Z4211 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5225 u15 15) u79 79),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2334 45),Z6725,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z244,Z3417,Z244,Z244⟩,⟨Z1132,Z4596,Z1132,Z1132⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6957,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z372,Z3674,Z372,Z372⟩,⟨Z1236,Z4837,Z1236,Z1236⟩,⟨(R u103 Z2006 103),Z6026,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2817,Z7307,Z2817,Z2817⟩⟩,⟨⟨Z548,Z3882,Z548,Z548⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨(R u108 Z2166 108),Z6398,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2942 u125 125),Z7533,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3289 u60 60),Z7835,(R u1 Z89 1)⟩,⟨Z982,(R (R Z4239 u15 15) u79 79),Z982,Z982⟩,⟨Z1624,(R (R Z5247 u15 15) u79 79),Z1624,Z1624⟩,⟨(R u45 Z2394 45),Z6771,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z284,Z3503,Z284,Z284⟩,⟨Z1155,Z4696,Z1155,Z1155⟩,⟨Z1851,Z5607,Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z7054,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3722,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),Z4908,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z6086,Z2030,Z2030⟩,⟨Z2841,Z7347,Z2841,Z2841⟩⟩,⟨⟨Z579,Z4006,Z579,Z579⟩,⟨Z1425,Z5090,Z1425,Z1425⟩,⟨(R u108 Z2220 108),Z6462,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3021 u60 60),Z7559,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3307 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1000 20),Z4356,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5271 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6828,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3569,Z300,Z300⟩,⟨Z1192,Z4753,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5720,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u60 60),Z7178,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z478,Z3795,Z478,Z478⟩,⟨Z1333,(R (R Z4931 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u103 Z2057 103),Z6186,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2864,Z7495,Z2864,Z2864⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4080,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z5137,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6538,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7606,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33427 ok33427)
