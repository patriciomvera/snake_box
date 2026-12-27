import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s34821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495001272336) (lf 936857579513495560) (lf 57349)) (node (lf 11342758052) (lf 138549404860500) (lf 11342758052) (lf 11342758052)) (node (lf 130306155323533) (lf 864777995645616158) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549813) (lf 1144026463994642508) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885804043) (lf 1134996726765027356) (lf 1153030369411907652) (lf 2885804043)) (node (lf 4362412049) (lf 774698306382430224) (lf 4362412049) (lf 4362412049)) (node (lf 1663131) (lf 1134999473396187176) (lf 1663131) (lf 1663131)) (node (lf 17249067201) (lf 1098963530625744908) (lf 17249067201) (lf 17249067201))) (node (node (lf 5435957257) (lf 878297596391964716) (lf 5435957257) (lf 5435957257)) (node (lf 1564861) (lf 7526983236581629083676) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1144008871808598060) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 1130531060825522212) (lf 3244331) (lf 3244331))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 918820091528314908) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 1144013269855109172) (lf 15906726061) (lf 15906726061)) (node (lf 3539291) (lf 1071965573368102982) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 918841536031588368) (lf 1153012773601722382) (lf 1597575)) (node (lf 3020251149) (lf 139646433230915) (lf 3020251149) (lf 3020251149)) (node (lf 16040845455) (lf 1134993975838146590) (lf 16040845455) (lf 16040845455)) (node (lf 140204310421687) (lf 137998238859272) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95118293049483) (lf 819744752982736926) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 7084360451406527102992) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553297830044) (lf 6641611587432091074604) (lf 138553297830044) (lf 138553297830044)) (node (lf 3449251) (lf 1130531059349127182) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465157) (lf 107213927137324) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548349) (lf 6420241642551826022428) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 9297978763947629002798) (lf 7449927719) (lf 7449927719)) (node (lf 3326265) (lf 1130517866820010022) (lf 3326265) (lf 3326265))) (node (node (lf 125906229502117) (lf 1135007169977434147) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 6641584558137745408030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1648378493627318318) (lf 9298077847537477845046) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3228009) (lf 140754334384208) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 756694358065217564) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 702640713149677584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 9297933724652820332584) (lf 14027432081) (lf 14027432081)) (node (lf 2089211) (lf 127553751547912) (lf 2089211) (lf 2089211))) (node (node (lf 7527046286980976582788) (lf 1134996726899245086) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 7527136352371890192400) (lf 1499191) (lf 1499191)) (node (lf 193520556802128) (lf 9371756731943835041836) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457297) (lf 138002668584980) (lf 3457297) (lf 3457297))) (node (node (lf 1269907) (lf 918829992434565166) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 783712102706954268) (lf 12685058205) (lf 12685058205)) (node (lf 1621353597059760200) (lf 9371864819434403758126) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293509) (lf 138002668585016) (lf 3293509) (lf 3293509))) (node (node (lf 127005875314855) (lf 105559559266368) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 774706003098042398) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248936173) (lf 918839882871832640) (lf 17248936173) (lf 17248936173)) (node (lf 3211639) (lf 1130538762373087342) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4765048839) (lf 864780749122306076) (lf 1098969576328593446) (lf 4765048839)) (node (lf 131403384938639) (lf 6420223621556246741008) (lf 131403384938639) (lf 131403384938639)) (node (lf 761931) (lf 9297969753449839362088) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 738675560435449868) (lf 2089087) (lf 2089087))) (node (node (lf 11745222795) (lf 107213658587176) (lf 11745222795) (lf 11745222795)) (node (lf 135252682399922) (lf 79171280338960) (lf 135252682399922) (lf 135252682399922)) (node (lf 1925315) (lf 94563771940908) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 114359611818006) (lf 3408159) (lf 3408159))) (node (node (lf 1302685) (lf 1144009971319988270) (lf 1302685) (lf 1302685)) (node (lf 12953575607) (lf 819740900531290140) (lf 12953575607) (lf 12953575607)) (node (lf 7449960523) (lf 9371765743541136310324) (lf 7449960523) (lf 7449960523)) (node (lf 3211601) (lf 1062957274601717828) (lf 3211601) (lf 3211601))) (node (node (lf 2751782921) (lf 112163272949836) (lf 2751782921) (lf 2751782921)) (node (lf 1663115) (lf 810734799177547806) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 1135019264605519944) (lf 7986913395) (lf 7986913395)) (node (lf 3441023) (lf 140748494503944) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548871) (lf 810737552788455440) (lf 140750776483848) (lf 548871)) (node (lf 15570641062) (lf 139651063988308) (lf 15570641062) (lf 15570641062)) (node (lf 8117504253868195217548) (lf 918821190503039006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 138546787385428) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1144000075715338268) (lf 1153055658179723332) (lf 11476787339)) (node (lf 1466419) (lf 9371720687753653223440) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 918826689403387944) (lf 6510321741) (lf 6510321741)) (node (lf 17249050817) (lf 140746884603916) (lf 17249050817) (lf 17249050817))) (node (node (lf 14026940559) (lf 819749701120606252) (lf 14026940559) (lf 14026940559)) (node (lf 2056381) (lf 9297870667660967264284) (lf 2056381) (lf 2056381)) (node (lf 15906676933) (lf 7527082325669036064814) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 1130537657895387172) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 864791188308672547) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9371864809538799108124) (lf 680003) (lf 680003)) (node (lf 15906676941) (lf 864791189650931766) (lf 15906676941) (lf 15906676941)) (node (lf 3473761) (lf 140750777180230) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335443) (lf 107212048089104) (lf 91263223513108) (lf 1335443)) (node (lf 7315234853) (lf 1144052852273938499) (lf 7315234853) (lf 7315234853)) (node (lf 1071978771065159822) (lf 1144001175227121694) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023669) (lf 90170355646472) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 878307491057238046) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 810727104206766096) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338079) (lf 783720898799976492) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 1130534357884059662) (lf 3178761) (lf 3178761))) (node (node (lf 10182981059645083369476) (lf 1135001672419401772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 774704902646890524) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 864786792409727022) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 1130533259983028262) (lf 3506491) (lf 3506491))) (node (node (lf 8412526037914533249156) (lf 105564055601216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125357547602052) (lf 756691604454309918) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114718439) (lf 1135007169977679926) (lf 17114718439) (lf 17114718439)) (node (lf 3195245) (lf 1130534363923857512) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 1044925280483213348) (lf 13221601413)) (node (lf 3154468879) (lf 6346391609265000529936) (lf 3154468879) (lf 3154468879)) (node (lf 64327135158293) (lf 7084333443002902364200) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 130852286480392) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 25840603766799) (lf 1144001175226966046) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 9298023783451228373008) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 819749695953223724) (lf 876647) (lf 876647)) (node (lf 3211543) (lf 138004547862548) (lf 3211543) (lf 3211543))) (node (node (lf 51129237020685) (lf 107214061338670) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 9371729701549977747484) (lf 16980091037) (lf 16980091037)) (node (lf 1621353597059530792) (lf 1144009971320127534) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3227975) (lf 138004547862584) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298439) (lf 1135012667535679552) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 6641611579735509680158) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936145) (lf 105558888316992) (lf 17248936145) (lf 17248936145)) (node (lf 3449251) (lf 140754334695542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 108862792384647) (lf 85767544397852) (lf 936856480001851448) (lf 108862792384647)) (node (lf 1071961176664260750) (lf 756683907067609104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810643) (lf 819747496795750440) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 76974068793356) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745353871) (lf 92365419511843) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 1134986279256768528) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 918828887621337132) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 138004682096662) (lf 3178789) (lf 3178789))) (node (node (lf 1581215) (lf 864790088797028387) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 7527136358968959959068) (lf 12819292335) (lf 12819292335)) (node (lf 16040943787) (lf 864790090944610356) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 1130537660042870852) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241161) (lf 112156629106755) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 810734800788160542) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 139646433132616) (lf 16577880275) (lf 16577880275)) (node (lf 10939433027) (lf 1044926379994693640) (lf 10939433027) (lf 10939433027))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819734301515366416) (lf 738667307118788620) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 138546787303491) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1134993975838048286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975031351) (lf 139646433230934) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143932939) (lf 774708756708950046) (lf 1153049061915164752) (lf 42333143932939)) (node (lf 12148170899) (lf 783705504831881232) (lf 12148170899) (lf 12148170899)) (node (lf 8389369941) (lf 1134999473396285480) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 747682759824424974) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 94562832375852) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 6641584557038233780252) (lf 2056383) (lf 2056383)) (node (lf 15369543845) (lf 9297969756748374245422) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 140754334023716) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414891845003001860) (lf 918841538581725238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 85768350122012) (lf 1728707) (lf 1728707)) (node (lf 15906480301) (lf 9371810780636921724982) (lf 15906480301) (lf 15906480301)) (node (lf 3162467) (lf 1130531063778312272) (lf 3162467) (lf 3162467)))) (node (node (node (lf 872488965) (lf 1134986279256612880) (lf 140750642249748) (lf 872488965)) (node (lf 95119232770189) (lf 6420169578360718196752) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 6420241649148895789096) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 10402332680) (lf 2105589) (lf 2105589))) (node (node (lf 112710479093893) (lf 918841536971112478) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025196665124454420) (lf 819734301850910736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2089183) (lf 9371729710346070769708) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 16844505108) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 810743593928343587) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 774704904257503260) (lf 4094009373) (lf 4094009373)) (node (lf 16577847527) (lf 95663149350958) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 1130537658029604902) (lf 3408193) (lf 3408193))) (node (node (lf 88858040197222780681601030) (lf 918841539252813888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 9371702681051725103134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718383) (lf 1135007169977778230) (lf 17114718383) (lf 17114718383)) (node (lf 3162479) (lf 1071986464089030764) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1543577607) (lf 878297595318222876) (lf 7674737337554715590692) (lf 1543577607)) (node (lf 7449468943) (lf 7084261372214724771856) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879316) (lf 783718699910938664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675216444) (lf 135250333057032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9961448974183116652550) (lf 783718705078321192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 1134986279256653840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942147) (lf 7527136367765052981292) (lf 942147) (lf 942147)) (node (lf 3326231) (lf 17181925396) (lf 3326231) (lf 3326231))) (node (node (lf 14832345229) (lf 95668451147822) (lf 14832345229) (lf 14832345229)) (node (lf 4362592287) (lf 7527082315773431414812) (lf 4362592287) (lf 4362592287)) (node (lf 15638257833) (lf 1135002771931267118) (lf 15638257833) (lf 15638257833)) (node (lf 3162443) (lf 138005219033144) (lf 3162443) (lf 3162443))) (node (node (lf 8486322021408760414342) (lf 1144021520621748288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532530700077006856) (lf 7527055295275178770462) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17248886993) (lf 105559559422016) (lf 17248886993) (lf 17248886993)) (node (lf 3391869) (lf 108856348934152) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205138888510980100) (lf 85767678615580) (lf 1044943972181000248) (lf 9740205138888510980100)) (node (lf 4362461229) (lf 9297915697060171284496) (lf 4362461229) (lf 4362461229)) (node (lf 1827027) (lf 9371765736944066543656) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 1130512367516958732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1140973581) (lf 1134999473395925027) (lf 1140973581) (lf 1140973581)) (node (lf 11511056563710617616424) (lf 9372080975723843518480) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7047258149) (lf 9371864818334892130348) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 1130494776941264932) (lf 3326245) (lf 3326245))) (node (node (lf 1581201) (lf 918841538447507508) (lf 1581201) (lf 1581201)) (node (lf 17114325167) (lf 9298023790048298139676) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478765) (lf 98962489540660) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408215) (lf 140750642700356) (lf 3408215) (lf 3408215))) (node (node (lf 31338833158153) (lf 1144026463994478659) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 7527091324072197799966) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329415221) (lf 1144052852273938504) (lf 68727329415221) (lf 68727329415221)) (node (lf 878287698908119056) (lf 108856349229064) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1597573) (lf 79169669324816) (lf 7305793435686459179020) (lf 1597573)) (node (lf 15772016811) (lf 138549404860512) (lf 15772016811) (lf 15772016811)) (node (lf 14966988943) (lf 918821191845249054) (lf 14966988943) (lf 14966988943)) (node (lf 16577880247) (lf 10402881544) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217707533) (lf 783715955963707422) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 783705506442493968) (lf 1482805) (lf 1482805)) (node (lf 8389369885) (lf 1144006672785260584) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1130511268139532302) (lf 3293443) (lf 3293443))) (node (node (lf 115460667555987) (lf 918841537910636588) (lf 115460667555987) (lf 115460667555987)) (node (lf 1400987) (lf 756690505076899868) (lf 1400987) (lf 1400987)) (node (lf 7047274567) (lf 7527091332868290822190) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1130511269750145062) (lf 3424567) (lf 3424567))) (node (node (lf 99517145063557) (lf 107214598225974) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128261) (lf 1144000075715575836) (lf 46734412128261) (lf 46734412128261)) (node (lf 9298226494919463764140) (lf 100062001168438) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309923) (lf 1098992668690514000) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409392645) (lf 1144021517400522768) (lf 108856349229078) (lf 1409392645)) (node (lf 846771849111306380) (lf 702640711539064848) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791060496) (lf 7527046293573482151976) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2056315) (lf 108862053597192) (lf 2056315) (lf 2056315))) (node (node (lf 7526974222789667537028) (lf 107212987613214) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134153036538034) (lf 819734303461523472) (lf 134153036538034) (lf 134153036538034)) (node (lf 1585320401457348688) (lf 7527082324569524437036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 16844783636) (lf 3162383) (lf 3162383))) (node (node (lf 237595) (lf 864786790262095907) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 6715398554930970476572) (lf 12953559213) (lf 12953559213)) (node (lf 16577781927) (lf 918829987132964910) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 107762541953080) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 105558888153123) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 7084324430306089467934) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 105558754000960) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309935) (lf 1108015261108060268) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2617368583) (lf 878300893853155356) (lf 1153035864822644772) (lf 2617368583)) (node (lf 96218744414351) (lf 711647912404434960) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 6715425583125804515368) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513900345131196) (lf 698136016963354636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671497359) (lf 864783498371137576) (lf 10671497359) (lf 10671497359)) (node (lf 135801968418983) (lf 918813495263854608) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 9298023798844391161900) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 107762541953046) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399830) (lf 1135002774548742190) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 9371756723147742019612) (lf 8523341879) (lf 8523341879)) (node (lf 1908905) (lf 819754093060210740) (lf 1908905) (lf 1908905)) (node (lf 3375437) (lf 936856485035114564) (lf 3375437) (lf 3375437))) (node (node (lf 31338833174565) (lf 13086933064) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328511995280900106) (lf 9297942726354516951070) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140753462198480) (lf 1144019866924875840) (lf 140753462198480) (lf 140753462198480)) (node (lf 3539325) (lf 90163711868936) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205152083120300036) (lf 85768349704220) (lf 7674737355146901635140) (lf 9740205152083120300036)) (node (lf 4362461201) (lf 6715389541134645952528) (lf 4362461201) (lf 4362461201)) (node (lf 1728715) (lf 9298023796645367906344) (lf 1728715) (lf 1728715)) (node (lf 17249067261) (lf 1062934733606715404) (lf 17249067261) (lf 17249067261))) (node (node (lf 5435957263) (lf 1144006672784883747) (lf 5435957263) (lf 5435957263)) (node (lf 1007677) (lf 6641539521041959993372) (lf 1007677) (lf 1007677)) (node (lf 7852564549) (lf 94564443144236) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 1130511269615927332) (lf 3260711) (lf 3260711))) (node (node (lf 319523) (lf 107214464008244) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 85767678918684) (lf 4362592313) (lf 4362592313)) (node (lf 13429720636300764741676) (lf 98962489655348) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359067) (lf 1044943975603830854) (lf 3359067) (lf 3359067))) (node (node (lf 7046897705) (lf 13086933076) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114897932) (lf 9371765731446508404766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549875) (lf 112156629188684) (lf 16980549875) (lf 16980549875)) (node (lf 878288798419763216) (lf 891820483057057800) (lf 878288798419763216) (lf 878288798419763216)))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 1044943972181000200) (lf 90117)) (node (lf 127554691580068) (lf 138546787287107) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960629957) (lf 864777996316704798) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547829) (lf 9372081008709192351820) (lf 16443547829) (lf 16443547829))) (node (node (lf 5033287691) (lf 1134992876326379548) (lf 8560226106682844512324) (lf 5033287691)) (node (lf 1369129474180087848) (lf 774698306516647952) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9224371956932425629850) (lf 1144006672785145896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 1130537656284774412) (lf 17249067201) (lf 17249067201))) (node (node (lf 10035389073414974177288) (lf 810742501865848876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1548467) (lf 711654508668895260) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 9372080991117006307372) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 1062939682415673380) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 918820091662532636) (lf 565315) (lf 565315)) (node (lf 139104127639757) (lf 9372080995515052818484) (lf 139104127639757) (lf 139104127639757)) (node (lf 3318163) (lf 1130534361642156102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 89619862028304) (lf 1153030365788028942) (lf 1204363)) (node (lf 7315234859) (lf 139651063988320) (lf 7315234859) (lf 7315234859)) (node (lf 1071978771065159878) (lf 1144001175227105310) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140204310323383) (lf 10402037768) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 112710479093899) (lf 878301993499017246) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 7527082309176361648144) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 6715398563727063498796) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1062934733740933134) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509573) (lf 94568939520044) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362575925) (lf 6641602571436743295004) (lf 4362575925) (lf 4362575925)) (node (lf 7986798663) (lf 7527136368864564609070) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 1044926383417786406) (lf 3359035) (lf 3359035))) (node (node (lf 6641602578041397330052) (lf 1135007169977540662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 6715371534432717832222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114718443) (lf 9371864823832450269238) (lf 17114718443) (lf 17114718443)) (node (lf 3309929) (lf 1062977065811017832) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 756690503801831452) (lf 8781397866791225835556) (lf 4630814725)) (node (lf 1062952877763625100) (lf 9297861653864642740240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 9371720700947792756776) (lf 5839167571) (lf 5839167571)) (node (lf 2056435) (lf 138004279394312) (lf 2056435) (lf 2056435))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 864770298930003984) (lf 31339772796951) (lf 31339772796951)) (node (lf 843877) (lf 7084369473998944649260) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 127553751547924) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 918841538044854318) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 783712102841171996) (lf 16980091061) (lf 16980091061)) (node (lf 1621353597059760168) (lf 95663283666990) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3342661) (lf 127553751547960) (lf 3342661) (lf 3342661))) (node (node (lf 127004935774343) (lf 107215269396544) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 774706003769131038) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960209) (lf 918839883542921280) (lf 16040960209) (lf 16040960209)) (node (lf 3252619) (lf 140754334629998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 864776894858919964) (lf 140748628885542) (lf 11208351879)) (node (lf 855780147877691534) (lf 6641584550441164013584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 680011) (lf 9371756729744811786280) (lf 680011) (lf 680011)) (node (lf 69826975227999) (lf 747682759690207244) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 96217938911367) (lf 918841537642201128) (lf 96217938911367) (lf 96217938911367)) (node (lf 135252212596902) (lf 1134986279256752144) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990851) (lf 94564443029548) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 138004279394326) (lf 3440927) (lf 3440927))) (node (node (lf 10671595665) (lf 1144021519413788718) (lf 10671595665) (lf 10671595665)) (node (lf 12953575599) (lf 9297978754052024352796) (lf 12953575599) (lf 12953575599)) (node (lf 7181262891) (lf 7527136372163099492404) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 1130533261996294212) (lf 3244369) (lf 3244369))) (node (node (lf 7046766631) (lf 112155958018115) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 7527082316872943042590) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 1144026463994478664) (lf 7852679219) (lf 7852679219)) (node (lf 3506559) (lf 91263223513096) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155659) (lf 878300893047848976) (lf 1044949469739221000) (lf 155659)) (node (lf 15570641060) (lf 6443155523) (lf 15570641060) (lf 15570641060)) (node (lf 8707800064226900869260) (lf 86867056328734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975260759) (lf 139646433230932) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7453250302387237781643) (lf 1144021518205829148) (lf 8560226107782356140102) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 6641611572038928285712) (lf 3691421747) (lf 3691421747)) (node (lf 8389402717) (lf 9298077839840896450600) (lf 8389402717) (lf 8389402717)) (node (lf 2105537) (lf 140754333827084) (lf 2105537) (lf 2105537))) (node (node (lf 14026940557) (lf 864785697394393132) (lf 14026940557) (lf 14026940557)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 810743596075876398) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 1130538757407031332) (lf 3211569) (lf 3211569))) (node (node (lf 55528894275589) (lf 864791194952532022) (lf 55528894275589) (lf 55528894275589)) (node (lf 1614019) (lf 85768350105628) (lf 1614019) (lf 1614019)) (node (lf 15906676909) (lf 864791189785149494) (lf 15906676909) (lf 15906676909)) (node (lf 3490145) (lf 140750776918086) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 79171280199696) (lf 891820483057057812) (lf 1597587)) (node (lf 7315234829) (lf 1144052856904466556) (lf 7315234829) (lf 7315234829)) (node (lf 1071978771065127054) (lf 1134993975838244894) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2105591) (lf 137999715434504) (lf 2105591) (lf 2105591))) (node (node (lf 112710479126669) (lf 107212987498526) (lf 112710479126669) (lf 112710479126669)) (node (lf 93089501971846011145191444) (lf 9297969740255699828752) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523604055) (lf 783720898934194220) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 1130537656418992142) (lf 3211529) (lf 3211529))) (node (node (lf 30238650327059) (lf 1135014320024813612) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 7527046286976412385308) (lf 4094074925) (lf 4094074925)) (node (lf 16577798375) (lf 9298023799943902789678) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 1071947981182058534) (lf 3522875) (lf 3522875))) (node (node (lf 8412526040113556504708) (lf 107215269199936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 756691604588527646) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 1144014369366638646) (lf 1958119) (lf 1958119)) (node (lf 3244397) (lf 1130537662458789992) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221798021) (lf 783712100156727324) (lf 1062939679261130788) (lf 13221798021)) (node (lf 7449468971) (lf 6420178585559972954128) (lf 7449468971) (lf 7449468971)) (node (lf 64327135043605) (lf 783718698971414568) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 138004682096648) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 25840603750411) (lf 1144021518340046878) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 9371810759746200797200) (lf 65424767508503) (lf 65424767508503)) (node (lf 843843) (lf 819749696624312364) (lf 843843) (lf 843843)) (node (lf 3227927) (lf 130852286480404) (lf 3227927) (lf 3227927))) (node (node (lf 10478164998020038606868) (lf 95663283527726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 6715425576528734748700) (lf 1564735) (lf 1564735)) (node (lf 1621353596925313064) (lf 95663954772014) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3293511) (lf 130852286480440) (lf 3293511) (lf 3293511))) (node (node (lf 6715398561535624495238) (lf 1135014321366990912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 6715398556030482104350) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248919785) (lf 105559559405632) (lf 17248919785) (lf 17248919785)) (node (lf 3187075) (lf 891789696731021320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541129293831) (lf 89620667334684) (lf 1044942872669356088) (lf 22541129293831)) (node (lf 1071961176664227982) (lf 756683907872915472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810635) (lf 819747496929968168) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 137998104985612) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6420178585566483398790) (lf 92369916264488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772813353) (lf 1143993478645727248) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 918828887755554860) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 138005219033110) (lf 3195173) (lf 3195173))) (node (node (lf 12953313425) (lf 864790095440904244) (lf 12953313425) (lf 12953313425)) (node (lf 12819292319) (lf 864776895999770652) (lf 12819292319) (lf 12819292319)) (node (lf 9224444023324234301610) (lf 9298023803242437673012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 1130538759554515012) (lf 3424597) (lf 3424597))) (node (node (lf 3825541157) (lf 112163273048140) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 9297969747952281223198) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 6443155528) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13086933027) (lf 1062940778772611080) (lf 13086933027) (lf 13086933027))))) (node (node (node (node (lf 1106053) (lf 878301992559493136) (lf 6125057699778824273932) (lf 1106053)) (node (lf 11745468587) (lf 138551552344150) (lf 11745468587) (lf 11745468587)) (node (lf 14027415695) (lf 1144001175227007006) (lf 14027415695) (lf 14027415695)) (node (lf 13798732086116386390070) (lf 1144052852273938518) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 42332338626565) (lf 774706001822973982) (lf 42332338626565) (lf 42332338626565)) (node (lf 16308936883) (lf 7527055287578597376016) (lf 16308936883) (lf 16308936883)) (node (lf 6241820701) (lf 1144006672785244200) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 1130494775464869902) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 107213927022636) (lf 3422724115) (lf 3422724115)) (node (lf 1466539) (lf 6715371533333206204444) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 9371756733043346669614) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 91269867438118) (lf 3277107) (lf 3277107))) (node (node (lf 99517413531813) (lf 100066497560630) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1134992876326535196) (lf 1613893) (lf 1613893)) (node (lf 139104127590605) (lf 918834384642572342) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195235) (lf 1062963871671484496) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1409359877) (lf 1135014318145765392) (lf 936857579513495572) (lf 1409359877)) (node (lf 130303739125925) (lf 6641530507245635469328) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 6641602578033813061672) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007273) (lf 16844783624) (lf 2007273) (lf 2007273))) (node (node (lf 112711552835717) (lf 89620801552414) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 7527091316375616405520) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826975) (lf 6715425585324827770924) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 90170355646484) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 810743601377476654) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107757) (lf 9297933718055750565916) (lf 8389107757) (lf 8389107757)) (node (lf 16040911047) (lf 95663283568686) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 1130538757541249062) (lf 3440961) (lf 3440961))) (node (node (lf 88859811084653856798556166) (lf 105558753935395) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 6420241643651337650206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958063) (lf 1144014369366736950) (lf 1958063) (lf 1958063)) (node (lf 3211631) (lf 1130534364192292972) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2617319431) (lf 810733698323603484) (lf 8560226089090658467876) (lf 2617319431)) (node (lf 25841409253391) (lf 711647910793822224) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726246480931749908) (lf 783718700582027304) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050138345532) (lf 138005219033096) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9731956875) (lf 878297596123529256) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 1143993478645612560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 864785692092792876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 90170355646486) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873420) (lf 95663954616366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 810733700471226396) (lf 8523358271) (lf 8523358271)) (node (lf 1908965) (lf 1144009971320225838) (lf 1908965) (lf 1908965)) (node (lf 3195211) (lf 17181925432) (lf 3195211) (lf 3195211))) (node (node (lf 8486322024707295297670) (lf 112155286896675) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 783713202218582046) (lf 1663051) (lf 1663051)) (node (lf 1153052362330144976) (lf 1135012667535835200) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 3416479) (lf 114354578161672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 89620667351068) (lf 140750776483896) (lf 79791760605864921497911300)) (node (lf 3154485265) (lf 9371702673355143708688) (lf 3154485265) (lf 3154485265)) (node (lf 1827019) (lf 864783492264230952) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 936833944040112140) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 44531361898509) (lf 1134999476013858856) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405154423445291048) (lf 6198817663272125448220) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 7852630117) (lf 94564443127852) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 90170355810340) (lf 3162407) (lf 3162407))) (node (node (lf 105563720745104) (lf 107214463991860) (lf 105563720745104) (lf 105563720745104)) (node (lf 17114325151) (lf 9371810766343270563868) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429645) (lf 1144013269854912564) (lf 68726792429645) (lf 68726792429645)) (node (lf 3424599) (lf 140754334285892) (lf 3424599) (lf 3424599))) (node (node (lf 57728185999397) (lf 1144026468625399884) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 819741999237611550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329300533) (lf 112156629172300) (lf 68727329300533) (lf 68727329300533)) (node (lf 711647908310794256) (lf 127550328602632) (lf 711647908310794256) (lf 711647908310794256))))) (node (node (node (node (lf 1138823) (lf 107212047974416) (lf 1153029266142167052) (lf 1138823)) (node (lf 8633859947400709554314) (lf 138546787385411) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730767) (lf 9298077834343338311710) (lf 16040730767) (lf 16040730767)) (node (lf 17114783975) (lf 85221546491912) (lf 17114783975) (lf 17114783975))) (node (node (lf 24740957888517) (lf 878297595452440606) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339638579221) (lf 9297942718657935556624) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353229) (lf 1134999473396383784) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 891797947900542990) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465171) (lf 94568939421740) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056363) (lf 756690505747988508) (lf 2056363) (lf 2056363)) (node (lf 7047274535) (lf 819750795330633774) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 891803996086911014) (lf 3178809) (lf 3178809))) (node (node (lf 125906229469349) (lf 100062001020963) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505150469) (lf 9372080982320913285148) (lf 55530505150469) (lf 55530505150469)) (node (lf 1957999) (lf 918834385179476022) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 1130537660848177232) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 734173611149213724) (lf 747687701855387684) (lf 2483134469)) (node (lf 1062952877763674276) (lf 7526974222785304559632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712333) (lf 774711500521963560) (lf 1712333) (lf 1712333)) (node (lf 1024123) (lf 138001997414408) (lf 1024123) (lf 1024123))) (node (node (lf 7527046280383705464964) (lf 89620801650718) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134152566751396) (lf 9297978747454954586128) (lf 134152566751396) (lf 134152566751396)) (node (lf 193520556818524) (lf 810742496564248620) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211535) (lf 107762541953044) (lf 3211535) (lf 3211535))) (node (node (lf 253979) (lf 864786796906020910) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 7084333436405832597532) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 918829987267182638) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 138001863180344) (lf 3178821) (lf 3178821))) (node (node (lf 96218610196615) (lf 105558888177728) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 774706002158518302) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 105558888218688) (lf 16040911023) (lf 16040911023)) (node (lf 3342703) (lf 140753327317100) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4764852231) (lf 819744752848519196) (lf 1153049058962374692) (lf 4764852231)) (node (lf 131403384971407) (lf 9297870661063897497616) (lf 131403384971407) (lf 131403384971407)) (node (lf 12617996332616565440534) (lf 7084360464600666636328) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445872513900345000124) (lf 1130481581190922252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745239183) (lf 878307491728326696) (lf 11745239183) (lf 11745239183)) (node (lf 135802505322663) (lf 9298077826646756917264) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925351) (lf 9371810775139363586092) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 138001863180310) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777399822) (lf 1135002771931029550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7084369465202851627036) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 819754093999734836) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 1130517868833275972) (lf 3391821) (lf 3391821))) (node (node (lf 22542605918217) (lf 13087014984) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679563) (lf 9371729702649489375262) (lf 1679563) (lf 1679563)) (node (lf 140753462165712) (lf 9372081002112122585152) (lf 140753462165712) (lf 140753462165712)) (node (lf 3359103) (lf 891802890870751240) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1006739467) (lf 89620667432988) (lf 8560181070686570725444) (lf 1006739467)) (node (lf 4362444841) (lf 7084324422609508073488) (lf 4362444841) (lf 4362444841)) (node (lf 2056403) (lf 918826688061177896) (lf 2056403) (lf 2056403)) (node (lf 17249067261) (lf 1130533258238197772) (lf 17249067261) (lf 17249067261))) (node (node (lf 1140957193) (lf 1144006675268616232) (lf 1140957193) (lf 1140957193)) (node (lf 516123) (lf 6715326497336932417564) (lf 516123) (lf 516123)) (node (lf 7852564517) (lf 1135001672419557420) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 891802896575283236) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 98966986031156) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 85768350007324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13429788191944845393964) (lf 1135006070466068532) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3391835) (lf 1130531063107223622) (lf 3391835) (lf 3391835))) (node (node (lf 7046766601) (lf 10939531348) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 864777994706092062) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662517) (lf 1135019264605601868) (lf 16443662517) (lf 16443662517)) (node (lf 756694357259911184) (lf 936856480001851400) (lf 756694357259911184) (lf 756694357259911184)))))) (node (node (node (node (node (lf 548869) (lf 878297594512916496) (lf 1062958370958917640) (lf 548869)) (node (lf 127554691580068) (lf 138551552344148) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 9298023791147809767454) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 6443155540) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9597722763) (lf 1135014318951071772) (lf 1153035866970128452) (lf 9597722763)) (node (lf 1369119578441187344) (lf 774698307187736592) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1810525) (lf 918826688598081576) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 1107970729880502284) (lf 2105597) (lf 2105597))) (node (node (lf 9731956877) (lf 810742495423397932) (lf 9731956877) (lf 9731956877)) (node (lf 1548459) (lf 711654508803112988) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 6715425586424339398702) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 1130533259848810532) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 918820092333621276) (lf 581699) (lf 581699)) (node (lf 130307900154029) (lf 864791188845625398) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375457) (lf 1130537660177088582) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 107212048072720) (lf 1153052356020912142) (lf 1335435)) (node (lf 59926403964941) (lf 1144052852273938467) (lf 59926403964941) (lf 59926403964941)) (node (lf 999913480043151502) (lf 86867861749790) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1144050111280365750) (lf 10402054152) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 95117487743109) (lf 864780749256523806) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 810727103401459728) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338135) (lf 7084333445201925619756) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 1130533258372415502) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 94564442988588) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 6715389547731715719196) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 864786791604420654) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 1130531060959739942) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125358017388738) (lf 7084306415907579953182) (lf 125358017388738) (lf 125358017388738)) (node (lf 1958123) (lf 100061330178102) (lf 1958123) (lf 1958123)) (node (lf 3342697) (lf 1130533264412213352) (lf 3342697) (lf 3342697)))) (node (node (node (lf 78582687194285503361908741) (lf 878294296783290396) (lf 1153012775078117412) (lf 78582687194285503361908741)) (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 6641611585233067819048) (lf 5704933395) (lf 5704933395)) (node (lf 2056427) (lf 129752774836232) (lf 2056427) (lf 2056427))) (node (node (lf 17043571204107) (lf 1135014319085289502) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508531) (lf 864770299064221712) (lf 65424767508531) (lf 65424767508531)) (node (lf 876645) (lf 7527091331768779194412) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 138004279394324) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 95663149137955) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 783712103512260636) (lf 12684992669) (lf 12684992669)) (node (lf 13282128667113555558440) (lf 95663954755630) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162439) (lf 138004279394360) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 1135012667535654947) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 9297933719155262193694) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936169) (lf 9298077853035035983936) (lf 17248936169) (lf 17248936169)) (node (lf 3309943) (lf 1130538762775740532) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 7305793449980110340134) (lf 13355835527)) (node (lf 1071961176664260774) (lf 6715371526736136437776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608356753915930) (lf 7084369471799921393704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975227967) (lf 1130494775330652172) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10671480967) (lf 107213658685480) (lf 10671480967) (lf 10671480967)) (node (lf 135252682399910) (lf 1143993478645710864) (lf 135252682399910) (lf 135252682399910)) (node (lf 1990819) (lf 1135001672419442732) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 129752774836246) (lf 3490079) (lf 3490079))) (node (node (lf 12953313437) (lf 819754099167117364) (lf 12953313437) (lf 12953313437)) (node (lf 12953575583) (lf 9371765730346996776988) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 864790090139303988) (lf 16040960235) (lf 16040960235)) (node (lf 3342673) (lf 1071964473856475204) (lf 3342673) (lf 3342673))) (node (node (lf 31338833174537) (lf 112163272966220) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 810734799982854174) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 6443139144) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 882796790993436680) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 819734300642795536) (lf 140751447654408) (lf 286739)) (node (lf 1400875) (lf 13087014998) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 86867190546462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 65428660084791) (lf 1144052852273938516) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1155085) (lf 756694358199435294) (lf 1153035867104346182) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 6715398548333900709904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321693) (lf 9371864816135868874792) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 85221680791566) (lf 3162371) (lf 3162371))) (node (node (lf 114358941237388) (lf 878307491996762156) (lf 114358941237388) (lf 114358941237388)) (node (lf 1564843) (lf 6346436651858344083484) (lf 1564843) (lf 1564843)) (node (lf 16443547845) (lf 810743596210094126) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 140748495478820) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 878307492667850806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 1134992876326518812) (lf 1630403) (lf 1630403)) (node (lf 16980484301) (lf 864791190456238134) (lf 16980484301) (lf 16980484301)) (node (lf 3514795) (lf 140754334302278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 107212048171024) (lf 936856480001851412) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 5829873768000938803216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 1144001175227203614) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023657) (lf 91269867290632) (lf 2023657) (lf 2023657))) (node (node (lf 112711552868493) (lf 918823944785068062) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 9371756716550672252944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054815) (lf 783720899605282860) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 1130538755930636302) (lf 3227913) (lf 3227913))) (node (node (lf 47830836371475) (lf 1144008874291871788) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 774704903452196892) (lf 4094074909) (lf 4094074909)) (node (lf 15638257863) (lf 9371810776238875213870) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1130534359494672422) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 756691605259616286) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911023) (lf 100062001283126) (lf 16040911023) (lf 16040911023)) (node (lf 3309933) (lf 1130538761970434152) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1105927) (lf 783715955829489692) (lf 140748494667812) (lf 1105927)) (node (lf 3154436111) (lf 6641539514444890226704) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509879364) (lf 7527055300772736909352) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050675347548) (lf 134150821412872) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 25840603750407) (lf 774711505823563816) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258007) (lf 79170609152016) (lf 65424633258007) (lf 65424633258007)) (node (lf 843811) (lf 9297978762848117375020) (lf 843811) (lf 843811)) (node (lf 3277079) (lf 134150821412884) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020038606860) (lf 107214061355054) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 7084360458003596869660) (lf 4362592311) (lf 4362592311)) (node (lf 1908967) (lf 1135002771931185198) (lf 1908967) (lf 1908967)) (node (lf 3342663) (lf 138004682096696) (lf 3342663) (lf 3342663))) (node (node (lf 8486322024707362447522) (lf 1144019869408149568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532530700077023300) (lf 7084333437505344225310) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906709713) (lf 1135012667535818816) (lf 15906709713) (lf 15906709713)) (node (lf 3219847) (lf 891790796242665480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 85767544659996) (lf 1107993268392067128) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 756683908007133200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056413) (lf 819747497601056808) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 882790748511567884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1187857) (lf 92365419733032) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 1134986279256850448) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852597349) (lf 918828888426643500) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 17181925398) (lf 3227941) (lf 3227941))) (node (node (lf 1286289) (lf 878307492533633076) (lf 1286289) (lf 1286289)) (node (lf 17114325175) (lf 864776896133988380) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 9371810779537410097204) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 140750642249755) (lf 3539285) (lf 3539285))) (node (node (lf 2751766537) (lf 1135019264605519939) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 9371756724247253647390) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 138546787385416) (lf 2007157) (lf 2007157)) (node (lf 734172510832263184) (lf 140748628738056) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 7674584201973245181964) (lf 1138821)) (node (lf 11611234443) (lf 139646433148995) (lf 11611234443) (lf 11611234443)) (node (lf 16040730823) (lf 918821191039942686) (lf 16040730823) (lf 16040730823)) (node (lf 13798700558169410289718) (lf 1144052852273938528) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 24740957921293) (lf 878296495940796446) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 783705505637187600) (lf 12282388627) (lf 12282388627)) (node (lf 8389369933) (lf 92365419888680) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 137998239203342) (lf 3227907) (lf 3227907))) (node (node (lf 3422740499) (lf 918828887084204067) (lf 3422740499) (lf 3422740499)) (node (lf 1466523) (lf 756690504137375772) (lf 1466523) (lf 1466523)) (node (lf 7449944167) (lf 7084369475098456277038) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 137999849816102) (lf 3424565) (lf 3424565))) (node (node (lf 95119098552453) (lf 100061195821110) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1144000075715493916) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127590573) (lf 100061195862070) (lf 139104127590573) (lf 139104127590573)) (node (lf 3228003) (lf 1130533262801600592) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483101701) (lf 1144003925214478352) (lf 936838887815544854) (lf 2483101701)) (node (lf 130303739076749) (lf 6715317483540607893520) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 7084324435803647606824) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105577) (lf 107762541953032) (lf 2105577) (lf 2105577))) (node (node (lf 112711552966797) (lf 107212987596830) (lf 112711552966797) (lf 112711552966797)) (node (lf 103366241173668) (lf 819734302656217104) (lf 103366241173668) (lf 103366241173668)) (node (lf 17114587295) (lf 7084360466799689891884) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 137999715434516) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044238822162438) (lf 819750800632234030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 9371720694350722990108) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 95663954657326) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 140748629696550) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120682653817520134) (lf 105564055699520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 6641602572536254922782) (lf 15503777927) (lf 15503777927)) (node (lf 17114718443) (lf 9372080996614564446262) (lf 17114718443) (lf 17114718443)) (node (lf 3244399) (lf 1099008061853302892) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 8781587017975575740452) (lf 4764803079)) (node (lf 61026049810471) (lf 711647911599128592) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 9297942731852075089960) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852565098911132447113276) (lf 17181138952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9731956871) (lf 810740302842593320) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 918813494458548240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 864785692227010604) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 91269867290646) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 107214061436974) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 810733701276532764) (lf 4228309039) (lf 4228309039)) (node (lf 15638241449) (lf 9372080992216517935150) (lf 15638241449) (lf 15638241449)) (node (lf 3244363) (lf 891820488761327684) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 112163272884296) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 783713202352799774) (lf 7181279307) (lf 7181279307)) (node (lf 140753462198504) (lf 1144019866924793920) (lf 140753462198504) (lf 140753462198504)) (node (lf 3441021) (lf 3758276616) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205152082650513412) (lf 85767678877724) (lf 140753058463800) (lf 9740205152082650513412)) (node (lf 4362461225) (lf 6420241635954756255760) (lf 4362461225) (lf 4362461225)) (node (lf 2056415) (lf 864783493203755048) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 1044920335097200652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1140973577) (lf 1134999473396146216) (lf 1140973577) (lf 1140973577)) (node (lf 516157) (lf 6346391615862070296604) (lf 516157) (lf 516157)) (node (lf 7315693637) (lf 1135001672419541036) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 137999715598372) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 98966985949236) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 918820090991411228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68726792429613) (lf 918833286473154612) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490135) (lf 936857584546742342) (lf 3490135) (lf 3490135))) (node (node (lf 57727112224777) (lf 10939449428) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 819742000042917918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329169461) (lf 1135019264605585484) (lf 68727329169461) (lf 68727329169461)) (node (lf 734173610343907344) (lf 129749620293640) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1204359) (lf 918823943845543952) (lf 7674584203072756809742) (lf 1204359)) (node (lf 1417261) (lf 138551552344160) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 9371864810638310735902) (lf 16040681615) (lf 16040681615)) (node (lf 17114783927) (lf 137998104625160) (lf 17114783927) (lf 17114783927))) (node (node (lf 42334217805837) (lf 810737553727979550) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 9371729694952907980816) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832738461) (lf 1144006672785342504) (lf 14832738461) (lf 14832738461)) (node (lf 3391749) (lf 936833944174329870) (lf 3391749) (lf 3391749))) (node (node (lf 46731190509587) (lf 107213927120940) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056347) (lf 9297915703657241051164) (lf 2056347) (lf 2056347)) (node (lf 7986864231) (lf 819750795464851502) (lf 7986864231) (lf 7986864231)) (node (lf 3211577) (lf 1130512369261789222) (lf 3211577) (lf 3211577))) (node (node (lf 125905424130181) (lf 100062001127478) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926090784102505085681668) (lf 6346436652957855711262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826438324271) (lf 918834385313693750) (lf 69826438324271) (lf 69826438324271)) (node (lf 3178857) (lf 1107999867945271376) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 711654507528044572) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 1062944631225090188) (lf 702640712344371216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 774711500656181288) (lf 14027432081) (lf 14027432081)) (node (lf 1040507) (lf 114359611817992) (lf 1040507) (lf 1040507))) (node (node (lf 7527046286980976582794) (lf 86867861594142) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098981675319574692) (lf 9371765723749927010320) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1585320401457348688) (lf 810742497369554988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 108862053597204) (lf 3244303) (lf 3244303))) (node (node (lf 1286299) (lf 878307492130979886) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 783712101901647900) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 918829987938271278) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 108862053597240) (lf 3195205) (lf 3195205))) (node (node (lf 127005338443943) (lf 107215269314624) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 7527046288075924013086) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 105559559307328) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 140754334613612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 819740898585133084) (lf 1044926379994841126) (lf 2617434119)) (node (lf 105015105872015) (lf 9371657637358869921808) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104422856248672278) (lf 810740296735686696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513899808129212) (lf 85221546557452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 96217938911371) (lf 92363808899107) (lf 96217938911371) (lf 96217938911371)) (node (lf 104465887019174) (lf 9371864802941729341456) (lf 104465887019174) (lf 104465887019174)) (node (lf 1892547) (lf 918828887084433452) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 108862053597206) (lf 3522845) (lf 3522845))) (node (node (lf 12819095695) (lf 1135014320159031342) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 7527091322972686172188) (lf 8523341871) (lf 8523341871)) (node (lf 7315742795) (lf 819754094670823476) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 1044942876092203076) (lf 3457357) (lf 3457357))) (node (node (lf 57727112241189) (lf 139651063988296) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 6715425577628246376478) (lf 15772262603) (lf 15772262603)) (node (lf 140753327947984) (lf 112155823800392) (lf 140753327947984) (lf 140753327947984)) (node (lf 3383707) (lf 936838887815544840) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2885787659) (lf 85768349966364) (lf 8707755023276515573828) (lf 2885787659)) (node (lf 3020234769) (lf 774698305577123856) (lf 3020234769) (lf 3020234769)) (node (lf 1728667) (lf 92364614467624) (lf 1728667) (lf 1728667)) (node (lf 141304359002305) (lf 1071941932861472780) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 44531361882121) (lf 1144021519011135528) (lf 44531361882121) (lf 44531361882121)) (node (lf 1007679) (lf 7084261378811794538524) (lf 1007679) (lf 1007679)) (node (lf 6778560549) (lf 1144008871808516140) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 1130512369127571492) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 98962489499700) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 1134992876326420508) (lf 17248559293) (lf 17248559293)) (node (lf 16980484331) (lf 1144013269855027252) (lf 16980484331) (lf 16980484331)) (node (lf 3440987) (lf 1062958374113345606) (lf 3440987) (lf 3440987))) (node (node (lf 57728185999369) (lf 6443139139) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 7527136360068471586846) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 1144026463994560588) (lf 139104664576181) (lf 139104664576181)) (node (lf 878294295977984016) (lf 1044942872669356040) (lf 878294295977984016) (lf 878294295977984016)))))) (node (node (node (node (node (lf 90119) (lf 810727101253836816) (lf 1071965570347876360) (lf 90119)) (node (lf 127554691580068) (lf 139646433132611) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132676) (lf 9371810767442782191646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135041812513980596) (lf 138546787303508) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624254603) (lf 1144003926019784732) (lf 1153049061109858372) (lf 13624254603)) (node (lf 1369129474045837328) (lf 9297933711458680799248) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 6510321749) (lf 918826688732299304) (lf 6510321749) (lf 6510321749)) (node (lf 17249050817) (lf 140747891376140) (lf 17249050817) (lf 17249050817))) (node (node (lf 114908697059469) (lf 819749693805658147) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548443) (lf 711654509474201628) (lf 1548443) (lf 1548443)) (node (lf 16443613413) (lf 7084360467899201519662) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 1071946881670430756) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9298077833243826683932) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 7527136373262611120182) (lf 16980484325) (lf 16980484325)) (node (lf 3408225) (lf 1130538759688732742) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 79170609111056) (lf 936838887815544852) (lf 1597579)) (node (lf 3020201997) (lf 1144052854756982908) (lf 3020201997) (lf 3020201997)) (node (lf 1071971074081079438) (lf 1134993975838162974) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17249001717) (lf 16844505096) (lf 17249001717) (lf 17249001717))) (node (node (lf 112709673787525) (lf 864777994370547742) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 810727103535677456) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523620447) (lf 7527055302971760164908) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1071941932995690510) (lf 3383707) (lf 3383707))) (node (node (lf 46732801122309) (lf 107213927219244) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362575901) (lf 7084324429206577840156) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 864786791738638382) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 1062940781927301158) (lf 3440955) (lf 3440955))) (node (node (lf 8412490009117514285188) (lf 1144021519950659638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 756691603649003550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943791) (lf 100062001266742) (lf 16040943791) (lf 16040943791)) (node (lf 3178861) (lf 1071984265065775208) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 936838887815708708) (lf 11074117765)) (node (lf 3154468903) (lf 6198817656675055681552) (lf 3154468903) (lf 3154468903)) (node (lf 133055068520594) (lf 6715398561528040243240) (lf 133055068520594) (lf 133055068520594)) (node (lf 2072701) (lf 138004547862536) (lf 2072701) (lf 2072701))) (node (node (lf 17043571204103) (lf 1144003926154002462) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772698647) (lf 864770299735310352) (lf 31339772698647) (lf 31339772698647)) (node (lf 827459) (lf 819749695819005996) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 129752774836244) (lf 3162391) (lf 3162391))) (node (node (lf 33537050976269) (lf 95668451049518) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091053) (lf 9297942725255005323292) (lf 16980091053) (lf 16980091053)) (node (lf 13282128667113555558440) (lf 1135002771931168814) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211591) (lf 129752774836280) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 1135012670153392192) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927441) (lf 9371864829330008408128) (lf 16040927441) (lf 16040927441)) (node (lf 3342711) (lf 140754334679156) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 891820483057057848) (lf 13356032135)) (node (lf 1071952929991475342) (lf 7084306408210998558736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827037) (lf 819747495990444072) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 85221546852364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11745222791) (lf 107213658701864) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161190) (lf 79171280355344) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8929278100447367282850) (lf 1144008871808401452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 130852286480406) (lf 3522847) (lf 3522847))) (node (node (lf 1302673) (lf 878301994975412276) (lf 1302673) (lf 1302673)) (node (lf 17114341567) (lf 864776895194464284) (lf 17114341567) (lf 17114341567)) (node (lf 15906726091) (lf 864790090273521716) (lf 15906726091) (lf 15906726091)) (node (lf 3375445) (lf 1130534361507938372) (lf 3375445) (lf 3375445))) (node (node (lf 57728185999399) (lf 112161125564492) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 810734800117071902) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 138546787287112) (lf 16443662515) (lf 16443662515)) (node (lf 107212047671312) (lf 891803990382395400) (lf 107212047671312) (lf 107212047671312))))) (node (node (node (node (lf 548883) (lf 819744752043212816) (lf 140753058463752) (lf 548883)) (node (lf 3154485291) (lf 138549404860502) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 86867861635102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975162455) (lf 138546787385430) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 24740957888523) (lf 878294296917508126) (lf 1153049061244076102) (lf 24740957888523)) (node (lf 12282405043) (lf 7084333429808762830864) (lf 12282405043) (lf 12282405043)) (node (lf 6241820749) (lf 92365419872296) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 738675560569667598) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 94562832187427) (lf 1204243) (lf 1204243)) (node (lf 1564827) (lf 6420223628153316507676) (lf 1564827) (lf 1564827)) (node (lf 16443547813) (lf 810743596881182766) (lf 16443547813) (lf 16443547813)) (node (lf 3309873) (lf 140748495216676) (lf 3309873) (lf 3309873))) (node (node (lf 88255274378863047984037892) (lf 107214598111286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1144000075715477532) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 9298023804341949300790) (lf 16980484269) (lf 16980484269)) (node (lf 3539297) (lf 1044949473161969744) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 1134996725959720976) (lf 1098986069003108372) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 6346382602065745772560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 9372080983420424912926) (lf 1712209) (lf 1712209)) (node (lf 17248985321) (lf 137999849668616) (lf 17248985321) (lf 17248985321))) (node (node (lf 95118293049477) (lf 918821190502998046) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 7084369458605781860368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523603999) (lf 9297942734051098345516) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 140754333843470) (lf 3293449) (lf 3293449))) (node (node (lf 47830836371463) (lf 1144021519279570988) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107765) (lf 774704903586414620) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 918829986596061230) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 1098969578946330662) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 918839882200670272) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 9297915704756752678942) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2089199) (lf 1135007169977696310) (lf 2089199) (lf 2089199)) (node (lf 3342701) (lf 140754334580840) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1006706695) (lf 783712101566103580) (lf 7674728330355460833316) (lf 1006706695)) (node (lf 7449468967) (lf 6715326490739862650896) (lf 7449468967) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 783718699776720936) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347516) (lf 138005084798984) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 81604190059559036492267526) (lf 878296496611885096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 79171280240656) (lf 65424633159703) (lf 65424633159703)) (node (lf 876611) (lf 9371765739143089799212) (lf 876611) (lf 876611)) (node (lf 3293463) (lf 138005084798996) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663780156267462668) (lf 95663954444323) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 810733699665920028) (lf 4362592303) (lf 4362592303)) (node (lf 15638257833) (lf 1144009971320143918) (lf 15638257833) (lf 15638257833)) (node (lf 3457353) (lf 138005084799032) (lf 3457353) (lf 3457353))) (node (node (lf 8486285992611741450374) (lf 1144019866924638272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101424440460528091144) (lf 783713201413275678) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17248919761) (lf 1144019866924777536) (lf 17248919761) (lf 17248919761)) (node (lf 3375485) (lf 107756703088648) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740061023700435124228) (lf 107212853379100) (lf 140750642249784) (lf 9740061023700435124228)) (node (lf 3154485289) (lf 756683908678221840) (lf 3154485289) (lf 3154485289)) (node (lf 1810587) (lf 9297978760649094119464) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 891797947766325260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 9346855575561) (lf 107213658783784) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542185) (lf 1143993478645809168) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258181) (lf 9298077842039919706156) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 747687708499165220) (lf 3309861) (lf 3309861))) (node (node (lf 1581213) (lf 107214463893556) (lf 1581213) (lf 1581213)) (node (lf 12819226783) (lf 864776896805077020) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478797) (lf 918833285130944564) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359063) (lf 140750642962500) (lf 3359063) (lf 3359063))) (node (node (lf 7046766629) (lf 1135019269370642508) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 7084369466302363254814) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415253) (lf 139646433230920) (lf 68727329415253) (lf 68727329415253)) (node (lf 702640711203520528) (lf 107756703383560) (lf 702640711203520528) (lf 702640711203520528))))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 882782497342423052) (lf 1335429)) (node (lf 15772000427) (lf 139651063988310) (lf 15772000427) (lf 15772000427)) (node (lf 14027382927) (lf 918821191174160414) (lf 14027382927) (lf 14027382927)) (node (lf 17114783987) (lf 16844546056) (lf 17114783987) (lf 17114783987))) (node (node (lf 42333143965709) (lf 783713199668355102) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 783705505771405328) (lf 16308953267) (lf 16308953267)) (node (lf 6241755165) (lf 1134999473396301864) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 882790748645785614) (lf 3260675) (lf 3260675))) (node (node (lf 5570224147) (lf 918828892922937388) (lf 5570224147) (lf 5570224147)) (node (lf 2056371) (lf 756690504942682140) (lf 2056371) (lf 2056371)) (node (lf 7986815079) (lf 819750794525327406) (lf 7986815079) (lf 7986815079)) (node (lf 3408183) (lf 882796796832153638) (lf 3408183) (lf 3408183))) (node (node (lf 125905692598437) (lf 107214598209590) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 1134992876326617116) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104127393965) (lf 100061330079798) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260771) (lf 1071971070926241872) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630585349) (lf 1143993478645571600) (lf 107756703383574) (lf 4630585349)) (node (lf 130304812884109) (lf 7084252365015470014480) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513254010118275088) (lf 774711499716657192) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140753999134952) (lf 138001863180296) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 6346382602072256233604) (lf 86867190505502) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098981675319574692) (lf 819734302790434832) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1585320401457348688) (lf 810742495758942252) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 91269867290644) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 819750794189783086) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 6641611578635998052380) (lf 12953559221) (lf 12953559221)) (node (lf 16577781959) (lf 1144009971320029230) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 140754334040102) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952352403462) (lf 107215269298240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 6715389548831227346974) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114718439) (lf 918839882200711232) (lf 17114718439) (lf 17114718439)) (node (lf 3285391) (lf 1130537662727225452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543626759) (lf 810733699330375708) (lf 9002947946860493013028) (lf 1543626759)) (node (lf 61026049777679) (lf 711647911733346320) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 9371729708147047514152) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131228) (lf 17181925384) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96217938927759) (lf 819747502097350696) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730988573316399126) (lf 918813494592765968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876163) (lf 864785692898099244) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 16844783638) (lf 3440925) (lf 3440925))) (node (node (lf 34636696838159) (lf 1135002771930857507) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 9297969746852769595420) (lf 4228309023) (lf 4228309023)) (node (lf 15638241449) (lf 7084369478396991160372) (lf 15638241449) (lf 15638241449)) (node (lf 3293515) (lf 1130512371275055172) (lf 3293515) (lf 3293515))) (node (node (lf 2751782949) (lf 13086916680) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 783713203023888414) (lf 5167996939) (lf 5167996939)) (node (lf 130857723298000) (lf 1135012667535917120) (lf 130857723298000) (lf 130857723298000)) (node (lf 3506557) (lf 108856348950536) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205152083120300038) (lf 107212853395484) (lf 1108019656671526968) (lf 9740205152083120300038)) (node (lf 3154452497) (lf 6641602564839673528336) (lf 3154452497) (lf 3154452497)) (node (lf 1826971) (lf 864783493874843688) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 1130531059214909452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 44531361898505) (lf 1135014319756378152) (lf 44531361898505) (lf 44531361898505)) (node (lf 499739) (lf 6420178592157042720796) (lf 499739) (lf 499739)) (node (lf 7315693605) (lf 1144008871808499756) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 882795697320525860) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 98961818411060) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 85767544700956) (lf 1581121) (lf 1581121)) (node (lf 68726792233005) (lf 9371864822732938641460) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 1130517868967493702) (lf 3539287) (lf 3539287))) (node (node (lf 3825541129) (lf 5772050499) (lf 3825541129) (lf 3825541129)) (node (lf 100344827939107644646129676) (lf 9297978755151535980574) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724936101522781798452) (lf 1144026463994544204) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 711647910458277904) (lf 17180327944) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 1335431) (lf 918813493921603600) (lf 7674593210272011567118) (lf 1335431)) (node (lf 3020251173) (lf 139648916504672) (lf 3020251173) (lf 3020251173)) (node (lf 16040648847) (lf 86867861733406) (lf 16040648847) (lf 16040648847)) (node (lf 16577781943) (lf 85221680726024) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 878300893987373086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 6715425569931664982032) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353181) (lf 9372080988917983051816) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 1044920335231418382) (lf 3416479) (lf 3416479))) (node (node (lf 46732801122323) (lf 94563771899948) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150015983770) (lf 9371702679952213475356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927751) (lf 819750796135940142) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 936839992360697894) (lf 3277113) (lf 3277113))) (node (node (lf 99517413499013) (lf 107214598307894) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 6420223629252828135454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438291503) (lf 918834385984782390) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211625) (lf 1130538760359821392) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 878288799225069596) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 1062952877763674252) (lf 702640712478588944) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712273) (lf 774711501327269928) (lf 1712273) (lf 1712273)) (node (lf 2072827) (lf 138002668584968) (lf 2072827) (lf 2072827))) (node (node (lf 7527046286980775231620) (lf 107212987695134) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134153036538020) (lf 864770298124697616) (lf 134153036538020) (lf 134153036538020)) (node (lf 193520556818512) (lf 9297969755648862617644) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326223) (lf 114359611818004) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 107214061240366) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 7527055294175667142684) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 9298077843139431333934) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 138001997414456) (lf 3227973) (lf 3227973))) (node (node (lf 100616656707719) (lf 105564055797824) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 774706002963824670) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960233) (lf 918839882737614912) (lf 16040960233) (lf 16040960233)) (node (lf 3195253) (lf 1108016360619688046) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4764917767) (lf 878301993364799516) (lf 1062940778772758566) (lf 4764917767)) (node (lf 131404458746023) (lf 6346436645261274316816) (lf 131404458746023) (lf 131404458746023)) (node (lf 778333) (lf 810740298346299432) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 85221546573836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671480971) (lf 92363809120296) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974220161190) (lf 79170609250320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892515) (lf 94563637723180) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 138001997414422) (lf 3359007) (lf 3359007))) (node (node (lf 999903581552459918) (lf 1144009973803499566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 819740899725983772) (lf 8523341855) (lf 8523341855)) (node (lf 7315742763) (lf 9297978767246163886132) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 1130531062973005892) (lf 3178833) (lf 3178833))) (node (node (lf 3825541159) (lf 112155823800387) (lf 3825541159) (lf 3825541159)) (node (lf 1925323) (lf 7084360459103108497438) (lf 1925323) (lf 1925323)) (node (lf 1990771) (lf 112156629106760) (lf 1990771) (lf 1990771)) (node (lf 3408255) (lf 1062939679260966920) (lf 3408255) (lf 3408255)))) (node (node (node (lf 5033271307) (lf 107212853477404) (lf 8781541999571487998020) (lf 5033271307)) (node (lf 4362444817) (lf 7527046280379342618640) (lf 4362444817) (lf 4362444817)) (node (lf 2056395) (lf 92365419773992) (lf 2056395) (lf 2056395)) (node (lf 2105599) (lf 1130534357749841932) (lf 2105599) (lf 2105599))) (node (node (lf 5435957261) (lf 783720904101576748) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558540946620442) (lf 711654507863588892) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15906709733) (lf 1135001672419639340) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 1044925283906158628) (lf 3195179) (lf 3195179))) (node (node (lf 1351843) (lf 107214464090164) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 1144000075715379228) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726093) (lf 1135006070466150452) (lf 15906726093) (lf 15906726093)) (node (lf 3490139) (lf 1130533262130511942) (lf 3490139) (lf 3490139))) (node (node (lf 128104447402149) (lf 13087014996) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 864777995511398430) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549861) (lf 1135019264605683788) (lf 16980549861) (lf 16980549861)) (node (lf 774708755769425936) (lf 140750642249736) (lf 774708755769425936) (lf 774708755769425936)))))))
set_option maxRecDepth 524288 in
private def p34821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407482a8533076d4076829806700ca40f4828901ca37b414c03383a9207a45ac82b50518a36461a3a2c4ef0a2a15121d7d0511fba015482983c30a320e143a283aea2c3432c8b051598d6245642a25189a2b21ac233bc5bd0ced1d1682983c303f61d143e586a9231146ee037822b0d5e0a143c1870e8de71bcc3e591b98d5201ba82cc0f500dd1e4e2d084d30f661f343c9400b80160342829d05920a5464e0f280530a4a464a888c4a72221003628e800ca36f156c2d047a98f9a1ea2215c3db0905109e2138473085544560f282c9222a01e28dac0d10d731f2c35c47b58f861ed28d9c22b09ea0fbc8d051b1a2560a128b4c2cf08ae45a48c547c78b421c8e37e872d0f751b4611583ef013d18563ee872305fd00362ad86150f821f1c3e6872d0f261b44269800d0269461e0bc81e1230d46be2619144a35b032489451ab80ea44e48d4c2c72315436e0c090daa32701e42f0861523261bf28d3c3390471469606886bd0e9144ae89586f28d8f1f2c363519f871601248cf51a387b610a203cc17900f146862ad8578a2ff0e1416783b1231645fc3a5519f880a0e9a8c0d14723021d128cec38d0a560eda8c4d18900e9466e28f85a0a333147c8a2519780aa451216dc61709cd0b6616c82db063d46562619128a3271cb43e351918f9a1e4c26941d1830207428c7c6ab00e1416631a9058a30701548c18070a29705e402980798a4a452a03bc077000201e28c6c6d50dc144d610c831e8e7b44d439e518b82f2149c0da51898066409a89dc179058e44ec03b5187849a06ca8c2c05500ee460e358872d0e9a451a8b8d1710df945ae16382a7222a45aa1d4c013004214341d451818f961aa403a517f8f061bea8bec54722f745148bcd11b0f3945de12781b2875b0e141d651758bca14342735173806e01d28b8c72d0f4a150a80ac035006240521d8c52308ae0ec28b7d16100aa1e8c03a82e58f061aba171c2e306160b9201fc177007d45ae0bc916aa2db1bdc35ec7c30d7945ae28d805d036945a609a86f90d9b1edc36642bf83320aee15f83030575436e03390daa2cf12c42d7866ea1cb0dc4872516586520c8c1928cbea213187488441a382fe011c0d1516387b61092383c7bd0e0d458628c8546a2bf14440d5515d810a02da8adc36905b9456639687a4845b1f2c3a29144831f05dc01d822d031d455e04280eaa2ab021405d41d3830214e40e950e786c6439a395c2ff0e721caa8a9c2d522a31f8438cc7c90e31085611d8243042a02e28a7c085017145360a1813d01711efe3e687bea2530154894514b859206d28a4c01f09cd451e2939145870a0eba8a1c38500c20ec28a0c28f063d44fe1838319047144f60c0853509cd44ee0da91398e6e1aa289bc0730dd71bac89ac7cd0d5544ce3d0870d8f861c32898c545225f06cc896c7370f3944ae3e58708a2530e141d78073224f1d143e586a8a24b0f2c1df8e3aa2473d3c1518ece8ed71f243b547d189ce190c2f484828d3f1f4434f91218f0e12ea88fc32706f54476245864c873f0e0c1cf511b8f961d1288cc177031d193e31d864e8c9b18ec3265117870613bc1e2839e807f0a8c278803f0321445617986f30f961c6a060c213011203aa05ec4b506e619d200ac0bd002a0302230c3330aee194a1fcc78b0f1a1cd21fac3f508c20fe2349c3670ce9117622e86a10dc5197624d865c8b6b0f7c32284b10b6a19d4186856a8d2318fc32d865d0bca141c27343fb80221a4c3484087810e0fec05d51138c82185c33984710bd5444625e866b221f1f6c3c2467786e219da886c5150a91442e278818ea2130db43384259811209640755107852e0c7a882c28f05bd440e378871c8cef190433b471f8f6e1c7a880c38b075143fe1c5817f009600b2201c50908060e9287ed0f90a8d1b0e3e686c28f631f2c3d850fb9d523a9c24150f98de21e7a3bac51100960e9a3a0c7830e811bc63e686ea8d371a6c378408b8286022a36fc7750dbd43c620b90f0a1d343a436f50f78b3609a287ac5cf06fd1a9e36f86a721e71e1425e50f1882a09a2877c64103a614d429c8676a1db06040e950eb81d209a2874c7dd0f09439e1098268a1cb190425885bd0ce9438e0c0853b03a5438639f86b78f861ada362c7b70d891eae3e187aaa1bf18fc32e50dd8f9a1cf286dc53b03a14366004800109ea15e41cf87ab0f861cfa3b7c7dd0edd435e36a8786a1ab42943c347758fba1f3a3b9c78d0ee91a863508772a19f433c603816f1615433e0b490cea1a70ce485d50d18e2a1f2436b50cf82c22dca338c6410ce143362a390cb8e7a1f343cf50c984260992863c6a30fad4316046856d2175430e3ed87cea1830b9c85fc31304d942f60c18185063d42ee109823ea17318fc1a385970cbd429e31d90a6a15342a41bd50b78e621b563e986d4a16b0cfc10981932166100411d50b383260cfc11c50b1871e0e4424142418166067c12050af851e42b6109833f063d42ae09c8499029542a68528730a14f126432847918dd21cde3e586f28d4b1a9439b468f8d1e1e4426950a58fa61f42851c72f21431f7436f509f8fc61b963c686e48fb71f743ed509d811a08fa84dc33f047542663ed87dd0e5d1a8e35186daa12f04e424683270295130609d84a906a2056225fc4c108be12fa84ac56b0632120a849c3df0845) (ReplayFast.packedGroup 6 0x48a2923c4f12425491617287a30a91490e28c83c3006a490627892368ad315a410d523f89e2145487e9212a04f00c40279026a47b014c357523b81f601da91cc04b220148de8ac8072a46b0f8c1cf523384ae1c5a918c545245f1e8c1728076a2fb14548be422d845a1ba2916c503245701243c65229806e44a2903c1ff240d1abe29086aea44f10dc3b186aca44b0a9427d8190a447147c910c3bd2289487e28f803101fa44a21eec3dd0ad5487614782e0a207440c179521b80e644e40d9521987d610da8dad1b50d51485e29d81cea24f45148938070a42b0efc2a250cda19a0e7a909c03b044e4462908c0410546064281ac05d058e40d2907c50f03514836147836905c144ce14291330a91482e19f90baa41314140d351d1a3a21512903c52f0a0a48160e881cf035242bc0d352038a2206a2900c30d047d47fe28881a6a25b146c89647178a3607a40d944118e2e0b52205c40b08d61042885c52700c2093c88551fd8a76036c0e751fb8b22175a8b0c4ef22c213e28fcd1c307b6119c21151f784c214d487650ef84c243ba8d4d1a909f147d61b582e0a3e7044409951f18bf2139a8f7c785097547b61b0837ea3d700f41f591aea3d312ec3938786a35f10dc3b0875f21ba446c8d751a580b6459c12891a4a3cf0a3c15a51e58a72073a23cc47108f210a28f1c1190059478623b84810849477e12885a0a3bb13bc8be51db8966057a8ecc4f907d6152a3bdc1df0ef5438627a807b007a08ac04f90e1073d475e1f491168a97152c21b51d587b6101a8e9c4eb0a8144b68969192a3a31e7488d865ca39f16cc2ec517589da151a27cc03d22e90e8627c83a0a39b1cdc81a51cb89660dac0af51c9849a06ca8e2d1c501a144561269114a2f345148bc8548a0930604016503fa07e41240f1903aa38f130c1cf51c58d7a1a528e1c3db0811152e3b1873e8a93152c2618548a38312d40af4efd9df63bf424150c186d243028d7d1af073d46a6865918aa25b44b48c55199a31613bc020879f21ba0e828c9c059049a146c0d9518b89de15128c3c533076d45fe110829b0e0545d61f59116a2df016c89d510ba21619728b6c4ed0a95155e2ab862d0c6617ac273516b88e211e4212516986d20b7a89dc65d0a4e0934885511581a245b40d9510b8e9a1bf40d9503f83f2077c81f50ef8a6a073a3eec4670fb942563628010a0af14ec1db50558a5a0eda828c0cb07f51f7623584248fa7123425d47cd878645ba3e5c1e522751f2628d90568f8713ac8bb47bd8a3645aa3dbc51b20a91e6e02991148f3301848b44797830243ba3cac64521291e361c591c08f17013c82847838592464a3c0c053230d1dfe1c591748efb01848bf43b1870a0ec23bdc06123511ce60bb910a88c318ec230414b8272052a0adc13b02b5195631d8654831b05dc0c6419182ee06420a6c1390299053e09c814e873b0e0c1ce43a387060e8a0acc13b02b106de0bc81b6836305e40d841b382f206ca336c63d0cd919a631e86688ccf18f433346518c7619421d9c3850765194e31d86528cd718f433546e78e721b9a36ec7390db91ca63c687288e5b1e343c546978e5a1a5a390c72d0e411afe39686be8d631cb435847118f061c4234cc7830d311d2e3c1874a8d9f1e0c367475d8f7a1d723a7c7bd0e9d1b063de86c08e2b1f2438a47278fa61c9a381c7d30e0501163e980448eb71f4c3ad47518fba1d42380c7b70e010f663e183d88dff1f0c37f47638f861d8a392c7cd0e490a363e6828c8d3b1f3434e46b58f9a1ad2389c7cb0e251a363e5868c89a71e6c26947798f32134a3abc79709a51d563ca84d288cb1e0423247538efa11923a8c77908c91ca63bf84648e4f1dec23243d98eaa0f62392c75307b11c4e3a883d88e231d5c1ec42ff8e520bfa382c72705fd1c0e39282fe851b1c4414647018e260a32108c70304211bfe38082108d3b1bfc10846978e0a0842022c69d0089004634b80108d2b1a54008468d8d1a004234cc6990021459e02d9198a2bf01848c5514782fe457a0c7c4f7031d1a4e32091668cbb01848a341f38c7e197201fc1f3007d19d6320869288070e2c201425980c6096208cc141023117ae32185ea8437060c10d466f8c8219ba339c6410ce5196e3208674839f06040e741cd830207320a9c13d02a506ae0bf81aa835305fc0d441a582fe06920d3c17f034d072e0c081ca8ad719142b546598c7e196a32bc63f0cb1111e31f8656876f0e341db43918722111a0afc13f02bd197e31f865ea14f0cd485343a787160e9a1d2c38b074919de2588676817b190405e50e380ce438a3bac38b0ee942e624d90b8a3830ffc1d344c586260c3416f4243898a16820dac51b02f2414c0da423d847a0c1412151bf88d610a28dec5b30bad415e0f19056a33f14248cf50af86d242ba36dc6db05fe1e3439446fd8e5a1bf28bbc1f90a8945ae0f1912f82f24434127912ea2630f6c206505782f2093c898505583ce01e4829d12d0a8d413e25983db0845411e226903d8f0e1da63e9876887430e0c1d0503582f206d2813c0ef00e5407628c91449fbb000c03947a581c200b2357c17922ed0ebe1d78fdd204e00cc823838d20a607ec29f903500a21abc1e4904f237a0edc29d8533207a45ac82b86310bb51abe1c6905303f601d435886af0e5a1e0c3d286fb221a)) (q (ReplayFast.packedGroup 6 0x3a4412790faa497050c09f843d01d544ee1838319047e12040a0830f08de050c984925f263a098c987924b02fe43fc016840f071a4c847318e591cda39bc02c913b077a386a990c22b26424c1a925c30f060e0c6411f9309263a098c92f8481028211bc0a1931f0456492c983802d0716103c990c91707de3c5c1268e96a63f398c72c8e61049a08a4983524b860e0c6411f925f0456492c21d813d0456211c48b8097087e1ffa925c307063208fc92f931d09b2120423b846f081a109448b924b262d4c3e984848108de0754990931b261e171c206931ea63705040a1931aa6430754990531da4be0c1c18c823f090211bc20d840d26394c8673181d703c639849048e74a63f05040a1822b122e4c5c1f690ff1e3e075c1d7531d883605040a1931d04564c7a98ec41b0282050c98e8e6104524c7e48b9317071600b426c83a6a63b107c737841b1ce605040a1817f21fe00b473693170772275298dc1a702fe135c016531986a20dea48bc1410286245c48c802ca62f4c5c1f683e91cd94c5e73983ef1eb14c5698a81d703da38b298aceef03c238a2987d30f03de078c777530f9dfe075c791525f860e0c6411f93090282050c987802d24be3d8426c83a71cf205fc7818227090211bc206843d08361ffc0788ea2a4971204237924b074d497e1838319047e3c9c0bf8f0303ae39e4113848108de0e4c92f840f0dd2245c39b83eb1f264c5420a8f7ca62b149c0309314a61f0c1c18c823f26123c9c73c848108de0e2c1c6840f1ec23df401e852700c24c3c781822709fa075c48c911907d61ba47c98737262b472420d8ea2a61f3c9c1c68f7d0a4e0e2c7b0803d09ae069c0ea8e4501f60ef48945309890205042378143030200b41c5838d09ae103c9848e791ec23df401e930f1e06069c0ea81ff1c8a3e8c07d83c926271464894530f87163d8401e813d044e246442483eb012e3e4c98793118b8e3e8a985c38b1ec213f401e838d1efa39141de930aa61f0e347be838b1ec20eec0f787390dde0b94722805500e54c2623784810716103c1c69251045213dc48c93091cda39bc021930f1cea14641dd81ef21fb43f439c530f88de12041c5840f045224649848e6d07d24c362e38e72a6130e2c1f783ed26123d62985c05524ad4c261c585c91edd494626b838d07164944115891907de3bdc7aa81a703fe38d47ae83c3122549467368e6f1cc213d40d381d503fe386c9288e74a5fb0c1c18c823f1cf214fc0a081431cfa175c984818125fa00b40ea81ef09ae069c73053099cfa39e42758307063208fc0a0830f0286398c132824f260e08a4730817f21fe00b4736838d1cde01841dd87c8a60f05040a1890111fe00b297ec51509d605040a18181005a0e2c1c68e6d1cde0eec2a2879d22364c0c97e930584523982981d30303f6386a981c143028243fc736851503024c04016838d1cde0eec8cb8e1aa603050c0a090ff1cda00bc70d83c90a8a1e8c17292ff80ea416402a8e59082e39ba97ec38d1cde0eec48952fb813a05322c4c57f0b12139a958c68525614be63428349093e4b3486f85f925e91cce38c8732a5ef129c31e8139091a1c9a97ac5870afa139a979c5fd0c0a139a978c4a5094e3752977c58d081d4bb624692d4a5c30f6c9708406a5d7123496a92e9a1ae12ea973c48d25cb4b54971d0d709794b86286910125bf02c40a952dd82b64b6e87484baa5b31f6c850835f07c2056c2cd80c308594b5e21d91a2a5ab0cc404a814ca5a7129c2548c06a017420c80583bd21154b461dc83c71fe14b3e0dc8266a59b0d2432c426b893e4ac2133c26b061a099a965c0db259316cc1344461891249d423052c78b1a101a962c1b905c54b0e2d892bca58306e495fc4c504c94af61b8865a8fc31f8433452bb867a437a95cc0630395436e86d8426a5474a8c3ea43e186be12bc33542ad8e2a0ab2045c3e101154ade28581a6a5670cc40a785f50dba1f6495945e98bd20e42155c21f055543de06190f68ceb12c433a52b58a1e142c32f52b38aee125432a52b18692437a957c49508c14aa621f92a8a55b19fc955c5b122114aa62d980db08514a9e2ac820aa54b180432c52a38ed61142950c6990ef14a7e2c5929d8b02139a94dc3530cd14a6619785f50ca14a5e0c9829105694a5610980db252716f41b88268a523064c15a528f83260802946c28f05714a2e2849100a51318241715151a2a219a2943c7190dc54a1629a81cca5071f6c335476d8dba1db2940d0a50ca149fe19a84990ada194a93ec193056d49ee2f682b8a4f3018c01652778b1e437a93ac7d724e71cb425b527186ba0d7c5e7526fa13e056a936c08d0ada08fa935c313047549a6186823aa4cf1dac22652658c2219a214fc29f045d053e195848f013a04940a747738ee61f8a931c60905c149860dc8262834b14140d2525f89fa484a92ec1eb2425440e91282a5220541660279058a4b748443758076a4b3040403b5257a42603ec89b51f780c647da92ac03501f644dc92352538f4615121d0c44b0741494601b87cca1df018c877524f858e0bc23c5c6a90e6e1e2a926c6b100ed45668ac9026a497105420650518d521b1c39b86ab02f240d41638111099606c482891f2a4730a8c0c644fb8a2248e20c8c1ed09f60aa403786eb03214926172806e8ee31dc422c522981ea) (ReplayFast.packedGroup 6 0x7ac71846d19c3608ac1838319047e0c3c14382691c92156c122848108de103c71a91b307de1e9c3d880db1d0e29fa21cc287048a245c01784390da21f1c35a822909ee446437487b11c9209142ad8e878b42147c18c830f1c3638e407f90f11c791f1e18c82450da20c3c724855b1c3603fc8d98e3d0f4e43c43d8919b1c711b4672486d11c351c3e378870a8da308ac142870b0f521bc48d9818f0d6b38d40258e2888730c64187828704d2091448b802f0d6a4c1421c84f722321ba437687b10e1a0a1418c830f048a040407d8e731cfa43c42ad85a10a3e39ba35ac319061e0a1c1328269048a245c183823f09020504237814321fe103c35a810101f639cc73e87c721e2156c737851f00aa16848a2874b0f711ad60a1814121fe091401786b50da21c3c8dd87c79cda0ef43e3470f8286050487f80730d561aa435690dd22361c34142822b1cda397427a83a1073e3a0498b93030c6639d2368c2451cfa3d9411583ef187207fc7d383c922651ad60a1814121fe001c38780770d561ad47438e7d0da23d92743c0510ab6397c76c822b07de4362387c055000e1f1c3878f651f020f1c482c4171f2d1f1e7368e6f078e105c739470f84560a1438587a90d6a46cc04f857b9eaa105c98b4439805e120423b846f08fa4c1473080fb050a1c2c38786b505ca01bc0038055013e3bf41f68417075d0a1e3e3913b247a241471480fb060e0c6411f89171d0e156c982848108de050c09f930b0d561ab43d4870d0ec645f414382851d1e0d3c0758109081a0ebc1f68439177a15ec245930f89524b72985c0fb005e01bc0288ed2a60f4624039523d9c52075498a81fb039e14bc77f513b8f8e44ec0ea931503da07bc0e7852f1c8144ee27b8905060e0c6411f89170f8e3a1c2ad9305028604fc0c786ed0f561c342bc917d07da44ec71e930f1c3d44ee4828307063208fc48b87c71d0e156c98284f7031e1bb43d5857907da1c3437780fb050e03ec48b802f22763b86172806f00a23b8289dc377027a04fc21f8172920b0c1c18c823f122e1f1c743930508de11dc240847d0f2a00bc7308e1b09ee07b488c86e90e6e44ec482923d1cc524162ad8e6109ee00bc0f691190dda1eac2bc86f10f3e1bbc17286e902ee005c00c93071cea14bc87689051cda4c5c1c1930b0d1e177c2aa84e6a617147c73784172613416472c49059cce39840bb801700320c1c18a85031cba0ad427382a30bbe2414650868f0a3a167c742862119814c1e28a85450786415c737513b860e0c6411f8143027e44ec6188e6304a2073c72c852f260e03aa8bec25101e20a12743d3051e0e39248be8e7d005e03ec0f68a5f031e1bb437786b71d0d4c061f78c389d0f0b9473e80fb1d0e042482c8ea69d0f3a1c73e517d9cfa00bc0ea818f0dda1bbc35b82e51c9203ec8be8e879f2e0fb4743517d83aa120423b846f08fa416403790fb00aa105c7c04e87813e001c03747c7922e0c1c18c823f0902050409e846f028643fc20787c71eca39f47248ecb07de08ac5958e87033232e40928ce89d0f30e40f081fb1e563e9c29781ce8f8f11bc2408143028243fc2078917005e0c1c18c823f0ab63a1c9808e6d1c3613d43e38e63039e14ec2978e6f1cea0ef402a81fb22f91f1e0f087c6a60308ac98083ef09ea46cc6538c390f5a093c13b874114fe0e7c9848e2d078e10fc78f5309839e14bc983c43f0bad4c061158e3522763c5c0e7853b0a5e3d547ae83c303f630da89dc24f03c230c2743c143028243fc01781d503323a1c115913b1c6a03ec9808f17049e14840298285225606ca980c1d50286050487f81ff1e723d7428a92510f864bf68c4923aa4a30f0c82b8f54a27708ac09e83ef09ea46cc6538b2b19721eb41278741073e0e8c0928eb71c4607fc1e48ec29d0f07542ad8143028243fc0178e6d1c3613d43e38e6303fe399c73a83c90a2a4c043e18e730f3e43748eb47c7849e148402987c70365245e1838319047e12040a0830f08de050c89d8e8702fe061c87f931b005a103c1c6891725fa08ac9288e7d1cda39bc7318265049e386c1de893ea5fb0e342378481081e0c6409e830f1cf23ec47b08f7d25fa0994793824f1286027442852fd8a3e00f40ea81ff1c8a3e8c07d83bd24970154824c0732312462a48bc307063208fc7438143028205fc016846f090243fc207913b027a0c3c48b8849209239e47d88f61012e0fac4008f9324964c1c0848268a49709440848ea2a0930c1c18c823f08de12040a181411d0e43fc207891702fe00b40c3913b061e4944132904926113a1e89d8307063208fc0a0830f0286492c9828917263a09a41328181005a0e2c985931726424bf473a85d11d0d4c8609e8849012e0424400530b9cf23c0c98581ed1c894c7698289170282050c983930920923ec4781824f1e4e060401684dd039e07549855049a60e245c240814108ee050c1f69321263a3e5c211824f071a412478f53218902050423b814324be0604016931f871a10b298ec143027e4c3e21f80eaa6134c1c0a08143027e39e473e824f04a2398c72c818101d600b41c5843f262d4c1698493051cf1492e89d8307063208fc2408141061e11bc0a1840d081e0e2c016818104ca492c92f930726124c7c73c5309844e08ac781525fa4be09441268f2aa4bf120423b846f08fa))) (q (q (ReplayFast.packedGroup 6 0x1adc7b292fd22191ade0fd92fd0e8a47647cb45e58a520e3401881fb0282050c2b285c10a6648ec35582e521ba1e8c786817f0a1643fc35b84e71ede13e48c583a10a2e3e642f28f9c8d6f05040a190ff1d7e13e475d46b58f2a07ec35b81fb0f8e0e340a0814302fe142c87f802d1cda00bc72e86b50d560b9486e87a307421d148c58e811cfa145c28d85651d0a398c2f2913c8f8f05040a18e6f1de6146402a90ff1cda00dc8244795820203ec73946b38a96001c2e787c70d663b343ca46b3800e170c0fd848108ee11bc23e89151de61acc77e923f1f011ace01886b29de739847378ed980aa490a48ac0070b9e170c0fd8141028643fc48a8e6d1cfa39bc01b874500aa4c1a48ac143028243fc0fd89151eca3e0428c8ed8922b050c0a090ff03f6145476c8f55122a3b3474b4ed98062462c3d182e5204e01cc02a8ecd1d351f1e2a580070b8610fc20b8319061e09a43ca8a9120ae497a3cac0f501f639622a5c00706320c3c70d87c71c92152c76c8e1f04d203c4128843f1521152e3ca8e351c36152c71e4ed98b9e3b36183813d061e04fc0848e8786fe05ca48bc48108ee108a48ac07b01e246923e3c713000d1eb620f810c8a9713e41f580ff0a951e5670d80070282050c87f8e2903de48fc72487138b823952368c4151ea91ade73080350a921e8c17286b5a5fe01dc91d81011ce515762b2913c89b714241fe83a6874707c403a41a589b6166204fc7430d6248ea003c0071c8a001c48b809f1ec239e401780fb07463e8c0fd83c90aba1ad47be841f1f6214548d481a48d6b0f24359c1fb262515760038917013e3d840178e7907463e8c1e481fb01f63a8c81386ab0d520b9486e87370f4613e48c98f931e4e1d147d8855d082a44a47be455d8a32415c7be43a39ec203ec22283a3077a0f1c7be8f93082a105c7d88ea31dca01ec128804f236a0a1a222c1f71e8d0e8e7b08ec707461aac86e83a10c663ed21d1c0fb0745027e73c802f00964c147818e451d8e07b407d809f07473b94143c05100dd069620b8f92813f07b435586f124723d1a003c307063208fc14380071c3608ac240846f013e103471e83ed01fe29fc0868cdd083e38e41df8e41031f171472a409f800e0c1c18c823f122e0a1c70c8e1b045600bc2408137027a11bc09f842f031e0e4c1c184f507de103c48a8b2b177a106c6768e1f0952123425c807b01e21e1404f86b30d6e105439f8e3907461b4434684450ea21574389418f922e0a1c0038e1b005e1ad40bb81a5082a38e41c286d10836387c03d818e8da3016c20d8e1e887307bc2e38e40834b13dc92e8e30831f388c374868d02223892003c287000e063c7378917005e05040a184151ce604040d290ff1cda4c5c27a83c70a960e7a0d2c007031e39bc1438917005e398427b81ed034a1bbc172841f2611063e0038287122e00bc0c78e5901ea1b4473a84390f2a0f049864795805e03d43688e7500aa01cc35590dd0de21e5473084f703491e560178141028643fc7368e5d074218cc740443983ee399a0c7c02f031e1b4473a841b1ce60f0421c81d503c243bc731443980aa01cc89486ab0986149c3788e6321de07fc0d2d305223239820c7c101083639ca003c287122e00bc07d8007034a10e40c786d108363a7a368c05509d607ec1e18519246d063e02a80fb005e1b443ca8f5d00963bfc0f6818f24921bba3cac0fb077a177a368c4eb03f60f0c28c9158887300bc20a8f7903f610e4355841b20b23a6a21cc4eb0902050423b846f08fa050c86e86f1031e3bf487f8f5507de0f241cf41a5800e0a1c48b802f034a10e41f693171f1e3dd402581fb075e15ee92386ef05ca107c82c8e9c88730694240846f081a001c07d822b050e0c1c18c823f14fe043421c822b19ba0f2c20f8f788a5307b492386ef05ca48ea0d2c48108de1034003822b122e0c1c18c823f034a14a41e08cdc8a533e3c1e18cdc834b015407d83ed262e3e3c02581fb24860eba003c0fb050e245c01781a509ee07b490986ef05ca1b442bd81ed09ee484c37782e50dda1adc07d822b005e01bc003804f013e0fb429446d18b8e0a1a2bdc05500dd14a674e8439883e3dd20d2c2870456245c1838319047e05040a181a50a5243fc0cc863308de12042078307027a197c3688cb9165633bc67485f5024a3b320d2c1a5050e14a41438307063208fc240814108de050c87f840f087215ea368c5c7262d15ee1158f131e7207849804439845607dc2bd41a584560a1c1838319047e12040a0846f028606940fb84390a5243fc207857b987217141f78f6e8a5317147864439834a0a1c07d822b122e07fc21c81f701f64c2c356841b083e1d8c1d78efb07da0f0421b41a5834a07fc77941a5850e14a407d822b122e0c1c18c823f039e15ec2d381a48bbf0fbc870457ba1de10e62e38307063208fc240846f081a04341d783ed14fd069600c8307062a14140d2913d0bf60ae2143c4390da207dc7338f4b08de120448b847708fa1e5418c830f050e099421c86d103da07ec0fb87c7081e09a4017801700320c1c11f80fb0bbe1eb41f7857a8f5b08ac06d8a7e8bbf177c7ae84f523660fbc1de87418f5a1d041cf45df8a3e0e14115855b0a5e3bcc79c850509ea46cc1f784e70f4e24542ef868e8f8f012c77946d18872245c36883930d6a) (ReplayFast.packedGroup 6 0x48e471841478756030c2408477084a04dc1288e490756386c17883b31c3601c40098319060e0c5426d83a9047e39147118e4d045647fc71482bd0872237209bc07105e2386c0348e25026e07140268149028d0ece71a85c30b8e3914720857b0bbd055e10e86f882930c6418792ca828f0e1403d813f1c46044401c80d10d761af41fd8749099a1fcc4068131076504de1d580c3090211dc212842f00e238941c28e1b00f63864178804d1c46044401c91c5026e04f409f817b02fa212c4a78897028e052425484b902ae1c7e30a878480d30eac061806900e11be611392b71c510bc617880f101ea386a178c0ed00e20bc470d8e5900ca018c7378e631cbe0784733877b0df21bec38f82e51cce013409e813f02e60ddc72e924f00660a9c03a8e81077a0ea473642f181f6387c07d807100c638b40328e391c4a03fc71e80ed027a04fc76681731c4638c41bb811103be0b1c3bd87990df2394438f82f1054e189c7264ecb8836392275bc9ab04fe244a739c059222935be1c6842296eb39d41138efe873b0e7473649d39d3e093479148df9dde093474747c7890211dc2df84288f5b19e432c47958b6609921cec2271ded063618c830f028604fc075841f04c9027e03986ab21ba46541cf40718f8e001c04f818d00e2120423b85bf084501c62408141027a11bc0a18e751c823e3c7bc80310f2a0f041c2805511be01c41138eff21fe10247ae8b7513a6023c761918f21ba0fec08e839c80e339d47208f8f1ef21e5446f8055078200c42408141027a11bc0a187ad1dfe05fc87f84091eba2dd466e89d5005a067c7618d6f024a01c439e839c8f5b01541e080310f59237e02a83c1006205040a183eb1eba43fc77f87ad83da465492b418da0ae0632385c30f062a14968ce82e085cf172c78642438b9639520c6c7c70632050418781430f5a063470d8e3d1c5a03fc29288df04ca3924127852105ce43fc714803b044e0a1438587090de21ec4121911885cf38b471e8e1b09020c3c2378315081238d41f5919d1ca20b9c71282cf1a3114960c68e2d03be38c20c6c18d03c207dc789418d8f8e1e543d68007031a398c02985251ce63afc03986a90e6e1abc2df8e7c9ce714940c68e6300a61f1c3ca8141028643fc46f89151cfa244603991390d5d14960c68e630f8e39cc3ca814102860f1c73690ff11be24543798e7c831b1f1c3ca87ad0282050c018818d122243fc2928eef1d6e3b5402881910c663cba292c7c70f2a1eb446f803100a63b2c8ce806f1f7e3b9c3548525059e473246fc8df0f593b2e01887c70f2a1bca488c0310f8e1e5446f89110de63c7c1e38f168de7014c37986ae92233e5c1e38f6491bf16fc00346ad82fe00b20c6c7c70f2a1eb4003818d0b7e00c446f805300e61aa435687370ec61abc7cb92191ec9237e78f8f1707d6489c03b418d8f8e1e543d6800706320504183814321fe08e42df818d00a6237a0c6c18d11bf172c79a418d806201cc35687630d521cdc35586f10286050487f813d02f21abc7838227031a24445948ecb02360fec04884371f2d1eb63e3809f0632050418381431cea39047c78f2301f607847698fa711be3d7487f82391dfe081411387ad14bd237e7698fa700a6078407d803107d60f1c03986ab0d52437439b839f09861e0446f4ed380a6078407d80310282050c12786af0dee1bec38682e5050a01cc11383c71dfe43fc7ae4e61882e3a7a3e3c09f1da639043e383191cc20c3c20b82691dba39d474f807b1f4e094402780fb0062034435e86ad20b13b760ea81e1242e3c8a3e3c09f1da639d473080070f8e3e9c7bc851f1c8203ec0188f5d077a3b72770c1f71e853b7602a91269da717340034ebf806200dc7364e8d890211dc2164e858f2206ca730c5c3000d245601a80311cc1152e1de854a91bf107c74f454b882a3de204fc0070a96170c04f46b3882a15ec1e483c30da115ee71c83bb1c69027e2a5809f0af638f41df91871c7115ee0a18141013e1c3c87f854b03f60f2c1e18e73202a0ebc2bd8f748a97027c0a081430a961acc87f870f8e1e0f241e58f588e1f38f41e28e348d67152c04f853f0d66386c7248e291c7a089c0f79247077e03fc3768e390e1a0a14122824f1c5a14ec10581ce8d6707ec1e587951ce640541d792471dc21bba2a5c09f000e152c35983c907861c3c3e38e6c8e1f1ad438787c71ec923761548c328e1f105c0fd87c71dee1c3c74b47c78a120ff41d2470f844e491c387917c8d6b07ec240847708de11f477e8f8109e2491c28a86f10f3e150a359c0070b9e39522a5c09f06320504187814321fe152c70d8e491c6a0eec71c84171c3e09a407882510d6607540f192171c591ace0a1814102fe0e34016813d087e10ec5308a311526065404e8a748a97050c0a090ff03f60f241e18e6d1eca3d5407d8515082e3a5c03d804f222a494478b4529809e0144746409f8a9607ec00386b30f2a1ad40188529013e4c4c0fd848108ee11bc23e8efd24aa014476e46b79eaa3b6477b409f80621e540fd8141028643fc04f85e5a6263d5204fc031013e3dd428c924a813f027c27c4529800e152c35986b503f614fc18c83070a52179411c8031027a48ec7598ed304161aa4028811111be237461b8b15011e1a322f2c6b3000e152c35a85e50f2a07ec0a0814321fe)) (q (ReplayFast.packedGroup 6 0x47fc98243ad870a01341d683fb099a44a21d6c12d0759111600381dd00ce3df41c28ee500c63a8c722828701fa3d8402680691f2604fc1ff8e79006203bc813807b14a6206453486ab037e0fec0958ab083bb391407e8f61000e01a47c984451d46042403283ff1dca39e401881dc888b3b9406186f8850f111472241b183aa0c64183823f03da482478140fd9c8a111400381b11c8a00dc0318ea301ea019c7be80fd009a01a47c980730d52446c8b38fb1050e14649884287800e06c40338f7d00c63a8c07e92291c8906c607e80071c8a00dc0d88ee503bb3c9c7228f7d03c201348d58f4683633c9c72281e1006e03f4003804d00d23e4c18c830f00ca3a8c1318ee5049a03d40398a910d52042c067807b1cf103f672283bd006e3df40038ee50042004c3be8f2700ca3a8c0268f4703c209341639059227206c2003c00700d23e4c08580fd1f4601a47c983ff1ec213bc1438f7d082a3ec40ee802f008e391478183c903ea1c341cf83e30ddd1c360348f9307fe3d8486e879f0e89077607e8fa300d23e4c1438f7d082a3ec428a838d07fe3d842778141027a050c05b877d005a105c10e8f2702fe3a8c781805904ae010c0ee874887ff01241ff914c850f03f47d180691f261bbc1ff8f61077601a47c986ef07fe3d841f180fd1f4639142778519006e0a1c1cf46ef86320c1c09e814301720054023823a850f015439d911b244103f672280691f26001c9168f61027e00dc07e82871e4e014c0f086ef1efa0ef4293865d174e44a43a680ed0dfa06cc12280c922ae3a8a377cf2703c201a47c9831902820c1c187831502860e3420b84151d463ec4136825711a200b402386331e063b1c7da82bd05523112143c0fd00d23e4c18c830f0a5e073c87880fd030201a47c98007245a3d847be83bd0216111418c8141060e04f40a188e1005a011c11d843b002903f60348f93000e48b47b0803703aa3b1c07e8f0309fa3d1c90886e90dde446c17290591d46105c20d8f7d1f62015491140fd83aa01a47c9922d1ec200dc0a0814302fe011c0ff802d1e4e0e340298f7d077a4602034c70d1d46391402780f701fa3c0c01a81ed0f3201cc3558f470de248947da80691efa44a42918fb90c4e3eea034c0fd1e0639140f6870d1d461e640348e7906320a1c024838b061e1df4793826304020934625479980d239e4143804907961dfe7d1850322011df60a081430302019c016428781fa3c0c7b084fd050e03b472283c70efa3b1c92d8f468efb03f40f68f02850f10bc07e80691cf20c64183823b050d1dee27e8043226e44623a4ce8522311c3607e80691cf210bc18c830704760414143c481027a11bc0a18015016e012420340fd80d239e42178481028211bc0a1817f008e03f479382870e1a43fc0168f61080e0e348a68f7d01da391401b91828e1b391407e8f270e1a3df4143810103c24612389c0c308491c36032828701fa3b9475186f99e4e0c64187831504c63d1c16e824d058e345a143c0fd1e4e01a473c80470df2013472283c107960f1c7be8fa31ec23b9403283a91d463b1c07b80330e1a075414390511e8d1c362828307062a0ae40d446f980d239e4023817f0282050c87f802d071a3d841dc8f7c81fb10bc240847701fa018c37c468d83fa01da07ec0691cf2011c0bf842f0902050423b8143005a0e3421280691cf2050c023842f08de12040a090ff080e04148a64069811a1a34751870d1c8a03f43468ea3085e02340038053035a0194034470d9e4e018c038468d9c8a030c2178481011a11dc34680710df3019c212468d9e4e0784046868d085e1204237840d07960f1c7d18f610a060e9c00980068d1b01ec079804f1e4e3b9401890270d520934067c1790d721cdc0d981b1019e132c095868c8def12bc0ad45418e1e41247ac44f98a82432c27c46bd89320cd432946bb83c23cd22efd0a306f514c60339216831f1704183813d061e04fc7434147890211dc21440699e4e3b947be8f471f26149c1e087ca80770bc4038804d00260c641838e1b0076387c03180690a6208fc722822b031e38b418c830f1c920994127814703aa04da298c24300d110e62408477076716fc0abc5cd084504de12791b10d5d01a6038803b1c3e019471c80631c5a149c7128e1b05e2007c72081e300d2093c72481371c7a0efc3be91a91ca238d429881570aca1dfc72684ed23a1055e038803b1c3e390409b8e3d00c638b40f18e1b09020c64183846f047e3914206822b07da082461c413780e200ec70f80631c5a0bc470d8069049e3b2a034ce1f00c6390410480631c5a078c02680651c72149c0d986f70e1a01a4722801302ae0a1201dc071007638e4033830f01860c641318e2d049a04dc7128e2d061e0c5471882dd03be0b1c6234149a12a04a20a3d209262a30c209bc071007638e40338e2d049a0c3c061831904c6386c1788307026e051c11f8e45045629d408685d11ca9051e09b80c3090211dc2df85cd085104de0ea8071007638e40338e2d1c3601ec178804d1c82146c88a406984560a1201dc0c3090211dc1d58425028e01a409b82511c920e1470d807b05e201c40098319060e0c5401d81ff1c82052428884db075208fc15c81aa82930eac71a857b0bbe1c4c722403b80e2389470d804d1c52388c01d822702ee0754088868d0dd2) (q (ReplayFast.packedGroup 6 0xc40d88007027a050c1c9818f07fa004c026806503ba100420a8069017e03b410e823500e61dec46f828683bb077478f43fd831e081405283fd088b105478f80530362105420f81dd9d3a03d40ee43fd831e13bc1c98205014a00c40d883ff24be0ff4027828701ea01ca143c6a905ca1cdc3d18717050d0ff674883fd080b014c3e443ff818606341fe80ed020e145478f80530a81063e10280a50062063c22280ed071a1df402381b1000e04f407a84050f3e1e8c86e86f105ca0ffc03a80150a52087420b8739075d111620f841501ea3a72202c74507fb120423b846f08fa241487d43a79dee13c47b2851524610816080818f836248bc0d88548828f13bc28d8544814b00c40038147014a00bc01b80350066063c2028eba831f04f40a180bf046a3aca052c1b1000e04f40a180a5040a0e9c07680b900d202dc1ff821d046a1d0c0c783ae874f081405283fd074d0ffe1f1824307390e9e0d88007027a050c7ba840100d2041c05f8e9b043a08d40278efb00e61bac39c4205814a06c408082050d5601cc0268055009e0ffc0828e9a840b04040d88007090204f423b846f08fa050c86e86f1074e081488b83e3017e087411a873907fa3bf21d3c0070a1210141d3420583621792052c0070362004c0248047014a08141f180a7088a43741218f55073a3bdc0808ed8814b011c00981b1090211dc237847d043a029422286f10e723bf41fe80f502023a3c20d83ae888b0ffc355874700e603d4080901d1d36106c7ba43ff828604fc02a8053009e3c6c74d826101d508160238049027a005407681b10d6e06c427783fd1d7a3bec92d8f3c831f1a6c39c41478062051c07681b1000e04f4080818f00aa14641028f97080201a400a802f008e0874783822d0e71081628c81b1000e04f4102839d229a00540178049008e087477b84f121f9081628c8055036245ec3a2418f8362001c09e8f811eea100403483ff002a00bc0238f55043a3bec3a290f90e71051e01881b1028e060410283fd1f0214540c7922f0e89063e0d880070282050c7aa838b009200b40c7804d24810ff60d89312875b08d41d7439d880210147ac42058302001c0a08143005e000c01b803500660e740c791a5040a018c016838b1d75063e240813d08ee11bc23e81431dfa063c7aa439d827a050c7b2818f1e0d081609e81431d2e3a3c0c7c405046a02fa0a3c1470a3600c40d8818f1f020814173c02f225108160c780530362001c09e8143122e100403480bf020e08d47538f07006a07763c58072831f146c02981b1225d051e01881b1000e3c6c76c8eef0123082407e40318362001c03882f100260134048814700c60b9c0c781dd1cc63c6c7958031243e01cc78f82e50f46136c14341dd836201c40a3806305ce001c048818f03ba081401880331cb90816038804d05e206c403986a90e6e1c5c1278071009a146c1788ee70f963d2a0eec071009a0bc473a8f231f4e00c4488418f80e2004c10281dd031e3de20eec3c303b90b9e00385c100e2051c0318091009a0bc47c482e7006239d472f8e63078614643e58e6685cf0bc40388091028e018c00385c11f12004c173818f23063c8a0eec3cb1eea0f240ee8f5485cf14641e182f1036244a2121c4ef073d08160388013040a0f0c0c7c18f07823e3a102cf791cde0f2c7ba85c30d69063e1e183bd09b63d720a3c0911d1a02448f085c3000d0246038800700ca0244086818f028d024603880670122081418780650632098c02680130362001c20a84db04863c8c7778e6305ce3c5a121c071009a090c7d38f071cfa3d94173c3c924a9090e48a913f00e2013417886af0df60b94039824304ae30c41ce83c916e90246038806704120242143cf231e561d1478b42439d3e0f2474b41dd87fa1dd2048c07100ca019c17881b10122274c92f81dd00ca10540868a6883bb497c1e584151e3e093474e4091861e01c4032831900ce098c02682f1027a04fc5308b9f161e043421e842f0eea31346298ebf092e12a425c87870daa12a424b8a6100de1aa40b886b918920c9c1a8814d25ba024406841b1800e07740d881d50076390407e81ef1c5107760d881fb1dc106c631685cb0362075407e803b03ba14bc35d41dd8362075407e807100264824010817f09fe0c5423e86330bd64a7207ec04701f906c612181ed05cd002e00581348323018c21240fd8a1608d40d340cf824a21fa034c4012299001e003801301fa3d840ee80691d4601947be8e4507861dfa034cee501fa3d84003801300d23e4c0678e45006a00c47818e790a221e32067c0fd1ec201a47c980cf01da0ffc17840cf836207540c88f2701fa3d84003804d002601a47c98e45050e39e403d824d019e46e2143d22d0f1a144410241b19c8a03f47b080691f2606c407680ef07fe39e20d8c0c303223c9c07e8f61000e004c0348f9306320c1c187826303c20934530810b047e47fc9828c308323077407e8f61000e013400980691f260c1c18a806300ce3a8c7be8e4507863e8c9168503075239e41d38ec71f6a00c407781911e8e0ae422081b1054e298a0c8c1ff03223c0a0eec0fd1ec2001c00980691f260c64183813f050e39140ee806300ce3a8c7be8ee5088a03b4085823f1cf200c4813807b0d561aa488d84cd03760eb45e78bbb04e205c45fd44cd986e) (ReplayFast.packedGroup 6 0x398618f90bd042e139a6b7c38f1add397e644820516353976140827918a53966044821a8c4318842734e55a40e08f2728c67f21c9393610b83dc9c930d348544e458d4a0dea720c27f197938f6256815a9c6b0a0462f4e318daa0812716c345016a08fa714c5b10ba938960c984450569388e09884ad02b1387e0de82029c37066c1054e1989324b526acc28104f209fc64e8d531a02064c109909a9a2f139c62681c705bd313630c861f09cd30e62d285ab09cd2dd614791f49563064c1054a53867e06844e9c2130475245e2d385ad09cd24561dc91ea922318f48884905877e458246fc519242923761e291a890330f14896480d8a2a474a3f9c05524411f3624d92ee8f970d0415c47c7867e49f23ccc1ef247d1e4603391fc8f1b014c919470182fa1c02146c17d051908460bd82108d2f05ec34b46ff82f61bfa34ec17b0d390f661c383d88e4b0e1c3924711870e1c4239cc3310e711c2e257870a8da30d643684481868612021fec33507f90ece25883b28f17127c958478189224a621d0c04107411dfe0f191928763017c1d8469b89661a6a0c6c50b03191df602591fe8ef7127c966474980ce415a3a3c04b228d16e61b885b9037a432239cc49725f51c5e25787cf21421f6c387c15b0e1b09441f0470b86be19a237cd0a524f6429a379c1b922b51b4625592648d77186430f85888d6f124c96a46b5895e42843ed86b382b20b2c3344205892e081234dc36f01d2057a2f3c4a7097516de2db84e70c860a4c85645e5852210e22dbc1bd0b5a43222cbc2bb056a179c14884e70b5a10e22bdc4a50fa5152e2d8867f0179117622e81588a830c0411d414980f600e40a445298976147e887866889fb0da493044db896a0dcc33944cd86d60b72240c6010cad11f62d780bc888b0c4c1818193047510e61328269010a49e2200c33f24d60ada1ffc33f032649ac93e43fd893205321d9c5b70c3619ba1d6c30d06020e9e2c8823e873b0534173c6dd0fb2194a16dc49d02a50a1e2cb81f284c31a9c0ad422d887644c2102c097029907761b885b10ce106d630d82da83630dcc25a80bd0ce616a416d418f86e647020c6c047046a06aa085c5070ab9027e01a84f10f990246029871680d305040a182868077414c0d9402f858e06d2003c02f012200ec082802f000e02440348e41040a1f1a034c02f012200ec003919f00d2042c387409180d200bc01d8007233e027c0488e41031e1c3a048c03b0122004c82a4069805e00ec04f8007060e0c540d88e411c4a08b40328105233a063472881dd1c621c2c7148e23056a01a2116c03b031e1f1a0d8c02f000e00ec8cf8e35013e0e340d8822d0efa09847168105225a387a116c013045a1e7c3a291871c910986017803b0122001a0c7c307027a0c3c09f818e813f00bc0038307027a0c3c09f803b013e063e08590f502e5027e017809f000e00ec8cf857b1c6a13bc71c85190362120423b8e3d242a1e7488d8423084a1974082818f1c5908b637880471c4638a401f8e30813f027c0178e40840b042c01d40a5820a02da04fc439000d024609e8143016e00c62c880b8805f001c2408477005e0ecc0178007090211dc018807100ca16fc04f842880630e34018877d014a019404840a5800e00bc2df848108ee10a40038031014907760ff80fc831f050c09f826100c603aa0abc0212291027e00385cd005d00c6003802f0062027c240847702ad027e00385bf005d0246082818c80d30a8c1658d588063004c82a802f8362001c0188091233e027c1e183cb07921c3c1ce8f5500d2004c01786b31eca105c74b80f50de6415c78b4069871a06c4003813d02861df403480bf1e2e041c10e82350a363a5c77b8781006a1e4439c409f812200c4003919f03623d741e38f8f013e02960858068813f0f1c7c783bd1ef200dc00983a70a963e9c37990571e4502460d88319061e050c09f80a5013e3c8c0c78f790122004c0ee80ed020203d47c78e9f0836099407541dd8a4e0b9a048c0a5013e3c8c0298031000e08140488efe831f029404f8f2300a600c40c78f5d006e06c4003813d028608b4009806503ba081474f80731dfe1aac354823521ba1cdc05f91c907c6471a116c38d014a00c40a08143045a3bfc143c17f008e00b2116c031014a06c40c78f5d074e13f41438ec2813f0294018809f045a0e9e08080f51cc23e3a116c0a50062063c7ae809f071a1df40238eff09fa0e9c761409f831e3d7401b81b1000e04f40a18f7900aa08b477f8235008e02fc0ee83e3013d08b602a818f1eba00dc0d88007027a13f476183ad01da040407a8f8f1d3e100420d80151f4e087428f822d22310eb627e83a783620a1e92d8f42840b063c7ae84fd006e06c4003813d02860774039877b0d56087486e9235017d0776076810100d23e3a0c7d19f000d02960188007027a050c10280a5005e00dc01a8033073a3aec05f83fd0759029610280a50062063c0ee8445071a0eac3be80490da23d620eec031014a08140c7838d036207743be8049008e3d641d380f5082e3a5a0eec031014a08140c781dd0362001c0a08143050e43fc1fe83af1f2e3c7c2788404850f3c5c1ff80531d2e03d4143807287fb14249154287a4be0a1a0eec007073a06c4009804d00ce01948a681dd01da136c0398f170f163a5a0c7c205014a))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc94f5115a51e414c87c8e6ca22738cc0fc8e42a223119c235842ca21317442e28426a1ff11fc21650fd8a9e139a87dc0c122ae08fa87cc33f214543de7a98faf03fa395a87ac59b084d43ae1c884829ec312b41af86d102623d82870c1311ba14366259879702bd3fb68318fed03e2411282cc28f0c3a0b7a79ac0af20b13a3619a8f348ddf07140e382f10c86191452984e685e303b48578ebd0286001c178802d0ada02cc37745b78b6e414c6eb833f1d1a432e1b190a38d160dfa828c21304c64324061859b20a21bda84fc0c325913a3664d82771aa1169e52985a70b5a3a3448b50958d060dfa2dbd0531bae1a2c2db4e8d8c863a3282cc33f01423a5c15a4f47a50e0b5a2dbc19320a6375c19f8f4706fd160652985810b6d414e1bb807ca0a3427c1f0504984263ec2813c36f2159294e2c58a529f630dbc7d85015815e08e27dfc5af1e2d3eee1b68f1a9f4f12541f686529f2702d424e913086e70dcc795c67f1e3512d61478f2b215e190c7c9418f896a0dcc0c741af835e36c2058c3290ca101f60588f8f00f93d763008f5c9f4706f42a782089f2f2f0c7318cac9ebb0d0c7cb40b180fa02c47d1827f1d0239bc5988fa71f6a33b410286d30fb63d746658fb9851e1bca7dac3430d0a248a7d8c5b321d53e9e193832516613e8e7c0807c9f3b46347314f998b1e11127c9c28f215e0da43228d169e270a0464d407d80fa3c4c03e82811dfa326a781c6090b3619b2058c0b11e063bec7c98f4a9f2f127c15d8153046a197a7c9cf031f031a147c04f0380fa02c470a90e500fa19fc70a40b181623c0c7c7c6011f131a143bd4f818b1e12027bec60303360aea781c07d1e0506c62c8823c817b02f42d181b09ef308641ef4f7582c230aa7b7d0b10d213d9630486769e8718243494f1b8b5e3c6a789c27f19fd3c0e13c8d509df719ec872495189624b5a491c58d03e502c60588e808c9f0c9c10240b180fa03b419f80b102e609e46a9895112aa354405e858f0cae168c2d492f2835f326c0d78d50816301f413c8d530cf6354203ec07d1e063d947b78f4300fa3c0c77d81610ab209fc2d98329124e248c6658bc31d3602c467684950ca217b43e582bb06160c4c14881990f4a09a2058c5b30682127421d8153237a02c42b685e51e26193a7b7cf0300fa39447a545e586160c4c2f24f4380fa3c0c7a18f65851e1bcc7374f61a13e05627acd2630e153d0e076817300fa3d0c13f8ccb1eb21b4c3ed8f5d8da233e27accf0300fa09fc5988329040a33b476cc4b30b663b627a1c07d1e863d2e13f8d009e873c0c076854b02e53bfe2ac85d49df701f47374ed981d24b5a6acc1851d2d287e10983710b62077473a85392191165e2d880bc80fb287c19f8f0301da0a0403e813d0b2e0a3c1b490af0f960ad432186450a1e05fc0c988ef09ce245c0e390c88b2f0d4c109833f065235640c990b31dfe0aec11d82b5015e1f3c3ec85070b02061418586a50b2e0dec4cf86b502c222fa6acc33f05b60ca46368c89092a05845d68e9b0ca235642f6830b0f953a6e1a98efa9ab30cfc16d8c89092a23ac32986510ada17b452987cb062e0a4c74d407d86a60ca403e828f0de60da41098b1b1ab21f7c370869b175a1ace1f090f70ded01f61a98213067e0ca403e8193216608ec046856d0b2216042c580071d3a194c3e787d70fb21a8c35283fd1db20dec43f887b0d6a16dc1b78b0680fb0d4c1228329163631b403e8d5906f61f7c370869b175a12bc3594e9b9dfe23bc7a189170ada3a6a79ec69b02e5356685286d509320ff4329808d0ada482a50fcf03067e3cf409e8e51143e288c1408d59193a16042c581930b6e3d1e18582b49e87194c77f849519113cf61948f3d173212646ac856d0b22194c70087d70d46081279ece511e053cd685286d5067e126437c83fd0ca60c4c9364f2f8c8a085c18f4f2b867e068430182b69cc712bc7314f278b36175a791c30b06020ae277dc7cf0fb21a5e35a8e4480fb126419f821d0e623bec36a90a507fa0814853865300fa13cc34b4eff867e064c77f42db816a0b6a78fc1a10c060aea78dc4b10cb53c5e33f91089e073c0c7404f138bda1f2a786ccad1c322d123cbc0e50f2d3c1e0c9856d0bda1002781cefd1cb93bfe15a82bb088a17b42b6864e9dfb156455847af8932194a34bc55f0d2e1ebc2bc4efb8e621cbc31d81390df20a2430a4ef786b6056a779d0a50ca51e9607387a49d7b050414890ac81c7038c75e4ee7833e0aea772c0c906b638f2770c2771a513b7686390a69db32d841028d9e9dab2d141028d3c9da7067c8a74ecda2ae004c8aa4ecb8df21b8274dca531d353b1e22591988f2f037c016418f8f2e018c0c74ec3811a0ff275fc4b10ce53af606e802c9d770e3c98f4eb39cea0c4c18282b89d4f0a4c2f54ea39246249c2734e9f852617ec8894e9d892a12645c243df87be15aa74dc213067e4324134920b0476060404280630dde064c0cf9205215a137474bc29100593a464cf82ed11dd3a3e09e81729d1b0cfc85690bd0526139a743ccd704e634a2173c33309320b9c70c462384fa31da310c6230c4139d61328e7504d13a161a8834d17e93a0613c8e7d84fe32b273cc04722b939d603181d09cdf0a0413f8c3e9cdb34a413b8c769ccf0a4c18f4e638192056a376c7ab0dd9) (ReplayFast.packedGroup 6 0x14b629684e6845b126c2c6822c8093126c2c683db009147f633d847ca13f438484f8305207d47d61b481b923ea1b943f1870b07c218242cd92bea3eb438406191ea8de7099418986f2a3d716cc96751e185d236ca855c3352155096e14a86f28113096c04442ab8da61b5c30a87150555087e10f8614a2a70d6430891530da1476630a820d1f6147462f68636a39b071413151c9a1421f6c7ac83130d65471e10990c50fbe1b8435945a786be1b4c85085a69cbf15b420546f78b66397a2d3d09f0ded157e2af85a6a3830cb42498125029546ee36a91b98e6246c61a6837aa18b0cd424c86d5214a4312359c35f0d65388e1ab8e22a18b0ff48628652a32b1b540a55029855240a2025c04b240542ae36a90a521560a9c85342d5826212b416a928702b1436e0c4904ca1a343446ae82ef1b19434617582ed1ad140fe1b1837e855f43441574f0d89320cd478683fc9f4708fc11d8047241d3cf6012801701713b2e81f8ecb03de07b47f94ecb83d640fa2f2c04705690afe33d859684bf245c2f2407d80fa1a1415f407d84be3cf48ca807d137e270c15f8ecb04d61dec2fe8fa325e93cf676580ed232a3cf212fc25f232a436a8d2c0fd057546160138019016d1ad61ac86b50da545ee257835f02b144de1af86b4a1c30d7c37b45b781d216da86dce6f0c46335a74fc59b0186099a301d0db04cd0afe8d882bf1d96097c03e8cd704fa3ee463b42bfa362461474f91bb23624694765807d02c2270c87085b10c060c4c1328185057e44da301cecb1b1a300c1ab825f19ae16c433f860309464af2870d1b100fa469412f8cd71d3e0a44189818523763b2c6ec85b31b1a0584601835713860d0487086e1214a4abc6e1849d231e10e40a951478a9a451a301c29306260a240c285ed02760ccc4e1863b0c06372c48b849104d2030c0ad86e1214a1c0c11186549d3f46c48c291a5236246ec8dc8341027a190485e8ecb226a19fc74f807d0f96270c8bd51b9a36246940b0825f00fa36346018dd906ae46e28ddd1b1234a3b2c185834b06de0dc403e8c0300fa375c12f8dd92373335c19987cb0bda372c24890e125021b82870c4af1b1a43840ac51b58306060413251b182de46928d5c3e106be12bc93741a7856a460c0d347a5868204f47338265037a139a15fc7cb06260a4413482bf0f4946a60de82669a2f184433645fb851e180c2fd8d16a26b191489a4ee18fb63b8431e8357027642843ed86f7233a030c30a820d04d14696076919502e601f45b7825f00fa335c6eb8e190dba1f6476592af1db2370a8cec359095e1c2c1668158a3370c4c15c5195866e432c7654e678c86399a3d6c047057514d613482630a6a07422b4c3430c021eb2044c0890ad1464e30086790ef5463e24e834125bd45f636a92d48ee71dcc22c4ecb9d9645f28c2c07d1bad279e4f389eb0059458e21d91629eb31f6c7ac5183856a143c15c4e878eb61da41f9846308993a067408e869d9705bc765515d8dca0bfa829c49b0b1a197a765d0531d950126898840700924572765c25f1d963a1a8c0c27319ad187630e82e09d973b2c345833706fe0c2c15c4ecb9d9645f612f917d04e6097c03e8cd6a2fb3a0469451298c0617ec61c50958a62109a765c60102d20cdc7658edd86ce4252765cedd066e428c8be8337061609cc7654f978ab21772765c25f19fe34045988ecb1f2d3b762f6825f1db93c3636e91289dbb35445a28edd1e1945f61ad835d1859459e1b39166a2f7180c27381b50b5219c28b3c6831e354586369835d2142398a8acc193057545262c789d2a28f14e431b513fa16e0dea736c44308bb12b422e42b386260acc11d4e5d9cba39b289dc15721d944be934837ea22b0cfc0cf9014a1f30d8c7cec68906fd0e9e33e837e85e31a242c785d484bf3e04178830b067e4a4417883a706c60dbc076817305e20e9c7ce825f20a60d8c186830b067e3a3c3e582b50342370c63b8dbd0eea01b46de8c77137e270c2fd86ef1b9614bc1ca8fef03f23ff282ec33504093e761d3905305e20d8c1b780ed02e63a3c6e1833f06160ad43ba8f9c9fcb07dc0fd81e120b93e766e58c771b7a01b41ca8fef03be3f92770c59b07c116de2d98266874f0bc4185833f2522414c17883a706ce31dc82982f1074e0d9c77043a785e20c2c19f929120a60e9c7364581866a42aa1d3c2f106160cfc94882f10b6e0cfc1b083650b020d2c18683a68b03347c13b8c6c874f05bc1d38277175a32747ce8580874f354c5eb83a7095e1b4c85081590262352a76ac5911cbf10ec2ec46ff8bf63a9a377d29f07be139a2d3c6ff0d290e9e5a2833507fa0e9c76a458196360cd41fe8e5f074f02341d342f1a25e414c87c89bf138644542d386410b0207141784581a22a084c87c9053225e169c4df89c30b0244da2d3d12f20a643e44df89c3222a1bbc87c9053227626fc4e1911501da169c88a905321f236346ec913b18060d7c257821304d2030c0ad86e50fc61b446e8513b8d364452747c33f05b5169e74785a6a273403c0f78fe08b03084c19f8193047615b40038580a26f16f433b85391ce944ce1dd9000a25f44542d990c8a0a30d7c828512d851e0b721cec33509320e72894c7d90ca900c60188238a24f1f3c3ed86d0a22b414c87c91151cda064c4df89c3067e0ad41058293088a)) (q (ReplayFast.packedGroup 6 0x19fc1ef842f087610642e785d108264a642508413082e106421780c302e64d445338f790c5e4c44104820b0336096412e87a50ff222a413f88948c5f4b2452382811bc11286074813f02c20574250862b0c6212fc87582e10f0a1e1c15c87db0daa0c84317933d26724d2439c8a790da22a0a317ccdd040a4bb46db43df8d0a1a2c33f83df07b618bc2e5856d173a001c1ed80c302e60d048c7849d2516054c04680850c6246943e5820906160c4c18b90eb00c61d2494e84a322ae3adc502c48b090e281275bc4bb0f0a1e24360930b1d6e4c0c805810307860f2483c530ba65a1acc3fc5303886a3ada5cec3db0966108c0748749260518be2eb8e790c5e0aea1efc3df0d0a4c2c0d2868b02e60d049a980e7068218c41db934f2699291e5ce8a46a6a73b340a992ff00ca0eda985c1a50966039431883b70576424c759c50b0b310f7e34585d70ab215342a9862f261605cc3e5830b06260a3c14983df1d6648ea73cc4fb264639e420551c381fa13ec8e1535189524b3425e87850f0e4b648528ddb19b64abc6e34ad395ba10c4569534f8f5a4552943c3411ab24a1a9a6d2ff02a54d2e2b68006a69328dc51dca2f04e228c251cca3914764ce425384bb0f0e1b5439c933c947729fc2188a7c947328ec2188a389b6f334413c8ca699bb337459382791641337613f827316752b4621a84331a5e33746db47d98e721b5436e87870fb212fc957843115a14d1e9578b46a5734ae48f2921ca68b12242438ad4a6872c7c8708af2a6830d7c98743a58eea0e9428682baa67f140428282b6a67b4c0456051518916121c6e642d786b2454416b533b96e6371c04b8acaa6732a2454e827115954cde2468489090e2e0299ac19904154cce62b92b117610ace19f82b2a663122424389e0a65f233413f88d8a65b297493e8acaa5ff119c97f4529894e14a27f4c63105753f967f28fe903c607e47f14fe99fca3fa40ef8ff2a65743ac15c53298936101a875c291062e0a4c875532786824c966ac82b8a6471274203531182fe4c42990cbfd263f2ee439c8afca63b122c2468b1c834b13540d2531b847a08ec10a83130bc94c5e5468e23152d2e1e245848d09122e1a6f0ca4904f64b22568cad108663782730c33f1cc14c4e245848d090e2e32988c18104013a5e36a873884670cfc119819f1d2d142628483a4a61b4bec96fd28125bd4c2e0748a5ea6130c9c192832916654c1e09892daa1d343a40ac52db89524b6c0ac530599862abc9758b5a94cf4b7453353038412297a66ec27119b904660168291023144b6031912c973b09fc5ce5301952609c453f4f358916122460d4a65891602c2356ca651c4629b2118c0a1068208c418582b502321ab2118c0a1068204f485e929d04623cd295ec2731a4d4a761a0813d24df42f474bce97063d30c66528d2b08c2348a533cbb9257a2f32043c341041608240cc90e3085a11ac043815294bf297c94e926f14cd297e6188a5ea5ff11ac21152fda5de4bee987927d06b60d5c68a52efa5f64bbc13c8281173d4bee5258a5104ea291a977cbcd04ee2e9296fcba5179a09bc5dc52dda5ba2ecc13c8a48a5bb09c413f8a4aa59b12a41a88260a5932e945dc827d14a14af61398a50a56f2e7c1768bcaa5630d6c9874c359162225495788c494cf299c61a4d2f886a10cc697529d951e312413e8ca494cf09bc1398a66a533122c24484871be94a3e2198dc098cb319463a8ba5095a0d5c96e528782a600b42348118a5034a045cf827117394a0613a827b176549f6254835125b929860f0813694bf297c53a827b14c130c613f8279050230c293dc4a508b149e665283331a55297e138827514bd49be13b826f14f548de2a89268a31b47042dad18d1c4507ce1d984b103e6160c2da51d986a60d4461641f383e647641808672855704e409282ab2381068e0d1840a8b77071c2dd82668f5f0cd436a90a507fa1ebc0469236a187430c329526d838a0b8a934c1c104113afe1b38ebe8dd701d43759118a47748ec93484e6a43306e426284fca1a343446368c5f05d231da80ad2191afd008e0ca9014803b008c00e80eaa4d3055c01380eaa4cb1654931c5ff0cad498614582d586ae0b5292fc13902762c1a8a9c13122a549761a282da9a2f0d6468b4e6386ba398a157c5ed055d47261b491c8a4b70cf492bc3611f39495614582aea4a30ca4329524f848e0b423e8c5370fa116de0dc85b6a49711ec08c5249841e0cac3814e2d8b2238b2923c32f0ca943060e082e28e67030c8604287868e0a1a169c28b069a46c439982d2a487166c9145241868e0c7a91fc197040543f62aa90fca47b156410442af865a0abc8e0523b804a007c075523986720dfa91bc56d047948d61aa86db85161b6a919c2e9236148c62c78fa30cad471e1b18339238d48b60dc836920a146fe23391bea45306e41b490c8a44f1f9433546b3a1421f6c3594d178956345a911c56d0bda1952910c59b1da9487e2ee841b0ba948661748db0a42f470486387808fcb0cd43f25215832a082a909d0c720b91f963ef87e51c8b42ac722521182fe060410142af824a0aba901c58d088d47fe1a683531b6547662c981b48e0b476436942ad855a1c128f8c38b071e46143e645938936164a860c6090b3643022c9c5930bfe111a0f9c49b03e619642c1859323e1) (ReplayFast.packedGroup 6 0x15442ab441d86b234521bac32714710b6e16d89632562232a16dc1a506be073e1ae889a839b0d3c38b41a5894e3b3425d40d38666194205fc3310299006e06985c5003602fc10491f70c6218ac06fc28f05720c0417040bf8036034c8778421083e107404380d9018616cc2e285c1087e19fc7f2868b0d0a1ab405f816d263a12ec99987850f0e428496c934307222eba05fc0d90d5a030c05f80df011a02ac98e84bb26661e143c390a125b21b549a18a471749037e205877d1fd102fe061816d1da5006e06985a50b8a1704043843f021a05c40b681670d0a18c43158fe90f5a4c4c27d801b247a2ac470d87490fba45ac8ea8ea7039a02fa00dc087087e19fc35684bb0f0e1b543c287db214204343d6808d0b5616cc2e285c10b36069406f801b23aa1f742988fe505c64b7c1f08c711c4632620d2c021039e3f9447b83fd1089006e05f801b039e3f9496f84a909761e143c387db0daa0f846468b1f0e72310a0ccd2af164d046619882da81a7021c21f81190f2206942ac9211247a175c2bf926b0186036406d80d501a6396421f85590bae15b400392a703320f6c342868b0cfe18c43a484fb0d5a234c21191f902da11c4046931306ea0a3c91b86ff09761e1c36a90a505720c840a6865311090dd6356837521da13749378321170d31965f786d1180d2e1e25d92fb0f0e1b54852814d0ca62c223c8c43f015a164420584fb0479069631a867f010e10fc34586850232175c0d280d90d5a18ac06d80d9018615b40b68fe92626470c97f87911fca0b8c5c341a5810e10fc6f085d68233046477e81a4986327644c789dd1ec222aa5c3c4bb25f631943c38baf06523bca0d2c685010e04640b68b87067e1a2c21f86310c6a3b9c2eb8de101b2036c06a80d301860ae4185828f1ab24ae497d8fe5111d04663428087087e30c42ac923d254e175c0cc81a50232019c1db4119887e175c70d859909c24844213909301aa034c2388118986330c434281a50d16021c21f816d02ce378406180db01aa073c769cb870c560b8c9864de1821a03f47f44c31810e10fc6f04a39a27e0532356c4a709521294614423388ea10920e6c0272279021e04385c90b8a17043568341147218c415c828f052630c42d985ab039a3f9452f823301bd30c691e8e1b1e4528e60b786ac8f4b032495846ad8f4a1a2c0b9453d895244821dad0c7255d0e4636a83fd011a0cfc11f83130df108c637c83fd06264272060c4a925d102261a8911e810f18d43d280890cfe1a2c342863102e61f2c1858313051e09a40608ab1247a1d24213842f0876021c25f929909461e143c390a1214a08c4159839126723b4c533825121c10e465648ac1255e29ea159d317149508c61188a6701924bea118cc3114ce09fc51c8cab1ec2328a060c7a50d1605cc31887cb05220a4c1c8830b01120c4c134828f062e0d047f4817f0c561a1431a867f01823f9411891bf0bae03f40a942318d1605cc1a085cf14be0acc78f823f0466085c11883b50a7903063a48427085e10ec25f92990f0a42843ed92ef09524bec92586ad262e09d412880c11595492e97d80c924960a04942cd1524e734b47b08d26a4d71d242134ef781923bda925cc5118ae3d8462351db867e46960bf818505691bfe2c486bb0dfd004e00d8013016d43a687484bca2af14ec273513b99863d8466a512989521b4c36a90a10f0e444e0ad80f90979100624484871909037e19f82d908020ae40d080dea0e33fbc1dd8ff08ddf41ac1de9070842f139c10b86eea1f70cc40a547a581121e927c9d2730fc5147e28f84bc9e47175c8de85ab0b4a44ea769ca39094e179c1a98ecda5061e1273cc27319b52b46253929a94734ce446dc2790ffb09fc65847a58c623c8c8ed44a186160c0415b4151a3964a1206fc29318710226345808881830f843358a4b06aa293a044c68502a24c4c06085c501122ac48778fe50b820cfc16c859b0cfe05cc06f80e5094244a4773932489431ff447084350941054634280c1011217042e48f93253203042e280891562170419f85b302c2054487d44a191b63de447e42d982fe1e9212ec33f04763b4c11f4089818216942d5841d0b6617242e285c10d1612840b980891cf20972044c341027a0224766815308d211b452f82091c3647dc91d82d90dfd1286342868b0182108420e85b30b92170433f8161094239e47f444a1a62612845688a38a1d71ffc13788029ef30d4c4884db7871a234e23a847f0845104e245848919150b6e19a8cd884b302e40cf926b0bc90576410843110350306342868b04b20cfc0ae817305b64a646db84190b9e17442098ab10182054606180e700c618ac46940c182e60cfc09e80c1047e0544318932a9d6f444c0fb81fb1e8936de7f4868b02ba05cc12c833f1b6e0e3497f8153046a378631a85d69b6f09640cf819302fe1a1419f868b02ba05cc16d92990c6a175c07e815325fe01943a480c3250e18ac07088d385c64bf20aec25902ba10ec31a91fa82bb096419f815d0b9e058498d80df067e067c05c823f06261e5e31882b88467236c46982790ff905760ae82590c6a175c7f484b31ade039406f813f02fe067c11987971ab2492a5cec6a721c10ace19f819f1dce0acc15a4a47864e05323d2c18304750f7e24484871b7d09761a0849d25c20aea12cc6850d16))) (q (q (ReplayFast.packedGroup 6 0x130e04284eb09f63d6c167cf630b9e3dca0dbc6a9010b05fc3218645071a06dc273851311be02141e283c909de38fc71784171c42078c8b8877e81df392c717831b062209940f180ee836f02141e283c91c7e143c28584ef07060c4418b8417098601340338e271c5e391c7278e210a361054725855b04ae06dc72982dd00bd06de0bc85e1059e134c37e81b6898713541db408583fe021472141ff82fe14142964085878e00dc0428f9081df093c62340859e8a0c4418b8ee300a21d2479282dd03ca0b1c02f8fad22961bec172806f01de079431f805518de1e6c14c8c69241e17d47d5405f8c86190429b862480ab153c3a4805f00aa153c0ff8e3b1ef60f2427d8f5680ef17247c6405f810a01542a7805f03fe3dec03b81d50a921e8c172819d8d1a3b7a042c07700be153c0ff81d5062e11ec0bf838d00ce237c287819d09861d9407d80f51cee02147504765871a03ec07a8765062e11ec7418eab010b02148f147658a921e7c3d190dd05ca0e84758868d80a23baa261c17f0a9e237c0ce819700ee130c02f81ff03aa1d9434681d50a9e07fc02f80770a760e3401b8ee300a201cc35590dd1fda3b12346c68d1dae01447358745082a3d323b2cf910d1a3d0203bc4fb0986017c02a854f03fe07547ab8f5b1ebe15243d182e500ee03d43a6c4171d31130e02f80550a9e07fc0ea817f0986143c46f8e731ef5130e02f854f03fe05fc261874d1f0a14ec7f488df09d207540808765086e01dc1f482e524a63d7a3b2d24d0ec93e163a6856d0986017c02a854f03fe075479f8fe51ef53d2601b91d68e9b130c02f80550a9e07540bf874d1e92144446f8f85020248bc8ba4f498e9a130c02f81d5203a142c7a48fe5a23e3f9280ec74d0986017c02a854f03aa191431f817f11be3e147ab9175006e23743cf8e7121ba445c1f1910b1efd237e3228643071a455a3a6c0550a9e07fc322864302fe3dec7d2838d0a76237a261c05f00aa153c0ff86450c8605fc2898fe909861d347bd8fa5071a237e28584e68e9b07542a781ff00aa017c2898fe902fe130c32286430a2a04043a6850b09ce0e347c185c11f191d363468f4889870754261874b9e763d7c080868d8a921e8c172868c8987130c121c03707d20e7c39f8763020210da02fc0550a9e1d2471d40558e9a153c0ff80551c86146471984fb1c6e090c71f805f0e961e8c3e18e470b9e395a02fc0551c4e1d342a781ff00aa390c02f901c8487153c0ff80551c8613bc3a6851903aa237c46e879f0f3a387486e911b1e46090c2858e4684871464322863f203a3c8c0008e47048608d489f474d8a9e07fc02a8e4307761aa627d8e3680ab0eac2a781ff225e015403ac4fb1fbd01562a781ff225e0154354874d0d6201d40198ec48d531aa47f48513232d1aa62a781ff225e01547af803700ea1aa488d8055228a148c86dd0db1f5901d60ea8074a27f0f8c2cc512f8786146402a81d522f139ae01b879f0f464374172824300e60f8c07680fb01ea39ac8aa8e94a25701548ee511f820248ba886c3bb0741442e11a85989ce704047394fdd8a8a46247694e73a48a01da357c05322163dec20a84171f523a8429086af01ea1bec73982e51fb9442e885916f221a3ea209bc21d1fd2144402985331f52447c73b922b1f22040409b511f9fd214cc7d4821d00a603ec09b510d88363a8286dc62b1f5d43564cc8f8ca13b0f1c7bb90938ba23e3282fc5d11cad14b63228643071a14b2825d171229503be0238e7701de105c75047b780a61eda820c4151c953bae1e49172805f014c1c686450c8619040bf8fe909ce13a4820904b0c4a00bc775504b8c86190482550418c861904820904b8c4a3eb2820c6430c820f243128f6a9e670f0c1e48f568f07446c80e454f8412153c3c149999ee60ef472b478382fe0c5c18882dd0412141431686450c863fa4273838d0c6618d4799904120963e344cc83bd1db63cec7b484570f0526667198e270592115c4cc504b9ca63e1c1de8f6aa08338bc78e83bd1e313cce18b831105ba19044c789d913ba18447a88f33058e3baa7f6c6450c8605fc7f484e71ebe143c1d08faa9fd31914321817f0716144427341479fd23c540a38f3a9fd30e34322864302fe3fa427385130a66462c8868f669fd73ecc3a28f629fd3142c2878fe50a3645b47984fe58f8645d47db4fe18b823dca7efcf7b1ebe0ef4721403b80b2078c126803a9e470ee41f484f5228a00041cf403b8a3600ea779c5e707f246c2391c7350dd71cb43e94283845207b437541d99fda07940ec8fe0836709440ef852103661c8c8ef406180c2093c357912b05053b9e46b88d905d22352769c05303c201ca766c52722851d061f7803d0e8246ca74ec395089d397e17790da9cb3129c7c9929a9bc337847ef8ff503b23faa6f0cde103e207948204de1a096076c82f451f894e147a621c339225d2e96186837e89430cdc250837e970f0cf432b4ab1893212dc86a90a694731e1c36a90a507fa1af40468e5e84bf0a4c12f41f38cf207ca40cc33d0d12248a3eec3710ce1160e246848714790f762c183dc8e2f1e042fa92a28dff0cb40a541f586ba14a204fc1f5013d16ae0f1881882330c9c08c45a5868e49922bfc48b1d390c6618c80070ada0c1c11f4439a36a10e22abc4af25b115461dc91ae88e3) (ReplayFast.packedGroup 6 0xf62cd802f085e175a017c003005e00f472181ff1c7500f6017805b000600f47bd8003212500f60ff802f00b601d402a831b062200f407986af1e4900f60ff81e103ce3c92017c09100b600bc0019041007900be048805b005e000c01ec0771f0500be048805b007a13ac20a853f00ea015418883171e9a07f40ce874905ba3ba47968c67059600ba0cec53b0a6e3cb43db8fc08123016c0ce8515007a13ac03a805506360c440fc8e3703f615143ce8737012203cc78c4091849e02420fcc05b007a01d42758741033a14fc02a8eb70e8a1e743d881f9059e091412785311cc90b3e28a91b7007907e603a853f1d6e1d143ce87b100b6067428a803d0ab601540fc85a1048a093c2988e2e83f3015403a805b007a1d1401b859b033a1e8c17282cf14d203d43ce87b10a2a156c18d83110b42105c878824f03f10b3e18d831101da041c769807304d2013c0fcc5311d25067600180751eae07e43a287a305ca067471d41f9800607e479f403d800600f47bf85cf1f19021639e8ed2807b01d402a86450c8605fc1c681ff010a3d7c7d280fd0a1639dc46f84e7007a3c9428985331f52093c72181e101f6014c90d4085882a015418d8311010a03cc119c1e30a21021603a817f010a3fac28588df028d02163ce873702fe02147d9850b11be3cb43bf84171d5102163ce8737010a079e02a817986360c44079d0f10a61021604285cf1e52093c0488e46810b3cdc12780911cad016e0018f7703fe3e447a081f900b63e6c7ad80750a921e7c86e83a11d81016e0018f7703fe3e441c68f5b0c8a11fc321831d08ea11b40bf850f11be1f4427385131f3e3c842778f4103ce412c71f40418c8a18fc75940038006021402d8f91008207ec71f405b810a0eac4698003010a17147d0400384660104042807500aa0b3c02d85bf0b8a03cc1f480031d5e43bc2968e5681e705e48778f2903c2391a02dc23300aa016c1f483eb0a463e9407e8e7680b70b3c042805501e6016c07e8e77076213e472d405b859e08cc020807500aa148c7d284c3000713d402d80f9086e15443b0875f00061ea486e911b0d723c8c06884c904de15e2291c2cf010a0eac23f8475084a13e6020805521de13e4288c1fb1c5d13e60f1804087630eac23f84750e2503ce11982cf008201d402a80f30762130e75090ef1e4a077c7a243b18a3213bc27c40f380b603cc48a423384660b3e1d5808511a508ce119805521de3c6402081e11c6d08ce0428179875611fc1194041810a01040bc8f631fc20ec20bcc0850082135403a80550c8a190c31f864102fe15b41678f5f0a3213ac2a2879d11c2320463d8577186e175c261854f227a3dac0bc8f18898701d402a863f0a1e06842618f68896f43bc2124179a2361cdc1c2817922be3b3430686110d1e327c2b78c8c859f010404283ab1ee617144694041810a135403a8055096e148c02080850a21010625b84f50ada0b3c020808500ea150c28c854523321e7c22590dd0bba475c3188f9a8a8712dc04284d500ea01542918f90896f0b3c04280750a863e5425b8f910a3246642258f9b0c623e822a1c2cf010a135403a80550a8e189431c8543089631f231cc05507d632142258fb7076216fc7d546258a32237416785470a3201d476385428a8f18c43198faf120a3ef402a80fd1d15150e02a8fb701fa3a0a291c3e918f5144631a8fa0896f172c7d043b18756234a167c2cf0c623b42167c07500aa0c2431f83171d9e0ae426140858a460ec4217807500aa18fc3208085059e18ac7a881fd1ca50b3e6408c8318fe122c25384b70f0a1f6c94d868b18e5021604290f70a460b3c27685190bda01d42a3879f21ba1442291c3b1010a436a167c2cf010a3eac1d886291f590b3e29184ef09d60b3a291c5230f3a446c2a18f691c9e14643f945438762150a2a7d11b0c8a190c47084e70a72197478c45438c6218a47e445238a3201d429185450762150c3148f508a8707f43148e528a4701d48bb8f4e8987320463e85f518b90ec61d8808500aa130c7a2860906220c5c77182e108ae0b2c63544c3810a3ada1d8c543010a3adc03a80550c82320c03a852323161e7488d83b10fe6395a1d8c52300ea462c3ce911b0762153c331842f070a173c312807523161e7c27780550c7218fc3208e171c8e130c3188e4e8c4b148c895454f9dda172477445439e763dcc0428f5f0a4601d42e78f630f861e7488d83b11db5130e2ad85e1232205ec0be88f911d223c433284c28a233f1c7b9910d1da1130e324864b03cb1c7c25b410983ca452a042d05f010a042402a85050b8e01d4322831b0c860c440bf85d10a222384273852f04ca130c79b45118ba21444297852d83c23cda288c50500ea19143218309062205fc273881b06fe0a044d541098b8e17447e1408582120212261c24f1895021623a83ab0b8e43fa03ac07509861dd404285110ba22662288c51107820ef47ad45119c7e0ee471b408589861dd404280751c7642747ab44c380ea021427d84c309ab015423f846d081203f420344c38ba2435203ac4c3010a01d2261c08509f606de7998e3b077638da09bd1251c7e0f0c7bb4085836e02140ff84c31ebe07fc0bf851111be3c9402a877d03c204da261c0850796130c0fd84fb1eb613543a48f1889ab146c20a8f670a861e7439b878d0e99)) (q (ReplayFast.packedGroup 6 0x39ea167c8cb0192258a121c8650006272a0f3c7f1000620ca0d9c363219103463dd86bf01a1051e0018a1c814b26c41ca89b680ef261c44581250dfd016e1b0837f24b60cdc442878110b101661c6838b048500be254835721d1000e0f381d5000605141c6802f028e0f1c02d83b9078a402480185c50b96401c80284f500b23f6c021822922321bb48d0405989ea156c1c683c7078a0ee48018e3b1c7207540108019240e3f9c968852100b23f3403b87a70e6e40d47eb4077871a0064013807723423f2c10e80a480b301640d94147805e051c001838d071607a480582cf077a18d480642cf828e0e3431a908c83d30f24899402f8716051c0179085071a41e40018ffb078618d4841402f80060e341c581e9005e41ec080c3cb1ff100be1c6838b03d242040a384990b8a3fe42e5907f020200bc04683fd0daa1e1c18382cf10590c1e0a381e907160e348408ff90b96171483f802f020a0c1a017c38b071a41f47aa8f570042006480c840b07da08ac01789191caa4192183c1e9071a0e2c884908083d3000c1c583c11ffe000c1df83c1071607a2167c4bb094635ba0f3c1470006079c1c6838b060e3fec806900107760b3a183c38d060e0ee41e290090c6a400a183c38d07163ffc7fc83bf03d318d47fe41e7828e000c1c6838b060e079c3c384bf078e0f041e590810c6a41ea0f3c003066a12641c586d5214a07a41fe86bd011a15b420588e300da20840b38171116226c425481e70e6a1cb425d4307828e000c19a838b11de01b4416816702e222fc4e181e70e621b5485283fd0d7a15b40f4808d081627aa0f4c003071a0e2c04881e9210a41e41e182cf8c6a402a0f3c1f72631051e0a381e713fd0a0e1da873883cf10ec0f34243a0e641bc1dd907483cf10fc0a389e1104a417421781e683f305ec0be8702828f10fc21781f9097e1e1c36a9217028e10ec85286bd0ada191c12188210fb20e444004243a14a1af42b686d520ba38641c88918828f202c82e843b028d07fe19b90ca83fb20e413c89d083f3485c21f80fa83d31b5485283fd07de1af20f3c6d50f0e12fa0f1c38d071e12cc06c842481e703cc25d419d86a60dea0a3c9e1242e25c207dc82d00fa25fa079c4a7094a128c217838d071e01cc50b4091866a1b548528fa707f902163fc8433116101d64ee90e11155016e1f583e90739000e4ec800313aa016c24c81390c76276c25d87870daa42941fe86bd07ce1c9c22189d680b7016c4ec84a3071a0e3c25589dd00e716bc211405b800627544ed842f066a12fc3c386d5040a10fc40d40038006016c03988ab0d3610f449f881b04f205a44d540738952276a02dc38d13b612a425388ab13ba16bc827400380e610bc00189db093212ec55887870daa160422589d6800701cc24c838b0006016c18a83071e72276c25d87870df242ac4b74003885e12641c583170612000c77c89db1e7612ec5588787054a1be44b7407389320e2c4ed8a390975016e4ed842f097e2ac43c287870bda428436a90a507fa1af44eb921712de276402d88ab1c46263c14782b9067e08ac489405b885e12fc3c386d507160ff44eb921712de016c0b38fef01f6206a02dc16902ce26ac40d827925d624fc48990b5215e2384176898e80ab13dc141404f80a200d41d14041a622236201ec4fb000500ee19a90a90d7900de72982c901dd00be029810114c1000e0bf8003006e237c274803d03fe016c01780750076090c7af403b807a016c017807500763d243a186b103f6496201dc02f000607fc02d807503f61d2a01bc03d000607fc02d802f00ea00dc27580411e3200ec0298e990f92107c7b34041805e00f403a805b000607fc01b8f4921ba1e7c0fd8146806f3d7c792803709ea0fa40808085073d00f600181ff00b600bc03a80411ec63e9401b84ef007a3ca40f4851b02023f7201ec04102fe190c3228003071a00f47d9853309ce143c7db805b1ec600dc017807500aa43bc0798ea50202013c03986ab21ba0e84764403d8082000c0ff803c8083067400181ff071a016c017842f09aa01d402a864302fe03f42858041253e237c299809107d639dc73f8e6509de1012048c17f0006142c46f81ff00b601d47af80911e32014c3de419d805e10bc26a807500aa31ec079c00303fe0e3402d802f085e1354321817f03f607847d28f25008214ec94f400380b600bc21784d5000601d402a8f5701e63dec0ce8f7f01fa39c41f581fb18f506760018f5701e63dec017842f00b6135403a805508fe11d41f48f4918f643740f4879f1e3a12dc4068f8281e7016c0018f57006e00bc03a80f31efe13d41f4839f0e7e1eac0f1821d234206747c141e380063d5c01780f31efe0fa402d803700ea13d41cf873b0e6e141402a86450c8605fc904801909ce14ac2978f871e3a042479f405b805e10bc001805b03fe234c0cec5c51f1903ce00181ff0b963e3202dc0031c7600bc02a817f00b6390c7238e3701fa142c0ce8e1d11be14540798e2e833b0e3401780550c8a190c0bf80fd0a16237c27385130a6639fc79680f383c62372048c38d0c8a190c0bf8f631ece142c29984e680b7016c2b6802f085e01d402a8e431c9638dc1f4809123a61e843b180f31c5e16ac20f8e2081e743bc71080f9086d024672185171ca618ac2ee407787da08ac8d0405b8ada) (q (ReplayFast.packedGroup 6 0x13e413584c88157170c2e385c9085e0004039859b015612fc3c287870fb61b5485282db04d61324203804312220bd41ac814b081204944db925b132d10264b6925b12cd101e432925b08090b6e26b84e30c0e18dc30480fd094e199a07eca2b130e1e0450440ab8b92000403984d709c60e2c05580fd145627cc4c389dd0c0e28241ca85f5211103f600080ab09f210bc2cd8f788157170c2e4842f0002166c13584c91ef201cc1c589f31116261c504812520620e544ee407789123de202dc8650a0a25b2021c0771411000605583e3071a0e3c1c5805b0a66127421d932308121704842908d2122199428c84ef00860ebc07e81d5231643343ce80010f05016e02d80b90b92144a02dc0ab00e6166c1cf805b091a000c488863906be05a4274405b80e60e7c25380ab0b3622142458911097a0d4c1ac878710ca217c852886f0d16016a0f7cfff0d524022021c4ef008607bc86640ab871e0e2c21780b90156101c99182da88db030c8d542db80e60e7c242859b05b6000c2d9846d10a10b6e2cd85b308da2572055c6af0d5616442b6842f017201cc2cd86b101561afc5158839091616cc16782da8d7f1afc3f186e50db623144198e630b66257236dc6bf0fc61b943ef90a50916194c19988951002398c2d989008d7f129c2cd83e10cd60d742d9889a8d63222c4428849107e122c19990c307c11abe21781e3085e02e42b685910d561abc0b286bf0d6224ac419827f13951ac624586b10ca51afe21780b90ada164435586af02ca01cc3e787db0d7e24bc4e882711db2258a35fc59b094e19ac1a9835d0b6624f2358c32906662432357c0730b36222c4428849094e122c19985b30ca621443e7835d25051aae2c8842f01721aac00180730b3628ac49584a7091a4bac0d2883306a605ac4e546ab891a10bc05c80730b36000c51588c506be0692354c3bb201d1a3e046810c8d1b00f411d4665871a0e2c842908d07764242331c343254906de0db8fde8cbb4b8c39c464b866208ac0a646499c621e1a1cfc39f145518e64e58f791455189625384a91195187601e831b061208ea1d3c33d074d183626484a7122212f417a835f0f0e1fe441f8e31116116ae19b837e8aa34b8c8e040f381e612fa1f2c3e523d1153e0988e6c8a932144001895c8a8f1234243886e8a870e341c5854320160eec2a2c3c31ff5150e1c6838b20f207a48454533871e0e2c2e385bf264514b625c852b8eba1e22291c5b1259d14861fc837a8a2f20cc976892a8a2b19ec7dd4513819e0a1c8f844e989d220fa039c07301d514468508e2280e710fc03940eb871a00841c78027096216bc21683731ca203aa282c48d09721e1c36a91c1136d13e6245848913dd13a600188c480e70e341c784b100e51326246848910cd117630086870ef5103e2c7878a876b16343c54147868e163c32b40fb868e49da067c4410173126c1d0402b876a00ac0108019004e1a1405c897f01f63e3c1a18f8110fe248c49389ff0926279c39c876d028d02e61da868501720d243c589230b1e05b41a4849f0032009c05d8152817302e44ff8a0d088617b4067887f081e0fae8e0876d08a102e64ff83b50d0a1dec43f832d019e103c0a586d70ed602e40a3c3b5019e0e3c1c589db141a110c227839513d616342209328817321fc0a389c3076a138426e84d70032138c013882d04f209fc4aa8ea304260a1c1a3858f017208fa1dac3eb143a0ed422e443789d21bbc7f943eb943a117421b802b0042006401383eb13ce0a6450e80cf09ae138c1c589db13fe181c1ca85f5205d0fae1c7838b0b220faa21bca1d099210da055c38f0716127422080ab081113260b6845c886f249c416843704fe270a21bc147086d103e24989fe87db0a3c2754147828e287419e84c912aa0fb44bf832d019e13e4344858f257612140a586d32142103a27cc927099225541078147143a0cf41f6897f065a04e434488191dba0dfc4f58a2306960d8439c863d0db6267a207c68b1dba0dfc5118365117e398c20741478c8e051a264c147067a132481f43ed85320fb227bc635210913d61a4815289ab0cdc946445d800621fa067c4d5019e0e341c5816d02ce21fc45f8a0d13b627fc221812512fe117427a899f026240dc7ea83bd207113d6147814709d718041a182b888bb270c22e814689870a3c1b6861c88bb0d44300834305760ae4147899f1d2204c4711819308ba1b8449386110daa288c39c84c30ad113a683883c30792419a26ac0cf138620b426a827f124d135607d882d019e270c4ed84d502c2497445f89eb06a228344ff84ad072a110c24784e905de0a9c17488ef089a267c3b390a102b63b9406191eb12a913a64ed882d071a0e2c7f7906707861bbc036855911dd135607d887f024a27fa264c689028d033e4ff817102de033c07d44c3893627aa25bd0b7029511b61ae81a488970d4c294443782de21fa207c1711059101642f888b0da221da1f7c33706ce0dfa1f6c17101f50fae24e80b5081d0fa63c390a50f0107f61bb800303fa211414087f083fb0a3c26e84d70042006409e8341034e0ad401e9205215e0fa40fe896287d30db482c43b582da03ea1d8c43309790eae8d8837b06a6269a1d1c5b312220d7449e43a1871e0e2c963439f8006222a1c8c021003245340384307807a3c147d28fb30f32) (ReplayFast.packedGroup 6 0x641a88a09090e4b6c09889a701e61e1c852927d018620e41678059145603f48f581fc80b3000c00c802b11962824243927d10720b3c02d8f890006232c4ee8a17005600641a88a09090e4b6c09889a70c6218043198629130e016496282ef11f9000e00c816102ce01cc02d83530056151c2f385290f0a1e3c30487db0d4a000c20287f106d6487442c832306f60bbc13c8845258a2142001c16102ce01cc02d802b0a8e00642f387870daa1e143ed81e5027e000c0f191c100fe25e44148a1325d609e4140863f124225344738f99204d078e0f28019000220941be92eb04f20a0448e89492452239203fc16102ce01cc02d802b0a8e00641a985290c16179c3c287db0da207943c786a500c21e1c36a8327029a425c30481a50c7a110c8e0811d25ee158403f81e310262dd440541e380320c9c09c92eb04f20a04179871d0d3a0296146861480b700ac2a38a17111600ac02d8077a1ae15ea02dc88b00320c9c03b814c8087151c00c888b00860c9c1a1860105720aec14789a707560bb447e819320a6078a00cc05b02da006401589b7090e01cc0f289bd13a2016c1c6838b02ce090c07988a9019e1a143c2835f014a4284294815908ae4202075c28f1eb1016e015801900b626dc2438161115201cc4e8835f0952205c4de84bb1ec21e144c6930f0192472449e405b8056006407589d1094e2194246881704860e9c25e87850fb626f4368898d07da016a1d3c019085e10cc05c89b0848700641214259851e42bc1b488cf063e06e42624077811a05141c7838b00e60e7c3e68076842b12342f383f900c101d62a1807483cf435c2f341a9a4fa021612881a480c30c9c0ce402786ce0e9a010c001071a0efa00cc019010a0ce410e83770002138426e84d7071a008427181710d1647b40b78169083243b40f38549247613a406490252046408413b80608033021419c800109ae0064013816f05e2163c40c8689042a05c40d44215867205c412c84c8835315640d4821489df02a411c44c9a4020dfa20cc085080f0ce481f43b1894e0ec21dfc43f084d086e34384808177122c0694085805605c4042816f017612342c1884504fa212205dc17102de05a405d842f0056086c3f887f9000612a441987f1100247c432e88208437086c01580bb085e02140b78169080e09f444a421b82d205bc05d842f0056086c03983be843702ec217802b095212f43c386d50f0a42840b7808502e2398c10d836321424384061800109ba0084359826706263d640e84407911e101c25492e2880f233c96a8844877f24bc465888b09524b921beca0913f21b444cb408582de021210dc80512024b5442841e5894e129450b4085877e05c4042821b06ca00ac05d842f03c9086e01084dd077e02141b090ed02e20d9418080bb0d12137427084e309ae48ec000838d2222437c2e68208810b00840b8918500e20efc05d842f005605a4042837f067a079627484a903ce101c42882731091021601384e1043602ec217808500560df418f82890d1213a409d84a9080e21444248885041e0ccc245835b0c760792203c48d00064b8c28b43bf81760efc2e8802102e20d8c0b7918500e202ec21780850056000481f8305067a05a41348675083242c424284e9073e12a435990f2877f135c00c83bf207e0cdc20343bf89ae00641df84078356082a1dfc171010e00aa1ddc0db04cd02ee0b88001071602ec1c6816f230a47e21d1c48b268105ae1c6838b0a86172c0b540bb80020c1c05d84e109ae172c2cc833d00020e3431992ff0cb10c1e34585d883c7222c4f98739125d041e458883f0e72225205dc00109c2135c2ed85d70d121662042c0850876078a042c1e30746138431f84d70b3202ec0838307007a18fc75b820b01090c1e18483110ba20dfa083c1070ba23ef2083c38b1ec60e347bf80011f4a0eec18340bb8032009c08380ba874711d40008eba85eb1a7c32941e3800236da0f0c31b0d1904061df81008003000401541cf87c219ac25588b8815740ec0f08fd8810b238c47b8577119d01de4f9888b012e20e2000c59b00020e8c04281cf09923de42cd80010746021405581e300ee073c26489b110ca129c48884bd05ea19220e7c161010a0e8c253859b097e16cc3c287db039d01de4108077102d078e04283a30002166c20340ab800213e405581e30b6602141d184a70b363e4c0e7c3e1039e19aa052c0a513550216055808503c602141d180010b3613bc458835f034a13e60b684c889df16cc1d1859b091210c493881a4810b166c1d18085000220842d9880506ba12240d24085800210cc2d98943010a09e44d84085886600041d185b31286166c253835d0cd61f8c3728e63010a05942cd83a3086600042d9894306ba13240d2415d82ba10cc21a89d482d742140b5908c874701cc00089f301560e8c2e289dd0862150a1d1c073000227cc1d1843113b90e8e055838d211a0e2c842807313ba05ae1de900c815701cc055816b13a216cc21f896304f220e216dc2130d1a42ba0b5c0ab000217242e182db085e166c7bc83a2815702ac00085c90b860b6c21780730b36102427784a7122212f417a835f06b21e1c45189910daa05ac0b28813040a217a277c4f909de232a27cc33706ca0dfa277c409134e00bc0988a1688130cdc8f6440782d205c40b7860c85b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394c1e184171f0d013628d803d0a7e080c11982c90c6201342e4904b01dd01b679083cb1c5d014e01a805f046614fc01f803d06360c24188863f0c820c5c315863105be0adc10182630d1601bc0298e95049a315c62a8c53188a311c624848b065e3bca029c03d062e0c2415b806d00a63162037c31b0622098c01e831706120adc31f86411e2a3bc47988e93054a316c6308c63188a317c1a9825109160692036c03d05923c2c7e28ead054a093462240698916129c17a4065806a14fc02f803d040e08cc01f8309062e0ad40348c5c80bf00d429f803d0416019401f874908fe11d4188831700be018c21685c90849019e22184910e2d0196032874900ce00fc01e8317061218c415b80350a7e3adc0348c5d0b9204da034c63100a5019e01a853f007e18c418d831104d23adc0618065007a0c5c18482b70c7e1904074805318c2318c5d083a318bd019601a853f007a082a02fd1e505c2072a02dc6a5246500d601a8635007d0166000931121f9015601e80551c6607ac7154055807a07b40fb8ef480a700f40298ef51e120a9c75a4053a2460a941548eb880a337c45bf8d73242e37a2027cc1115fe2f84021d217181500d601f803d1e023d140f58309062e390c10580350c620adc7d582a5244a3174374873700a2010c7af81b7078e05e47c84043807a3c040218c330452089c02740519c8600f47808f4503d63c9402980791f5a3c9401e8f01006a3d140f88ee3058e189c8818faa809f39dc8cf8fa4809b00f427884ed1e11010e01e831b061208e48cf81e0807f395c02680511f5e00fc027803d013e3c4201fc03d1e2201447d78e57007e010c04f8f8c807f01447e48faf1ea600f47888e571e6e042437a86f1007e3b42021c04320ad0146028862d1f910146000804d00863d4c01e8f111cae07c401a8645062e11ec3198fc7244a1ba439b81091e6e0604297847103a1013672b805b1f5e01340c080591f1a237c01e8f111ea600d40f882c122063f1c2868f730792141c7de8eed00a2015202dc0591f1a010c18883170a490166000804d03023d4c01e8f110c8a0c6c3218309062e01647d7852f09ce140428184ff267e3f1c4cc8fbd04760a941148cb680b300f4788809f1cad0136188831705b9010e188831700860b740218f53007a3c4472b81f1006a191432184750622018c0df806703920714757815f1f1a055c0268faf0786146462591ad174d01367a9803d1e22395c0f88309062e1404281933f1f8e26641528c5c80873d4c01e8f111cae07c432286430086019c7c68eed009a3f24165845718d6365c0e189990786055c2818fae809b019c7c68e57007a3c4432286430a72055c2a9809f1f5d010e0218fc9009a013e02f8f8c809b3cdc29380431f923d4c01e8f111cae07c401a86291f8e48943748737206a3bb2021cf53007a3c4472b81f1006a3cdc02680790dea1bc49128fc70df60b941648eed009e01bc02c80431f1901661d4899880873bb479b804d007a3c4401a8177063611d418880651d5e057c07b8fa1082a3f0c1368257126e2f2c68e812d018a1a62019c351064e1234894814c805700041b48213051e42bc75e814306321794016912d23990086000806900e100668e08bbe800301cc00087850065000e24384ba800300640158043214201641a980030c4a056c06180011862008440d8e63239224fa02cc00311560006001800100661e1c36a8059116a05b4274883f019e47040838f81113d016601580010032010c1a980030c4a0164019c02b0006189425d84bf090a4cc4502842f074100060158019000600041c68033085e10d40ae80b90ff2281421380c324f900ce01580190086000c25f87850f0e1e243ed8769214a1d3c5688609006622d445c87f9090e110c36888a300fe22c41ca844d0bda016c03686370d0a173c46284e9186a0e443c08279068a227c16d889a80db000c29f855907a201b4447405b800600cc45a807f11620e543fc805b005612fc3c290a1071613dc03a407f80020e341c5843b25fe05ac8ea405b8086030c001802b003212fc3c287db11721b4445188b50886121c56886090f121d3c3c390a50ed200041c6838f085a109c23a8477087622c41ca844d0bda03d41e8853f0c6e1a1446284e9186a1e049578279068a0a0444f8259113500ce0158019008612fc3c287db21420d4c00186250276056c26080c30066398c062807f090e016a03fc0190056010c568860900020e344fc837d1292115c967920d11ca25cc03682ef1fe1016e02b80c3008600ac00c800306a612fc3c287db039e2b4428e87870ed21d6c31e862500020e341c0805b0fd6109c21d89e5072a01fc3a883f107e6045c2ad80930b421ed434a407f8a3a118c2b0844f089a168408885e10f6646441fd84f300720fd202dc043005600640018353097e1e143ed81cf15a214743c4874f0c7a1894221845723d215842d087b30e4a0e5407a83ce806700ac00c8043097e1e141a990a1000618940ad84c100ae030c09d87db039e2b4428e87890e9e1e1c3b4863d00020e341c087e7104a20a424384430c1604b422b842723d210ec2b0808310420e541e683cf089e11342768033254101663c290a102b6030c01040438056282424380f30f0e1e3c36a86a500b2016c0b6804280b701640b6839e80b3000c4658a170056) (ReplayFast.packedGroup 6 0x35c1368891125a0c6c1b282f506d20bb448442f585ea4c6218dc16d06350d960c0818304ca098c2cd846c86771c34870431b864a0c9c42343198516454a0ebc49706e902ae0c0817f0156075c0f68fe284bf097c0384317868e4522129c25305d70d1c2c782d885b74c44121425d865a0812113c22712d60bb44b24253a62201c4121d32f050209f44854175827e18fc12e412180ba25aa08dc33505da0dea02ec4d909ca181c15b831700ba28044c091c10daa1e1c2bd8a0e80bb0174090889d023625941a6832702ea0dec39184a512e905d6090889d02362594176931111a90486193835109521c8c1bd931111aa09ec176890305b6259208dc181030a133202ed21700ba42ac3c3857b13e9017690b83270302061418c805d263246c445984cd1325017690b863b064e04e40c0818502fe1cbc39886d5214a425c1fe8a650d7a048408d82a100ba059c266882313264bb4121405da1421fa40ba88b306a212a4175815b0c2a0174129807b044a157a18cc18102fe40ec81490608487090c48d4317856e28644bd921713f50c563d786e0862323548ed88cc82ef110c0bb42f58e5e0b9685087db05910ade15b818102fe4a9c420862d1d950b7e17483291c92194215bc88105ea221c16f885b065221ac24882b70bda19443e787db0da221ca15bc2f5110e21ac16f885b11020adc42a82e90bea41dc3088872856f06140bf82e5056d0bd6440886b09220b7c42d834d0cfe136c41d8873260e21ea175c4a903ed0b96180833f108e09c4114884c85bf220443d8181030a133441d848b0302061416e915b06020db442682df110e07342b6925085bf06040c2915b109a09c416c884685b7122c0c0818509761e1c85282dd24a20c042b682d8859f4c4442042c9a1c23a7c1f042c7891612ea06bc18103060dbc06b42a9894e19aa136c371045306040c18794816f127c27a4071830a05fc0388301056a02da10fc7db0c2a092c33540b780e20d9405b8363113222441378201a622223205bc07106c60d9c05b892d12be09bc0d9d31111f502de09d8171016e01c41b0816f040206cc4848273101d08064818273101106ce0b8863d027601c41a5828b03661b8473187ff0402208a0d9c071069649240d940b780e20d8c012863d06c20d2c00b817f11fe24cc49a880306560a2c0b78947109a02dc35b8095024a1b4c10f901084030a2c09d832b0c7a083c92486150dc21b4c73191c102e21fb20d9c07106c60d9c1b2892d1206224447f891b108e470436990a11cc605c43ff407180e20c248514071830606140d9833d00e106ce10082a9262208a4466817103661ffa114d3110676005c012826d045608a40b880b6845306040bf82290156077c809426d867606040c1884111e623ac0b884990ff64b5436990a102d222342548ef704d90aa60c1818500e30c7c0b8807084030aa410040d781ae098a100c20102fe060476581831bc216fc132817121d508060c0817f040205c43fd42a9a62206cc0c08183119a09cc136c79511a101c600b801f004a04f405b807084bf060c0c2833905b24d2c18f425d86ca0cf485e40318672005c0c1817f004a00c416c4259830206148b4425785d2090e3d791b8846b0d441a988c6846708cc11a9033078e40aa11ac3bd078240b2119cfd11f9e0ee47e9422785d60bbc4c5421791820dbc4ac42078302060c90885bf04c906ce13e818103060a0413b890b11fe0d8c3ca41a185d249820cfc57d033e196c233847321be0c142b5419f86020c3486f846b0ad506561749254820f065410040e183724412043c099012e2cd2031c06306c60cdc18a879706fd018e103836304260cdc85e90ad00c6041c070806306c6084c19b8e6706fe08d415d8507033e0414043419f84d201e41314107a1360684023800081c3018c046836304260cdc7338207217a3af41bf868914a601bc03e90e7013e041405780b30f5a09745768a410bda15b47864063840e42bc1b190ad04260cdc8598239033e018c08380e10a69018e19b821304720d8c103920b0a16399c85e806f21ce018c0d94207866e0c5c01e82b483fb09a48da80e283ef177c0ac41f3892e025c1ba41f184320f720f2c43d2261078e21a84be83c30e4c22941d1894a000a0e7c48d0bcd072e2548ef68393129c0e1c4870d3e1e020dbc443097240f4228408b84260284070808a81a303442d041b5864e12dc03041798ada01a20bbc493024a0faa0b5c65908ce11bc33990bd0125057610985412191055e08a82c3051a1b2409a41498b0205241fe41438ab2176a09bc4a921d10006000825e822f0004993410b80023982084c001042d041e0008d5881fb00040f940f7800217ea079c001187103be00090d881c7000407140bd800202f2067c001096902e60008620813f000421c4093800206d203fc0010d7501e6000855c80eb0004085407380024a7a037c001122d01b60008c4c80cb000497c405f80024bd2029c0010b11013600092f2807f000434840378002139a016c001005900d601a862b007d00d60298065006a017c026806d0a3608cc01e8137083e00dc1e58f41075e3e7c278904a806f00f429f8203062e0c4416f80371c65013602f803500ca014c0268e2f0786105c78e404d807e017c01a806500a60c5c18882df00de013471983c3082e3cfa037c03500ca)) (q (ReplayFast.packedGroup 6 0x273a135c2791295098e1c483850262116c3bb86e71c45097e933875284b30a3c8c1806d2439095e03e8aec84a7084c1818295047642ec023802c848f0da40dc86f28487090c84383bd211d090e1e483c3210108ae7058e151732485c6c041df83be2be2113d0a10fb60cea0f5c10921ae09720edc21300de3bfc7d141d98b1e19ec1354185892a0ec20c1c339214506061c383890e4d05fe1b492c082eb129c2548c22821312241d840fd8b1e1762079cd330da234da015c30b217d001e003802a8003001c00040bd800e02f2077c00701f903a600380e881c7001c07940d7800e03ba067c00701c502d600380b48173001c06740ab800e02e2049c007021101fe003809280e7001c03f4071800e01ca037c00700dd01b6003806c80cb001c032405f800e017a029c00700a50136003804c807f001c01f4037800e00da016c007005901562b68f26800f001c0388171030a060c06b818102fe4c540558055217a089c1b48174830b46940c1c3010612097c0c080d702fe3b2c0c281830b8a09940ba40718486035c038890b04fa20520cfc49b2405061606b818102fe076406b818102fe076a003c00701ad05d606b8175000f09ec003417581ae24ec137800681af4c440c281750486035a0bac17f00e20ce40c1823b0ada06140ba88f3048e02341ce816510810616115818511b20bac03841858456094c3fd888d030206141bb81eb04ae23ec003827111a20bd41b2836909d6067a12bc00704e209b446841eb830605fc1928327119a07ac420422b8456095c12182db02da1fea115c88d04ae23644798181108212644758243119a0964138822b11a2494413687cf05ca23ea12cc49909520ca4974814c84af01c4121c21d000d035e46688d9048609c43fd80d711a1091e0c1817f234e01c211ec30f08ee196a0edd063209a076c7fb42398b5e254211bc48b24ea1e0211ad0a1039508a63ed92890e15085e0dd80e704cd081e2ed85650bb901ee02b807b2389080630c829705c107a628084ff088d077e5848781160506ce1a984a7244d012e025840a81ef0c8c07b41b1878a07a20cfc2271dcd0546877815082bb19ec0cf41218b0a3932085c3310555042631f8f6e81ef0ba416940e986d203da05ec0f3021102d633f80bc8077100401d848d090e0ed458b40a9a3921cba02ec67b124501068e48b0e8077122c01d8a710826123458e816f18f2497413f8c408077122c246816d163900d629882e28063084c71640258a4212ea00fc0ad0361001e18d8025000d005e219802e800f0c6c0c1817f000e0b6484d8347068a01740bf82d9068a21841a389c70306426c09092171369001e00b831b003e001c180818302fe08e4046856d0b1e00c401a880305024c44468403584f209d498887fa8063060c0bf81eb056e0e744ac8275006100a631f9240800f15b40c1817f0b1e164400381eb056e00a44ac839d011a08e419f805c8053163c0bf818303d609d40148031a62223ca014c34f0b1e0adc19381390ada06040bf863b0d7a00ec3e787d70d46476c2c0812105360a8c30a8247049641142e09042800f001c4a082791039001e00384df09b206040c184e5030a05fc01a831f02160d1409082b7006209e4417802905ba203a018c9591006025c1ce401f802e0c6c00f858f011a24ec2b689c7073a2184054881504ee010200fc56d0636060c0bf8239068e0d144e388610f5e12643c38591135a02d440a89bf135210c425e84a902ce229200bc31b003e00c400b80d7114a06040c1817f02ba03a411c415d82fe060c0f5886102ba15b40468237073a45244e3415d81ae22940c082d901d30c04828826d1399005e0c08017030605fc40a8253138e06cc0ae82d9047a0c041a2808d04c6453c43083fd0da616f407483db0842107c4e68557114906ce40a8253138e06040c1856d04da16444e689ad092a02d40d987cf21421f6c1648fb1114906ce0c2817f0ca6193419785ed057a25aa05ac253138e125419083450ca6484c4304031863600960b8816f0061007e18d818102fe077c00f80d7004a0c5c1368235262223cc446831111f60c543f282c8804b05fc0c181eb059d007e00f802480530c9c12b4025830205fc01285910b660572012c17f03063cf411c83010451007e0bf8345003e0ca41918317234a260200fc18302fe0d1411c80b505b215b40ef831704da0094114836903664c4447988d71d36007a012c26d0ada060c012820106a600a41bd845f0e6242949288fb1118108060b088c6805309140c0818306a60dec39787310fb64294335859b04ca0dbc10b88ad092a4942012c26d0ada09141bc8029040200943ef90a5003e23cc10b8206840309b401484a71176060c7d8402991f6231c1b78206804b06040c1866b0b3609941b78200803f005c00f8029004a4944245849513cd077e0c1817f0502077c18b826d105e20d419483671f621fd20efc18302fe07ac0ef8321064e0b642c782b683bf05fc0c181eb01ae077c41d831704da230411a88c70f5e22ec3ef8731094e4a6c08d860904b222820efc17f030607ac94a836702fe077c4439319062e1cc43d78a2683d70d1427741df830205fc17681df03d60bbc4d28ef11dde42bc4c24367830205fc1b282f50602077c0f582d91d96172c822431b830201c44859311119a090c13a87ff11fe) (ReplayFast.packedGroup 6 0xe242658385047a098c93d86130f821b0c3df80052382281c28a8994800b04cc06c848d09a20e0c00780050712131c09485f7089908f6135813301b2123450a823d0cf215a42408403061109b62a6805e84d703642538133091a0e241c3863d027247a211ec9f702c625da0b5c63f0ad212041a1860108d2119c2c3857d02d601fc18585eb0cde16a402f416381b204cc8e081250dae1dac0b14165887a468a06cc13301b2124c4fe40d9847a27a4167813302ca27041358a2106a618f409c8389070e1ca43f1866b0b3609b445e82dd12a612cc96b80d906350b7613688bd059e0e1c1c4826b144218f409981390ea21cbc0b289c1064e0d4c1bd837902ca2704167826b144204cc09c8387071218f439487e32536182417482ef133a4b14476426d82ca2704167826b144204cc09c8387071218f439487e32536182423286e70ea21cbc03082fb04da43844a982cb0186267490c920d11da0bbc4be423d859e04cc0b289c1064e09ac510863d02720e241c384970ea21b4c39787590ece1f3c16e8a1b214e194c957856d124a08f445e806105f605340a58953011a0a9c905897c847b05944e08133059e0e1c1c4826b144218f409c84970ea21b4c11e42dd8266125c1c183870d0a0b744be84811f0215b4492809d07ed0b76099849706ca24940a385ed05ba27f21b2c133029e27f2167c26b144212bc45e81670d3620ac167895285f704cc0b289c104d628841a9863d02720e241c3872908ca1f8c373870e859f0d940b2c9fd0266124c16786d323820592167c26b14420b3c17d430f8bda4a32135c30f143619e41358a0b070222f4256826287030c3c8fe8a1a86f30de44be423d8c9e08f21bec05f0bb10de603e823d82ce20aa049c6410cb608f418080930906159c86f43678b46057218ac5950cbd0c3e18a882b061e1a6c4a9916706cb09e44e0431b84f220aa18ac167061f22f418784ad14150c3e0999167138212641c383890c7604e43a886d30b021f3c397833501624c6432985ed054e15b4325897d124a130c1ff899d05da23b217dc16911790b76099838307120494229416582ca25f2167c13b07120e1c31e82ce84d73eec4ce425f8952122c0dfc351222506062d1807e82c70e0c1c48487089d04ce0b181bf026605bc4dd41638302058c31e81bf026605840b688b7104e0b9424489e324ba09fc48f41818266282a0b2c07d02e220aa0b1c1bf0266097c16e81631422282c31d848b13760b940b24163942209ac0b1816d1055058e0c088b702c6209a135ca0b030219fc45b859704d50b7609981bf04be0b7451442e587120e1c09d84a923d10b76510818102c2232212fc0650d0a0ecc50a41bf826621d20c0c4a9062904ce12f813310c606040b4883c8303097c172887d094a04ec0c0888905ba47ba0c0c13b04be04cc43182e510fa12941c48385070e12ec8f487850c761dbc441927b0cfa182412f81331d7e218a099c25f10fa1294099826310ba0b940c0888906da0c6c4418389070a0bec25d83030f0a1dbc93d8609243a0b8c42b82ef108619e40df81c1076e3e2a0c0c63d05f504ce172825f10fa20f4099888903020bae39a872d0bcd04ce12f813302ce1fba099c25f05ca21f40998883094a0e241c284bb0f0a1dbc93d86090cf2136a0c0c25f107a0b9443e88890c7a0d4c0c083810c1221741b5921d10ae0c8c17587ef06f60bbc13c8843258a213a175c16710790b9612f887d090e21b212fc30f02da097c172882b06f227a41b290a102c222f409d84ad1dca0bac4a94365893e0e0c1c3875907160fdc2b6878a85d70e241c2876f05ba11647b28a2085cb0c3c0b6825f05ca0584457813b06ce12941c4838509761e143b782dd24f627c4304867b0d250b96187816d05d6129412f843309120e0c1c382e485d7097c175881e85cb0b9405b42eb891212940b087f705f6098c31e88110a2a20da12fc2eb06fa05bc12f84a5071a0c6c1b2438d894a0df431d8133135e10cc1c4838702c212e4453878502761d42099c4a509a2003c00483890996131c267838506520c6c13f82c706061e143c3876f214a49ec22d865304f20b2c09986c90d961b3c3d487b50f8a15e430984330b423de212fc2eb1056058403e88bd027612b412f438b811a02640a9834512490e062558389070a18443b986d085d720c44f68a1b091212942198389070a12e43c2876f24f618240b08a0305d6230a1bec48b092a27a21bcc36713fa123c4f44367890e12244ef431b8c760bea12fc9fd04be25f2187c16d076a0c3c252831b062a20c492e892902de09fc4e4431ba4ba05bc1b281610636229a1b2c1610fed0c6e13f889285d7121c09d84a505d618f451484bb0f0a42840e5867712b50bae24382ea862b04ec1c383890c76122c39383118f0e0b1a187c82b02de49744e0827f1249097e31d838307120e1c24885f504bd0bae25282ea85f70e241c3813b23d106062528389070a49ec0c086a105f61f82181c389070e12ec181878505f20bdc3a8430987060e241c38f711eda47a2181c389070e009417d82fd23d10bae1c4838723d10b96046852d07e50b761c483870c7a12ac3a8418187120e140c0416582ca22da16dc16911910b662ec82d38bf201ba0c0c1810ee10b3e2578750857b17b422642b78daa3b0a155c329263109b68bd815906a2))) (q (q (ReplayFast.packedGroup 6 0xe9e8b386ac84b330340e586e10daa4bb46704235897a4b9c3c28235178103ce245868b0672164418d8edd06fe1ab4186823f011a0ff436986d521421f6c3c384bd086a30346cb81cb01e504fe19f813f051e0dac797825887471644693835d0876122c2ac85d70b3624441d0c4351b750e7e8b0905c87230e4404c8097165d0e46675809517050e3e25486a703950e362d087b507090e2e32191068713064c84d438786a60d44614407b8f560e12002c00500f50526002814880230014008400d800a00321c2c0050ea90e0e0028778870300148c84379800a134a1b7c0050ead0db6002869881cb00141fd40738bba15b403980e486cb0adc370431b867200220fec4910bea491a059c36f027e164419f821314a6482c733861d016601bc75e81fc86130d3c6a743078d1616aa181c4331db237ea081c25102050bd62468b9285cb0014199835f091612f448887850f0e1f6c852870b01a6194c2f0851d09e615c43c942db885e0aee33f82ba806700cc07880ff25990b3e13f92bc857f43143c342a7851e1be2150d1671a9d0a1e5e0827317a9094e1b78201038e0b84126c07104a5075e37086e30e061c6492740e5a3a21952000c0e500020dcc52b40e581ca2bac2538ae681cb03945734055891601a402a81a481cb0394000816114ad03960728685049903de2c790b9045a0f6c21d93290a1a02cc88040e581ca19fc12640e5850e2a0c51f8ae90b06000452b9049152e039456b80f7158a0b6c15340e595d6000452b82871506412454b835d096628fc0eb843b0fb619ac2cd91a3209e039482a91fa850f0b94574424d85422ba415f828715ae09341508ae9057e2b7c2c78583147e12f43c386d52382120455342a18002295c15082f4854f0d3c51f83350b0612f43c3878f04ea1ebc3528a6d06f6064c8558aa6854328fc15f858301ee2b1416784bd05421e1c3c78a970daa429435290c50b02429c030833f054e2a9a167ca3f059e2b5c2c182db81224482150c353147e0cd431d81390b063de425e827504961e143c38a6d0c2a1b5485287af0326160485382a1154d0b3e07b8ac506a60afc51f81d70fb6488433542bf81ee2b14541800114ae0b9457482cf15d60afc16d42cf9506160c51f82cf15ae0bee9748738859f03dc562835315060b945748a3f124616341a18aa7059e1f6c335859b04f617542ac8a6c85eb11f457542e58002295c51f828315ae3b6454b80f704e22b1207bc00102d2295a000c2e5000203dc0ec82fa85771a4c2d78617076601c405e85530ba503de5738ae901ee19fc00040f780020bd417d848b05ca0aec562925d15ae03dc966824d88622b3207bc2fb0576000478d836d156e1a4c304830b158a0b941a28275049a29b407b9291154d0bf61b8923885f700040aa82f9a2ce05ca17ad0e5152d0b96000867f05ca2a5c872800085cb0aec562827115050b6e1388a968577459c000426386be18f409d90a10fb6467430a41d78f0a1f4c573400195d6000454b82270da6075c5418271158a0b6c574881915ae1ce413141d783ae2a9c0008a9715d6089c36982e515d2103c15d42e580022a5c575822703ae2a9c3e782e485770aec51f41d780022a5c57582270da6075c5418271158a0b6c574881915ae1ce47c78a3e85b708f413141d79f02075c574426382de28fa0ebc001152e2bac11387cf03ae28fc92e8ad7092a05bc562827524a202c47838a6c83af0cfc0008a9715d6089c3e786d307fa1af4853808d0ada17b48cd823e80032bac00081d7154e0b6c541832b04c605bc562827b14da47d455b82e905ea0b760de806485b7103c13141d79f1e098a000caeb15d2075c541826302de2b1413d8a6d00022a9c19991f505f10006131816f158a09ec536816f158a0d041998fb9156e3a6c9578ad715ce3df424e918f14ca054c2f680010f95075e5748aeb05b62a9c19781d7158a0b7417ccab71d360b963c08ade85bb084c1af8369245a1acc536872f05de0dea0ebc1d715cd0b6e0318ac50652098c1099115068a04f405c8ab71d362b9c78f848b14ca194c2f6856d0f96000485d42cf8da60aee8e08ade84c7098c0aa817284c728fc131826b15d10ad619e8f9c84d70cf487c426386c60cd48e38a83047a3b848e48ab6847b126436987cf0c961af20ebc48b065e0d8c25782130d661e143e784bd0ca610bc2b685b3060d05ae0ff8172813f125c1af81d70d6a291a03cc3450326274c109911521660aec15a830b05220a4c283905100f2027a0b1c30d1eb1003e1808f5880131a2c8f6400584d60024002800f139e1a6c0b3896104f220da099c67902d5036636987850f9e0ff47d384bc80130dcc002c005116e04cc002800f114e09ac06c848d09a200241c484cb070a12942bd83030f0a1e1c3b786d508b649ec84b82cb23e61b3c3e28612801f459c002826b05b5001609980d9091a0b9417c84a909761e1c36a814d011a0bf498780c30c7600140788831001e24a439c89ed08820432007c13301b2123417284a909761e1c002863b1406058c4c1876907120e0c22685ed001e0c0c15d833f03264a3447a82ed1345003e002813301b21234172863b095212ec3c38a030ed20e241c1844d0bda058c4c189c909aa268c1318a10800b04cc06c848d05ca0be425484bb0f0e1b540a587690f0a1dbc323826b09a2) (ReplayFast.packedGroup 6 0x121c5b543f79b9e35b48e08b7287eb360c70691c117350fce855878687e30f6c21d842287d715542eb43dd8b1e16940a385f9017a038c2a685d487a310cc1c743bf81622aea1d8c3b115c90ef651b91c115410ec65228aad242e2bc21d5c32323820ba48dd4315868e17fc18a40af868a02bc0a94261895209821d3c2e900490e8e8e48a9a87430d4c3c286970f1d0e465618ac90f022a820e6c1cd0f010d96245848715c50c2680581b10a8a41e2181c35306ba1072121c4350866378a0f7c24303dd008e109802285fb18242254023868a008a178c2811761097e3e787d721421cb412f42dd864648ca057c0a1015d0b3e2c790ba850f121c1434295852a00a2150c193062d0a1e2448df684b72a2c13a8a6283b70d1494841bb8376016c0a380c90b1e0cf47c085a50bf20dfc1868fa30ab2038c17841bb80b61a24064418382de0322055c0ab03b903260c180c902e5057634283470b1e051c2d285f903b5032606480011ba209e46a5904902b9060e0648dd10002016c207815d84fe33e209ac5af1e361a4c1d9815d0602185c03f805f24c503ce2d2807e819f12241ca84b90a560fd2064c0f302e6033c06480011db206ea079c05b076a0322067c05b01ee03260648001019e03cc09a80790722060c084878704fe1b545238b2e826b016c0008161037604d4244818384fe33aa09ac5b304fe0a046758bc1187a10cc96680c305ba099a079c0c9019e04d4000828704f203cc69d864f21ae042209ac40f00b5033e06480cf00b600040dd8efb04fe33f2067c05b0002163c1a386851f0216940a385f9017a076c1d981828193016c00080c916da033c6e080ef25e203dc66a83a125cd041e2fc80e2819f03245b6805b000210cc0678dd525e207ac9738d671f023352067c05b019247f40b940c980b60ed402d80011b8210cc2078cd5013203246ea81090f0e1d6c3c58dc90ada0fd41ca8dba819319ec13980c8815f02bc01640c9a1ca349a059c1350d9a004203cc48d09122e0a02dc0010192016c03c8cfb1c1e05bc5c9848d25da459c7098169184e0d7c89440798192016c000807900c635ec10983631c1e0bf470984a702de05a45c98c27091a0cb4359835f225205343c2821680f3383c6a68169184e0d6c19c8edd1c2612bc0e590a10dca1e143f183be80b703240008dd304fe33ec13c8d4d04260a0464b82a11c26016c6d7825b09fa06e49168107019e309a02dc0c91ba60a8470983531c1e129c0008281192e09e46a6827f19f6016c5c98173091a0c9c18184bd0f0e1e3c36a86a5040a0dec6fd82e9016635ea02dc1610062309c6fd8079021235ec3c7832300b50a860648dd3000209e47288d4c850f41240b942358b7216c41b885590cfe38a4338861700e106ee16783a2830b06ec91e41839baa09e46a740f396da09e45a140c98306061400080c901e60d8c67c816f1722432c8b38169060a384470c85a71849060e0c28001019203cc0b781690756459c0c192eb048a0ec421a8b7883072cbc5e083cd19f903ce0798cf904e6352a079c16f01e605a414383cd054205bc0798169074e08d2079cb2f04e62d0a064c18500020c240648b9101e60ef46a540f3867205a476e8c251c22398c03e86e11af21b5412e8df90d160d92064c1850672432c18481850002459c0b4848b03060d2c07980c916860f346a740c981924c3a079cb05185203cc1e28c16879b12a4245835f22520ff407f80f117390c260b78185861206140b94387865242ac98c421781fe12f20c2c30900020f340c285b31ca2085c194827f05020e1c5e08cf919fa30f4254848b048e332474d92510ada15648de842f097a1e1489b8024842f09146e889b919aa30049788dd507420b920c2c3cd061200041e88281030a3254612807d1af20ca42d992291b5a39447088e9b0f0238120c2c00107a20f341848e510062084c1408217070e0ca45d58c99190e06143c2878f0d661a941b4837b226e31aa10bc08b0b661ab42458329068a00c42ac821724524854016929707ba12f42178433237a305c6fe8d9d0ada3a6c92843dd870e0ca43c287870f1e4294352837b07ba0ba43c08da487bb2f9c6ad91371af90f461e6821300620c240008dd11802370424584a9086612f43c287871ca242848528dd521c21acc07a83691b1644dc1e88d670f0237221e8cdbb006237041098a53222a44046e483951fdd0f3600082cf07460c2400083cd04f20a046a58bd518a2122c254925d1a7610cc25e8787214a29942f691591a1a1e046a143cf8ab219fc1e743cd861200046e88d271802072c8508785079906060c085d4879f0ecc34985af0c2e01c42ea43cd9ba2300425480010916497494784bc861300040b0869b06110f26279807a86130b3c18483a3995609e466a4309874609e41408b431a9631441b98d4f078a34ec21d8d4b1a9e0c242c884a70ab247ec2cd81b30cd634343ef833f088a1be21d1cdd11a4e2db413b8c7506e637541e283a31b810f1682e90d703090f0e196814c877f04243358dfb0b361a2c76a430986a60c2203dc07b23410ef60b48b91184a0bf48e38e1085fb1a0c17e43b1960a2cbc43882e517290eae25186ad0d064b0a1c1c71107050ea61b6838284631b541184365867216440b7837f1dba2e441868e1104b308fc1b28e62846b122c12c84350469)) (q (ReplayFast.packedGroup 6 0x367c6f982e9051605b40858b84840f1a140b8816d076e372c6e18b6f0852053c36c8707040e31dc0c4826f1a520da4106856d07950836195820d045d0ede0b8815504e20edc263846a83231a140b8846d09360ed42c684470bda11e40778b990322376223cc46d05b2110434281710a2a01d41b38dd888db04d40b88dd902aa38020d1c747034511ae13d8c88876f1414694437d84e234f216cc68509361634220859305b2111a1b3c27b04e2314a1a4c50319590b561af90a10fb6438406192cf1e064862103c685040d0a4e0988f471c450996110861483df088413141d38222048c00240b3823a02ca0b2c4b101b616f40b240478692127c95a8046837b1a142d281470bf211b20c8cdb3032a382a0aac19103de1a140de815509be32f20aac1550d0a141c300848109d6161c18583130526017c037914704c905560e98efb02aa0d9c04e809f0d0a137c6ae41d382da1a1426f8b54837b07bc0c881bd08f2332c1748efb0a2634020dec19103de074c0de82e90a1506f60de816709f106f691e81bd05324a9c3a38559030a0edc21b8167181d074e0c881ef06fa074c24b809d017e1b4c36b90a10ed645ec87080c308d60ba46d381251b5a110c74e82d488d7125c04e80bf0da6428413d829908d631b47118c9488d74a9c23b87470ab206141db843705a9074e0f7819103a60ba428441d3853205b40e98185254e156491e8747037a0edc280437d82aa3bec0b68b9906cf13c470842d59b3204c46f5403f86ce07749618467007d07be0c880ab02ce0da40b6868507da131c16a81ef1b0232f45f4809d06fa136a0f7c16d0d0a131c16a816706d202ac0f78d01178633cc8e0837d8da6428487080c3040210fc2dd85b306f907be0b684c705aa02ac0b381ef08d60bbc2718bac88d705b4263846b05a913e613d8bac88d702ac0b384c703de18f434291d906d209ec647810b051208048ad81c700be0f2e21f91ce85ab074c59841ef84f63272054c0a906f5074e13d8b1a832304d40f78d530a0a347c34282d51a1e180424086630ada119c2358d4b1a8a34d43088395087e0f2c1768c530ab248f431b90e30322074a1e5c3a520da41a4316906b079613e216acd1f05d20a2c6a98d4b0c220b5427f4505995a1a1413d820718a507be282851704e2332c65e868519f233cc67183a5072a14641768c3f0ab248f487181ee8a33332c0b38bc3026240da28bc505026a09c46808ccb05d2059c5e18513863233e2286c18703124a9c58d450b82ce2fd2284c16d16c1141e0b38be88a0b09c4342843f00ea140e13a8c3e8a0310dc5bd447982ce2f0a049c67b087e12c43498479237e109c29b809289ff059c5eb44fd8e420de20b1c31302c513e67f785091fe913de33c83b300c913d68f08d8089e330b46d98d010b6a1ce2214ccd7013a2dba094c429025105f60bd817d0c290046380801089df0e5480d44eda24e4aba274c71d05e5139e2d881dd0c3639d214fc20f053d136626c8e2289cb089c36944e38e72472436941a18c220682270c2510cd9137e331846708d64aa215dc43f0575137606190f4815719ec05544db892e291a14ac21306d20a520a4c11102911356245925086df2cfc1388b2a841318f41ae81f50e56182c307836e81e70d9c07d81470b4a03cc23384d483d30ce476e40ab86ce16c496180ab08ce161c0f485d4840f10fc03ac5590bb61774103858700da18dc2fc80750411136637287e31a2d135e9a38b2089ab17e433785a9006d08d633f85b1046a3c5c50f44d39c46330a268ca3d0e722a02267cbc704e22f6a266c5ed14c9132e7c78a9a86df1c041b740b7811a02da264cb4b166e48a458844c7837248f2262c7850f0e1f6c85286d114f24abc55d44b799561ce45a144b58c2214a2250c6d115f50c7621f9094800f02e418e800689072acc13f8cc488ff0d341a88bf088fb1a1c331447b8866118223bc5ad235111d61b49140828716cc0a1847181b611c2010c03d004111ce59292af16c50ea61d48b72841b08349654471887e180a237c0db0b66180a06cc33509120362236c43f01c6176214fc3330aee18ec39c809d0da61b6478686150e0e0a7a232c6d91e1a1c1c2f6822f030e1282231c33507fa023415c9223047d041e218843314f903f60a385a5020e03f20c6c18d0bad082e105877503dd093e128824f203d021e0438a45013a2a2222fc55900a9090e1218ad2836f12940db43eb8b160faa079c67901e50b3e1a382ce82bb3e040ae41358cf604d2070c36901c106de24381b683ef0d440fb411b869a046a003c33f000d116e24684b888b30d1c2c7865e88af0d3c1a9835117b51146245845088a7089c3c244518652009221ec48d064e009202ac32900a90ea639c8cda87330e641cb83a881fb1a1407e44399a42130c688442d9b1e4abc66144298d8a0042212c1c118910f4e59c82dd166d06660cc8b7086db0f4c21441ab9cf234b2023c1ab008e02da18fc11902990086109802083f707ec52a42978f0e08c6852927f046107ee52691c1145907b60fd81ed20b5093606380c506d900860e2824d00420c7a126c297038e0932210d0a1083f1e143e9441d891a154220cc559247d105e5b98ddb26760ff220ac6eb0fc5090619f824088270d341a78a8c880b0cfc7124033891a00ca200cbff17be470457e43fb891a) (q (ReplayFast.packedGroup 6 0x11343a8851d0c1615841cc42d7803605cc7c784cb05ae34aa1bac4a722ce2f6a159c33f09520a462458149852e12ea075c0570292052a02cc4a9091a12ec3c290a100b203ac25482b325d632ac7118ca2825712a485091370982056c1ba81b502560a42094c35125b604c47df8d20807300e409444179e8639b2209c4b71a75104624684871681100e54a827f19510f26651827f15190cee46d8a9c81670cc405f808f029600e405940eb86c203aa148c03900090906098802e8207122c2438d4680b32a7465892eb1691006e0b3801b00b2040c0b48d06820705a40b08a8f16760dcc69684a725d6329409f81bb1a2a1054368406b893611f200dc1670036016414883730482006c02c81691ada359c978833b1ad6163c1a3835d0c7a25a420780f70d0a2d3432b8d6507f6358c2d281390bda17e42bd84430866025c0d28529036e1e143c387890ea2167c2ce86090c16184408e87690d820f5c05e8d57089a040c17181c1073201ac62d433b82c2096c5a6424180360164120829182d22a82120c169003601641398cb482a312cc298815107e1035e3c381d080370dcc0b3816900b20cec00d81ab1f02376c0dd833f028a15ec3c386d50df2105c18583130522164412080d6835706ac565401b80b20cec246801b027e032420183c9155d100e7c0813f091a096c6c783c98c2207d212dc35d091a14a40d2860b0c1e167412d401b80b20f2400d8a7b028a10441a189230902198c00a8ac11586100c55f809d09dd104653d8ac9022603221e4c0c906ba09cc253848d082a14a4368860916ea330a19dc16902c22dcc51b8cdd16da04fc5ad86d10fc61cb40e88b6a860710b46c342e1867e0a9a144c43325cd096e253848d09761e1c36a92eb20ba0826253848d09761e1c85281a50c7a04e419a80690ca207e41e4411386ba18f41078331091a04e42bd81a503ea01a43c287870f1e167430885750c2a1b540fc82090226052a02cc16700b103f634280fc84631f6c11e41e78ada135200fc193003d03fe1768b1e815b02b408640f3891612345ab408784fe2cb202cc0ff010e01647c08231091a016404380ff1f0206ec34281470b4a03cc2fc8aad0896182430880bd153e430412d40ff810e016413c8f810606123434280f701e6342468981e70c9d021e02c864706ee021c07f8a8b09960fb4099858308262a3454e84b5019103fe043805901fe0b82118c161146503fe0b0858306ee0fb40998fb501920d3c1bb827126724cf453c81070c22147a043c05904f2021c13f8ca0810f0584043827f1641021e0b0837701920fb40998fb50d0a12042b684a5091a09fc04380ff1945021e6788cf70866021c0678ce6832f2e6c68192ed15e1016614482311a22104419d8ca106062a2c1408c450ab20d4c0dd84a509160f1468480ff1a0a0dac1008429097a24443c3859b0f5e04840cb805888530d4c217805481ff1b4430887df1cb21b5407f8a4688230a24118827f15150cee1b98d128607058459b4231867604fc0b0833f0376104454d8a31151a0c0c1188a9c88230cec09f816103760c0c19f841108520edc5a44429891610a459c8b3d0c2210d472c4429867e0eda118c6d104621f7a208c33f168e35542468353050231540c9852923ce1844690433b86760dcc53a8a9b153a016c2088ad10da218245ba8a8c88231f6c11e816114610cee1b982d700b61ff4245835304fe0cec6518b7507771824294433b86a6122c25a42d784fe32ba144c289067609e455582d70652122c40381bb094a0d3c13a8aa503a21e1c0d281f500d20094852859f0b3a182c3088a6505e613cc27e433b84f20a240b0833f03760c0c19d83bb148a2b941e5c29703a10eee0b08583067e06ec1dd81d10f0e07d411886090c222dd451a43bb82c20cfc0dd8a3d076f08c41a4c7870af50cee2c181bb069e2bc429486090c222dd455d43039e3e02d2144c27905120b861388a7685af0dcc556428984f205841bb8289016a154c70d8a5e85130ddc138933914be2a1c51784a705124c0406c87db15a218245ba8a79055b1b440644289869e156421d8054845f126c331404b888202b42c8804b003d083609d83570c76388c37086d50e0608841fe4207895e04c430882d683cb0a2c1aa9249082106f6257863d06b6083c19587390da642843ed861521c20a24170860909c1050e21f8142829f053c0d1c58f0379016601b805924d1055605681e4829f053c7da816708da053c1f6817103460d640aa8c191be607846fc4155829e11b41f6817103460d640aa8c031ba2372c0f0c1310c2239b20d1cd8d02aa367a01fc03f0a72099a049c5af012506463ef86e1067506262d983ba829f05c4342814f19ae06242c6844105b23e5c1a4418982e2053c66b815519d9053e0a78189014f1634342849b0b26110411691d5014e44020c4c1711ad205546ba414f82ce0cac3428171032218f40a7849b076a163422082d924be111c2f681a306063e5c86883671b1a34a463b828b041e062415641a3829e126c342858d088e17b41da82d9088205c403a81a31a5209bc63b41a38882068c10384410346397c6478c952382124c09284430dae1dac0f091d4840f143458d82ef2099053e0b882071b96370c0b68b6f029e049436b876b091e05c46de8395089e110c6e84207840e064431e815508fe) (ReplayFast.packedGroup 6 0xcd424584bb073a02243c34137826e0d6c25481a904e22e540ea8cfc83d3122c2438e0683c3014c2e9401f80b2006c00f41d3869e09c42678bc508be4b7a00fc0c9180209d41388bab003e2f020abc48d090e2c0a09bc48b05e903060b680c88167055c30a40778916121c6104059803600345e480590166341c03b81e90636344c7b08d0481670034059816d166e03b403b893100362f240e98d0a816701dc00d800d17920d4402c84a912622a2c0198b37081e3444245825f01624944279925d1a1210cc2b784bd05021e143c78c4521421a941e78e230556344c179851f0e3a183c305838080ef00346864059801a01dc6838ca100b22cdc0598171151502ce246801b001a2f2406092ec80b3003402c8077801a328400d8bc900ee344468680a51a1501de0068ca101662cdc686813700ee342209bc00d00362f240198a8b0d0a16342208f9704f63112059c00d194209fc0b68a8a81131b54059405982de341a006c01b001a0cdc044805902e23e0418d8307037605bc1a58137076e10b457b413797b2355469081e11a8d027e0b881ba80b3027c0b78137043605c402c421b895205bc0b88a3116422d2442582e5086a2cf209bc17117660dd45258af725ce10d45e7409f813e0a4409b8caf02e22a6c25492ea826f0a440b781710952086c03583ed0ada111c1af82b3026e2a52159c4a9026e29d45498439152104de24684a91a5e04dc22d87870daa4bb4209813119450a460b78b4708ba0fb40edcb4916822d0c59c810386be078204fcbd917662f6c22e821b00d6129c57b856d17a62f4404e80cf179d022600680178d020fba006c01b013e0034044829108ae076c081801702da0acc5a040178206005c5a080331529005e19f8017251a2a542f6825f14c9005e24581bb24ba346c7b08131153a005c6a041038916040c0b682d71dfa0acc5a48b391686074493e81a50f0a030c2cd831d04510b5e081816d0652122c1598b490742179a081c1bb0206074414782b30f0e429453285ed0f8e1f2c58782811461076e044801b013e00341488bdb094e076c0b681d515ed076e253832903aa01a49778af70ada11140ed4291979a4b4c692833f052205b459d92731a2a0a9c3c381d11a4d0a46696835f027624e419f848b0c762a3c0dd81d108864a1429481a525b64c3c3c391e9051e182c3078561025e04b40628769054e2cec92e87cb1a4617b408dc3990899022600d809f001a0a4404482d702da3bf4261811b05662ce208dc3510952122c9838b4318a21c8c08d42d7891606ec26181031a3604c416d802e820706ec1a8848b03a24b6c3c38131214a2a3453282810bda45646234089867e02240b68b3b1a4a0f2c6934089852206ec044867f02063492148cbcd06522f4c5ea81d10f0e1e3c85286a514ca13542f6856d07fe130c5e592b72361075619f829082072f3420b834b1e55022609882d6801b040c04f801b01120e0c25481d5001a32a46a48d431ec2346c147816d168208f47ac8301054e0c42006c0ed06a20ca4254813b091618ec0068cab1962110c93e92db00d2112c0d291e900ae156c307808301a10036052800d1a9d02961a88329095204ec245863b03a2114496d87850f0e09ec098812d214a0bcc53284d50e3a17bc11180a483ab027c00d808902060e0c1a883290952122c20180c903a2114419d8069089606941d08a5f0c1e156c0ea85a1089e0bca006c351065212a424582c724fa4b6c034844b034a1e1c1d080570aea429400685ef14c90e0e6968d2506be191c93c8ca5127212a409d848b0c76349c0e8844300d214a498787850ea215dc2ba85710c16183c0418382873b12a4245806909761e143c382630daa08941fe4349891612a423d835f027618ec22180690a524c3c8f485750ae2182c30780c50705040e00d809f01122f345d98bdb08ae129c194801b112e122c5ea8069089611442ba85710c16183c308827b070213a2044c10306920ca4254848b079219fc26180891a86346c71181310dc207dc01790a505da10bc26a8c4f0ada3e5a044c351091602240e892db0f0e04c436a90a519461354325816d167102261a88329095204ec31d8cab1a3a05b45a187230506022411e811b1a764284628844109823e5c161856d0c2a08841ce43c982060d2424580c906a24b6c09884c307910d266928d2703a21e148508e2305af130c68a4103979a299c5e98bb309162f540e887870daa429426a816d0c962bda04fc103013e3e04695801b17b205b45a3895701da351c6a681d383a204a6246835109521e143c390a10daa13040ad81d3212d027e00d82d70852027c69583512612351c65784a9027610440948d550c7a0d241608d4d088649f4012844b034a47a413d860f0ac20bcc8ef844f8f621c6a1a4c4a91a420e8425d4129825235320e9c1d3148d027e30083430952414c34283ed026612042b69285013e10b42238f610692328c74b8d18888f32c46a48d411a6e10e604e80cf8862033a216cb491ec22ce204fcd3b1a9e2d0c6558d1d013a027a214cbd915ee18041a18bb320a62f445ea807780ee1ce216bc16d0207006c0b982d70376129419f801b1eba49744ab8bd91a562a6c6a381031a7e04ec1a88443086612e409b87850f0e04c4096812f21421f6c3b48d210872056c9468d55018a17b431e870b034a))))) (q (q (q (ReplayFast.packedGroup 6 0x363c6c48989155e3644199834884db0d5c983420984122b2a111c4a909761e1c13f90a5077d08661a893068413376c23d8dc683d3013414c8209030603a40f48e5106a201fc254930714f233344838cc7199e097c19480b124a2112c0d2802509e617bc307855b06f21c8414082f283d3082403f8e5103d108267c7804c81d30d0409e828f06d203a494641e9809a060c0b78cdb06be14a47b08609241a330a0bdc16f22a101fe245848719e9013634d804d02f60e7434d804d02f6055c03f826b17720d4c095417b8952013403f83ed1f6a04cc09493370c1212ec3c290a10fb61c2c67e8e23199d038689d8cda809b01fc34d804d02ae038434d826b15fa04cc09482fd1615038634d804d02ae01fc070869b1f6a04cc09486ad0c1212ec22587871d2e3072070c26b1ca24b4c97584bb14a21e1c36a873905b22ff2026c07f009a03841f68fb5026604a499b860902d712a425d844b0f0a2e542888b6481c301fc13583ed02662db414b8b5a809b01fc07083ed1f6a04cc09486090066123425484bb24fa112c3c287870186428436a8739009a388c6fe404d957a01346d1403f8b6219ec01f87dc81c301fc135813301c2373c1f68dc91ec23622070c48d00fe03841af812b877604a61a186850c02196423486570c6e3a9c13640e180fe04cc246826b09520d0c97584bb15961e1c36a80bf062202342c6844120a6102c2f68393060e3752069c48d00660d44095817b04c501fe34d9313076e01fc0698bc5177e2bd45248171177239445e384a706a61054335929b0a3a129c57a84150cd60cd425d80690f0e156c36a90a5029605341c184490bde4bdc1f3820881a701fc1db93130252034c5178b3502e22c9c98485e70f0a0e848e48b2481a704a4069807f076e4c4c122829901c212a40b5817119b61054210870b0c12483408a416b83fe29ea094c0d300fe0edc98981e902522cb459383510cfe4ab40ee8b2f164a18242a74129853207a412280e109521084956811589a63352070c351066a18ec254813b097649f496d87870daa07e409480ea81a701fc1db931316662a1c0b88cd90232394468184a909761e14059c3a12392333203fc3b70d3601fc0598b09145a0ccc0b88afd1ca22c2c03483530aee09ec58082d715e502ce03f93130d3602cc141816b1ca20f242f38c1d058e128c1ed92a881670cc409c807f076e4c4c34d8a5b02e230147288c2f0c7a179c225821506a61e143c3860904f61b545d780bf01c208845fb82c50c2901fe1db9313053204ec25484bb0f0a1e1c85090a500fe086431d833301a6194c95784f3016605c41b8835108a2130413d82230c2a178c08a82c3051a13a21b8c56d09522da4220837116e60b6c5b643718b6219fc2ec40b3a62612a425d8787214a0edc03f82190666194c069863b0f0a428409d8299147a07fc2f780b3146d086625484bb0f0a4284521817116e249f413d80c3163a47ac144407fa62612a425d8787214a1b54198807f0c96194a008c4a909761e1c3c2813b25b64c3c0fc861500ae00420f7c3710b6219fc9568eff09cd01fe98984a909761e1c36a90fb017e023c04d83310f0a428409d829902d607bc1a8927d087a130413d80c300ae044403f821905e61c740728a250c7a07e210cc78521420e847118e1280ff19fc94981dd06260c1410c918300fd07be0b884a909761e1c36a80bf0e720cc43c283cb1bb647240f78d8e82d71a6c0b543cb82e205946e240b386a249f422884c1014a088c02b80b287931e1c85283330ca61b5432543b78d3603b40b543a989e60b6a0f4c68303d10e767288bc6870b15ec0e88b2c849b122c2468b32842309341084383a14e034c57a41f7826207da1bacda90da2383219dcdc70da2361a18ec4d115a90c461d48dc6860f121c0e88443208d0c062398b5c85eb06942948733261d0b6e09d84bb0f0a42843c3835f034a14a4870917b03f2156c28e860b08aa0e148f4808307b101761909309064a017459a42d78882117a159cb0b14ba4b545e342979ec22dca148cb8f1ec22d7a144cb931c462d8a10dd1950f0d03a689a80e883db07b489c41f1866212340a541e9866e40fa026c4410686163482986050bfa01bc0f882670bae14bc02641e1a14e29945b940d99c1a3d846d4409f8c8212c4215401f803e027c00f8059003603640b781711032000403cc07922ce1ab40f08ef707a21b84675917d170507865e08b050512305a06cc17100b5007e02c801b003e032410d81e103d205b414b8efd052212a424482b305ae0364044822704ea12f416d8c9885af09d458c42b384ea325a14bc291095209c45978cfb01b209d41138c3d087e33f42ac867f0b5e176a148c489069e3e040998271035233f20f4c27117823bf40f441e18036016400f821b04e233ac77e81e0843730046e084a90436374c24480c116da0a0c66a8149867e052210dc3430c023e043428f8f0cae33545b68dc90ada10e46dd41e984ea2eaa0f0c275190d04de1138b3481ab12a425d8785044e4ce2044c33f052d007e02c801f0112032406a80ad02da3ed409b40ad8cfe02b206acfb503d20d6c98781a9018608e470940ad88820f6c11c85af09621a4c1d980d50846185c82a81e0811303045b68fb51ba626e4064844106b612a46e4842102b6056406180cd047237540568cd50952) (ReplayFast.packedGroup 6 0x2c8c5ac832504e20e84095c05923922d2a094c4bf001e2be40ab8bb517da09c406a8f79023309ec02c8bdd0b364b3c5d0411395fa47045ff40df8daa04e48e083c30dfe2efc06f8c2281ff2bd413d8af281d72b2403b8aba81bf0cac31e835322fe0672043c161010d033654a8ca91a7211ec6a3408786e6033404381690d36037c07584a701fe4bac66940eb81d6373a06fc0df019a059c0b48ac281bf033434d80df01ff09fc13c8ca881d733dc1388d4881bf1a6c0668167152a09c45404087819a021c0b48b6a810f03340b38087147903360b380cd01be03ac25380ff23821b543c3800281ff03ac2538169001e2a849758cb481d71a6c0b481aa81bf033424381670d36006c8e086d50f0e179c46d8377267103561a9863d064e04e43c287870f1e1f6c36a86a515a2053403082c504c903360b3869b019a05a466e8a36819b1a6c0b3837719ba28ea05dcb730da22d6a03bc6d121320b72026c27104ea2c3201cc0ff16c9003e01c8485001e0a64026801b034e01da01cc0d501be033405d8299009a003401c800f003e129400d84bb0f0e42941388c05255e02b45fe40e18f0e1b54138932081bf033405d8039001e0a64026801f0036003406a829904e23014603811302da2bf206ac299019a05b405d8039001e013400f84a50036003425d87870daa09c498f8fb517f9033605d800f05f902ee0b883371dba05bc14c804d003e129425d8787214a1b543c287db019a00e4007801b001a0acc0fa86d10c12035408980bb15f617b406f40d594b64bac58440cd801e0a64026801f094a006c006816f09761e1c36a80cd056500e60078299009a006c5df800f0532013400d803901aa05c45dc80e1178a0ca400f81d10f0e42949408a650ca64a9c2ac819b0cfe17b42b681810c6d038609980d58072003c14c804d003600345e380d501c22ee421f81d281c305c401c40d58532013400680cd86ba04aa01cc00f0532013400d8a67001e0a64026801b14920cdc01c8edd178d00e60078299009a007c00d800d02de2bd412d81f5178a1824094400f85320134006816b001e00e4245816f01d5032e6ed8f611b1d00e606580390532003c1a0816b009a00341ad801f094a1e9496d84bb02621e1c852827102da2b24557830f0175032e065800f05320134006801f098605b414b40cb8532003c026800d003e12943d284bb0f0a05b41138a88807305bc007c16b2626032c01c800f02d60a64026800d06b6007c25292db097604c43c384c3214a0c4c13880ad0605032e00b8039801e05ac14c804d001a007c06a80e10582129425d8787214a09c401c8b7116e6066431d8333013701a42ba82da8073129425d82710f0e429436a878506b64b6c096930f019a032c1078119063e00e404d82231bb618ec85385ef0021088e1ad92db025a4c3c065863d058e07d2070c0d5001e05ac14c804d003e00341ad92db026209c46c88b5b0226363a06ac16b009a03541b0828f066e0a64006801f094a1e9425d87850f0e3d640b88a45054e2bc206ac00f02d60a64026800d06b6007c3d292db026205c455d8a3502262af2007c0e109860384111816b05320134006835b003e12943d2930f0976030c3c386d5001e03540d4843f1a062cd434783fc801f1e1c3c2828f19b22c9c66d800f054d088e0b58299009a007c1c28361066e0a3c3c287871eb2340c1538b3481c305ac14c804d001a007c070916706b604ec252930f25b60c4c0618131199a331c31d8443096210fc2d7836d23d1038614c804d003e003411180e106b64c1c0d48cce84470a64026800d06b6007c0b8822282d70a64026801f001a05ac0b7816d23260fb4188848705e62a0413c80e082d705ac24281a78d0a198a0b5c37105320134006835b003e0de409981291f6a0fb430481a7052239b40b5813116b5069e2bd8271034d09b61368d8886f30a64026800d06b6007c96d8131026604a41f6860903ea333a1b8c17106e201ac99b8299009a003400f925b05af129425d87870daa0d6c96d81310f4a2acc39c82d686e301ac99b8299009a00341ad801f0f4a4b6c09883ed14f10d0e67483d1150103ae0b680eb04e209cc56440eb950e09e466c4039823203ac87d80bf138a00e219dc6df1dc90c461ad87a525b604c41888aae86270d6c25287a525b604c4982831184e229e217ec299009a006c53342f384e209cc56142d786b64b6c3d2813114690b1e30580108587291c21f868e852f0d6c111c7a525b604c453c421984fe296a0f4c7870daa1ce413d8c8a834f1e143c387db0daa1ce40bdc33b1b8103ae850863b0276056c0be80ea8147374c0988d8e809b01340b680a282a72fdc61786d1184d028e34d80a3009a054c0bd8183034e074413f8a54834f03a472887850fb609fc52e86d1149d05ee34d80a3009a03a45df8bb7030607443c287db0da20e720a9c69b01460134074816f17fe2fbc60081d10f0a1f6c3688e51180d028e026816d0145045e33f92c2814701340f48f8f014605ec13f83648147394408b80a3009a03a47c7818303d20d0410c82c3231e069c1858313095212ec3c2827f0d662af208bc04d02de03a47c7818303d2394414b40a3809a05bc0748f8f030607a41a081850ab24cd4728829704320b0c24e81530146045c2f68222858712a425d827f0906131455e429784da)) (q (ReplayFast.packedGroup 6 0xed4002404d86a60092020c16d000b01cc00280c3009a017405380db017612a400780410da642840ad834b1e56034a053c08702e6017402680050176003c07080ad014e0412070c0c301c102ee02680ba820b376c6e792171ad90386246934081bf12a42468261097a0d6c3c386d500e9034e1af835b1a5901d602c91c11a49012621d804880bb0174039c08702e50176043804d15fa0014061805d00e62da4254867f026a06643e790a11e360d2c0ad4073809a01745b48489010e2bf400280c326822dca02ec04d00ba02b45b9405d810e013457e800f169a001406190e10dc2429402e8b710f022daa02ec105045901360438173009a123400280c324fa013400280db00ba021c06f807500e614545db83ab177d01d60438bc7010e10fc03a807380e62f1203ac48d05d60b745db807525010176043804d00ba001406d80d304e22f441418bd881a7021c21f80df01a61cc436a91c10e723052069c27104f6034c03a8b9e81bf003c00c8bb481a70b741388bca80bb0134043805d01a6029c5e240d3810e003c5da8073a42e2efa02ec087009a017400c80a704e22f4c90b8bd880bb036c002404d810e05cc02680050186003c06984a906a2056c37090a10dca429439787e301b60dbc24492cd085e10c4594827101c20462026c08702e6001406180d309520d440ad86e12142429439784410252198402e816502560b7406f8271009a2c9403a85590cfe2ccc126807281bf0b7406f8781168104ae0078019164504a622084a901860d440ad86e50fc6428439786e1214a04ec00780db02322c8c59a8b21064618f40ce83e10496029c3818b33049a0a743284119801e09c45a483d304f60f84587859b00ea15645a381e70bad045e5b1878116bd034e002808715ea036c0694005810e00140b9411185164574711410d8aee01a204dc63d013503fe21880efa59a09447bc40d384e22bda05fc137021902ee043800f17fe100436a878703a23002005c327091a0d4425491c1024a1b4c36a84e5036a4284069878705de13040ad81d1050a015c005870881570ba40fb400b8d721b1c00540938f022cca01fc0ab17e100661388058800b021c0078005266e006401f8093095212ec3c386d50081024e5ef81130daa1e1c2bd8c00807f00640029337010e003c5b48afd095212ec3c287870daa42940cc803f1676024c11383f6807f00640028b69266e021c57e84a909761e1c85281990daa1e143ed90a1001e03bc1fb803f06be06942cd91c908e101060208cd3238232d2020c73903e236fc0928d62807f0fdc16481b901762db200cc005266e003c00c84a909761e1c3c786d5214a1a9401f82dd008202fc8e0838701fe0444663851519e9044613887391a7103fe2d880ef04ce33d40f481b91b5102fe05f80e104e23efc59240e187a62cfc28a84d6817f03bc9568300808300fc1a8933709520c8c01282ef09761e3c35282dd0f0e1b54396813b008247040a5814d053602fc6638cf71876131c0d48ca8817f1ce41108df70c7a0bfa020c03f266e10fc020403fa66e12a425d8787214a1b5401f82c3017d035621f810c817f003c5a88b23255e09c45ab80ef00b100fe21f81188033001499b808701aa03fc01f80190af612ec25180bf177e30541418093184102fe0439217022e02fc1388bc0817f024c5ec40198f0e02fc36a8018807f001404380d501fe003c581803f03a22c1201fcaf50f0e03848528af7252600fc0ef40ffa66e021c09480ff02ea305425d878f0dba1ce45df40ffa3821b543c3857b039e30a206ac00f176a2f8c57c80d504e20a0c02c8beb01df4a4c01fc305007d001611c800481bf03bc33f8b4725562d8a05fc7870f1e1b5435291c105ba09ec1388bf31752148c5e94005810e003c06f842f01fe0fec96984bb0f0a1e1c3ed86d507ee001408983e10b3602fc19691c1078602341ed91bf045a10340bc8dcc817f2dac0e480a716e1001685083fb01da003c5ef8d65169a32d44b490e122f607c405f83310222048c002820f1ace098c11140ff81be10bc08c812b095203fc06f842f023204ac02080a7262501061a884a90646003c25d80250f0a1e1c17482ef214a01040868133034a166c09bd2a70ab20632099cb8f16ca2cd43c091eb04e201d45a3412b810e055c094812b0bce08543c382e905de1b5485591c118422fcc5d480758d0a01d2095cc23242e30bc16c84ce82530c8c0438af51616129c1a9802504f609c41748af315ee131c57d4119810e03542548119091a04a208cc3510952003c5a98b2316b2121c0018325074206a4095878481ab003c57c8157176a2fb42f3835304e2035408c81a481ff123425d87870daa03fa094c4bb0f0e1b540b540df810e003c22084bf0f0a1e1c3ed86d50252037c1fd92d307ee044c1f0859b01fe11045b5823716e216342eb86350bb1037e25f87870daa110406f848d01ff1a3c1e140df864612fc3c786a501be4c64177878505ba1104007804101fe04cc1388136826748f495385590e922cf43a3830881ff12a425f8785214247ac5af82d9046e0a22020cb1f009a010458940df897e1e3c35282dd0f0e021c0ab80df01fe2bd457d827123d62bda094c00f097e1e1c36a844102520fec5a68cb50d1e02fa094c4bf0f0e1b540438129026612340b5c68f148d04ce25f8785001e) (q (ReplayFast.packedGroup 6 0x23c711863b0d7a429c2f783b1153e0894956801106b6016203cc1d10f0e429436a87852142121c0408087001e077c7118079013e045c52187a5168e4ab48e4819680f307443c290a11c46121c5ab8a3310a62d2c19987a5069201649568b588083001419e90f91032121c043804100f2470436a8787097604d43564079800a0cf487c88190d16121c1bb808723da009c35684bb0f0a1f6c03c80a50f4a076a052c00105ae28c203cd0cf09422c12020c005010e003c02c80a5008201e425292ea808329340208aa2814b28cc57c83d116a102060b8800480a712a410d84ba80871acc8f740418952122417d401d95fe010c6084019824a019a002c019003a021c007800519a22ee465a84890952010453d8433097a1e1c852805319b21e0466940538032021c0028bb9095200746688489008229ec21984bd0f0a42841e88ca51df6336c8e48114800b00640438053000a4abc3eb872d0912020425d4005808200140298489003200740438c05159212a421984bd0f0a428413e8c79014a363c71180c8814b12a42448ac9086612f43c283d11a564ab416a8208810312942548c00800b0104064804100a6122400c8005010e12943c5856d010202dc0528ac308660f4425e8d250f0a3bec6e791c904d902960028f8900ca15343c5856d0d0a129400780470032074406787852142388c2448629157e361417181ed07a2071c2124081894a29445ff8099019e2fea029c019003a014c6e2800f1ac6370404f8dbe80e712a41c782e480a7006400e804100a6361c00c801d1b82021c5fe8ac107be36fc0e887a50f0a348c77d91c91b8d014e020801d0032021c5fe80c91c4642843c281d11b7d006602080c90032014c0208081003a029424484a90976003c040916500a612a400c8041003a029405380ab06a21e143c3878f21424294352815b2632030c177848900e603043c08343017503062448a8718820f448f58cae814f12240079165095229dc21983d1097a4b3402c8281018616cc6198e51259e33041d08cb2814b003c53f8cb919de097c3c08ce88103010406480a500a6029c0208019003a001419184a90156122408384bd259a1e3c06186a526320bbc0408343198e02ee61d91eb195102062548489020e12f43c290a1098204b4191878f0d4a4c64966800f008e0d4409d84430d0a3e242f681b7060e0a8c14d8127072a3c3c30a8a7d121e47a4040856304920842053c0410192006400e805309520294191804114fe09e46538efb19e202ac66291c90f0a074467440a58082032402984a9001e007400c8cb90912010453b8433097a1e1485084c107a2016477d8cc1026247246594073999a027c66340538082014c25280c880a7006400e8087177a01045248433001e2ed424484bd0f1e1a9416e8279176e2ecc02992ad178d014e1a9851f00e63de2026c431097d00fe253804c804b070c7014019807e029c00280c109520074002805300323944012816d04e20332012c0a504fe05b4012403f803a021c0538005001e00fc0608087000a003c252805302da02ec2198a4d01a3295404f8a5a8177118410c40199ca20062029c4f7000900fe5f18c17182a014c0e8878f0d4a09c416e803f17a1029e13f80a6816747243e740a78082032404386ad064a007400780a701660344070810d0175038657280a515e1034656d80a515a902ce0538351003a4d1400280d101c23d841388057156a2a54059806481c3019493e80c304f64ce423b8a7281a30d449a28add1ec209c40328ab3152602ce0e382f4814f00749a28087001e2974526835300ee293c0d2844b00e64b7203fcd83015636d202bc63d06a204ec0e884430f0a1d440d4927d034a112c96d83d507ae015c28e80d080a72f8c60a809f1835007600280530082021c00e405d813e2ffa029c00500a6003c043804100ba01fc9699151097501fe03f92d307c61e143c390a10fb6029c31e80b302763bdc870917b0e160f84062851d01a6454439384550191034e2b085a10e221ee2059c787214a2f7c602878117fd029e3c390a51ada376c3c08dce80ff4b4c1da8ac909161a7c1c840738c12166c0bf862e80a70104002808700a6007624e813d0039014e043805300e6029c05984a9001e017403f84bd086a034c37090a519ca32dc3c08cde81a712a403f81be81672efc5e384870bcd029e0398053000a021c00787850f0e1e3c85090a50d4a029c0e5805d22ca01fc059865109aa15b485084a906a2056c007805d22ca03e414093190396014c002849d087647543a383af054a01646198559237902ce3c2800f22ca340c0598cae814f1e1c852800f176a2efc3c083b5178901ce0298041000a021c5248a810952000c0078a770f0e42943c083b5150d014e13f8073001e010402e80a701a60324052867f04f609c45358a950ab216c40ee85d50c2e186c02940d3955600961a884a9064a0d94012927d04f609c417480c314e22a6c8f58aba814f0104064804100ba0d94053807309520c941f1800f013602ea052c09f014902ee1b2835115562b8c07581d10f0a06a41d140a780ba01cc1a884a9064a01040078aad15e2122c012927d04f64ce417480c314e647ac55e409f87d2074200ec09f1ca208e433f801d0bd21a4a039c27f0082021c0078a4d00ba295452d87810fae1cb40e880c880bb) (ReplayFast.packedGroup 6 0x452088d3370f490396086811101ca0162088d337010a044208ac68500ea05ca042c35b010a4c3a088c35b000a163c1a381bb017a2b94522807325b62ab40988abd080a29cc13a9257159504362078004820f09e460340ff88a6074207ac35f0c7a12a409d8487088614a498781a523d2183c06280d281e301645a3809f1681039654a80731461011606280c702121e1c244835f0c7a04ec191803f03f203c407a91df0f6603941c0869d0736062c381829b008903f6555803316ad02f6002867f0d26185c1d985af00e202f42a985d481f32b2404f8ac281c303240e884bd158610cc6df40d78daa035a06fd25d0009036e1de8ac281ab06ec00240cf8262388c3708e6d0daa4294308846315e103360e080b780da0b8a051c611009902263c38769089a0e545b34075828e17e42d2858f24720c3402080e31dfd019e12a804c80a304ec088404d85160d5c14940258bda05da00ece23026204ec19182e905160132001c171000a013c001400780b2485c6924003800a1e4405b80250006001c002801d0576376c0288dc6803b02dc0128005000e007400184a9091a12f43c382bb1bb63a340824025816e1984001801d0952001c012842f083e42843ed917b0016028c0bd8051886202446dd80d71b71009600e835f000612a4003848d097a037c488878701861b5403a859b087e49ac127400b86be42843ed822902b60f843a484dc8007001402780050f22007400282bb00ce02dc2548007028a002c01280510862380c6fb8d770112000a028c4a9028a01440ea8df0804b0a640288431004a37da05fc0591a92485c6aa400b80ce001c246808101da014c02c800b1a6210c469c4067800e12a424684bd0f0e1b54523808d259a030c06a405598420744613401d800a0074027c0db042610fc96585b301c1007600e8791000900760028167003a02dc6028007091a0aec9698bff009e05245ef404f824a019c600401d819a001c00281670576007425284a702ea007c90b8bec803b00140b382bb087e001c3238145003a016402a81d5009e10c45f14055891a12f4044827517da01545d0401d8c8e051490b801d017e10c460a40cd800a059c21f82bb01fa30bc5ec8c1b1842129c6088007000a10c420e8beb04ea3bf45d740c18f0e1e3c05d86d50d4a470416e8da8817f115c193848d027212f43c287870f1e1b54352909723820dec5e98c230536030205dc32d0f0e39143c740b1894a15ec1f984508087129c246804280732fb401c84a5003d00e661781d517d9001e0b6800705760012003c171000e2dcc0b38afd06be001401c843f16ce1e445b4843104c22444061859b084e1d240c4824f167500e624280cd266d001e21f8171000a1e4406784a9266e00e45bf8b89016e10c45cd84bd259a1e1c3c780c3214a1a940f09251055617b42b680b1042616cc0038389017d02c65cd8b8916fe10c45a480bb01620ffc5ac4039800a1e4499b843f007203be2d9818901b649aa01cc0cf000a1e4405b803900a62cfa01cc43f02ce03e402a803908622cf413a8b14807312a4077803881f32df407f8b46819f001421f8167161602dc58480cf15ee084c2d980db259603861b4846f254e064c05f40cf82ce09d457980558ab20152066c59102a903061ae863d043d00e602c8b4715ee2c3c177803881772dcc5a48275163d00e625e83f90555001e58f803905de001c5ac40b783460012058c48b0c760d44254813b06464b3425e82490f0e1e3c38190a50d4a02c414e9318814f0bbc054409b86d24afa049ced902a1023e0a08294810f01646874081843a001200fc299003d003614c800c80ab0d4c02a4053869e06a2026c35503ad01061a39230802310cc971905c800b0014008804122ce33dc0268041002202045408053010e2efc1e68cf480a700440438041177e020454084a9001e32ec002881919d2122421984bd0f0e1b540b7825d165901360b78b2c80830044002804d010201040b7809b0952121c002808f0976432c3c38321214a014c049409b8952121c002800f14ee32fc59183350842072c02c836321960c1400187850f0e1acc8528cc10ca615b40f74041800a05bc008804d0102121c04d8040814b10cc971409b802201340408005067a432c047c4a9090e12ec3c386d5238228bc3d28b208083001440c833d001e29dc65c90cb008101ce1968052809b0044002816f010e00140078bb515ea485c8e08bc50daa20643c38bbd009a2eea008c00502de00440408005010e003c047809b014a12a403992ed25ce1b4c21a84332142072c6f3868b05ce15b46ee86f71a6101ce9898b8d00e6459c5c7407390d201cc21a8b76814b4c4c5f28b0325da1b548b3878702ea12f421a801c813729545718a3d05062a94195931300b6026c8b383b0813712a404d408f80220014043800f067a023c40c90cb014a12a405392ed25ce1b4c21990a1039634e2053d33717020f445a040a597ca2c0c60a81eb22ce308a047c0050d0e0cf40088081010e003c52a8aa5147a04ec195881921960c7400a8ad5152a1b4c04e820f06b63a2430a828b24b62ad2029c487024a014a020c3d100b10046002816f01020104008805a80f3433c0e48b08802302040208487010e003c25281d10f0a1e1c85086d5214a01e419892eb238207c439c814d149a2aac08e81230136)))) (q (q (ReplayFast.packedGroup 6 0x4b422a87cb0ea209b42f68561023500de002802f8056001a014c007000a084c02e80ed017a00a4086802b006e00e40988243005d00e605e8db51ac20ca412f86530ada0a041c48c70806f001c0028029021a00ac02e84a5017a0a6419180ab00fe027c6d5402b868a04f4015402184260da41c5806f004100a60028345027a001c014802b811616cc010402980ba05bc05e8dc71b2210cc120402184260da41c590c9038e0084038823a804b000c09e8007000a01740b0816f004a00a401580370072293452d80b90916293c308844a807301740158f61000e04f4002816102de009401b8029094a0d9401c8e8f01722acc02b8ab480730d9429e90a50c7a12945558aa50652194c3288057075100de5508a5101723d84557402b8052001c002816f004a01740b0813d017a2ab45788a5d159602e42458351260e2af2014c007000a05bc012816100ba02f424f83151eba2ab45268f6100362a7a012c1610052007c012805d01a2017403b835306460014003802b013e2ad491680a905de29aa015c05d000a001c075922d06ca0c8c53882ef007d00a600f8072804b007c02e80bd15e2027c572401f800e0574002401b893e084c1a2813d06d2023c1c58029015e01bc0e280e70055001e02e801f000e00e40b4801f00ea001425280070966009400d805901e207ac02a8d251a8e34e41a9807703661f9421d8d1b0b364a6c1b583f10242182410082e30a7600dc1f5809280eb0094003801b017a352402a8b4880bb000c06a4039804a001c00d80031462015454a40258072017413c801f00ba02241f1802500ea122c003801b01da00140dd809f0102129c4d9807b03c636e203dc32f06ba1e143c387db214a19ac33486510ca6167c2ce860b0be601ea044c007003603b400281bb00ea009404f80859b7e07ac5b5407584f201d407680050376001c00d80f716e201546e6407584f2001c00d802501da00140dd84a707f603843c386d500ea07ac8e08dbe80eb0fec5b48b7116d61a1422181470bda022202ec01f000e006c02e8075000600140dd8025000e006c04f835d016228f203ac647000601ce00280f903750176003801b000600140dd80591486015457140598d0a0f72012c00702d2001c00d8025003e016413c80030c8e0a6405e83b080b3001c00d8025000600140dd809f017a373a008c0bd0006191c02d84a5091637dc1d88011171d009600f8025000e006c002800300ba01640dd405d800e05a400280bd01ee376a012c01f000e006c001800503760094001805984f202f45728a4500ab035c8e04025803e009201cc169000d009605e8003000a06ec2528007003600940b480bd00062dcc99d8dc7091a02941e1402582d22b2a00fc161000f000c003801f004a2f6402c80050376027c5e94025800a001c00f8a4b017a2f6c02c840f01ee2bdc0f58bd0803f007c003802500720d7424580050376015402e859100e60ce418d868b06fe0c3411f808d00ea0ff436986d50fb61e1c36881e303a2365203ac4b515f501ce252807304f22ffc0e884150f0e1b44029407384f22bf202ec48b094a02fc3c287870fb61b4413c805306362fc40088afa80a7014c57e82e117dd01560dd84a5145a29540e8809f082a1e1c52686d1067e0a9c5274039804a007c00380bd1616308c32380050376001c05e809f00710096002801f000e017401280bd01ee015202ec007003e001402e81bb004a02fc3c287db0da201d47c0807317ed01d6002808506361a2c03a8bf6810b021413c8bde817f04240e88c14810b1e1c36a8279022500960dd8a2d14b63e043428a4d14aa00940a3405d8376007c00380bd14ba2c2c617805d183a2064083405d8b1e123425280bd086609e404b84bd180e1e1c3448b87184617b474383951825014e02e8bde803f014c00f8007010a00140dd925d000a129c31e80bf04f205bc0e88787214a1e143ed809f0886122c0028345017a31945fe8bdf251a17b4328911d060e0bdc1f240bf89160d7460a84330a3e18445f9827906362ffa042c005017a103c02ac0550f0a1f6c0a98073863609e46024053803e051400380bd04f2433a00fc007017a29741ae8a55000a06ec05e8a5d081e296c245834503a2027c3c38529149a4294308816f149e4a342668a50801b0cbc31e84a902761e143c387db02fa4294335866900d21944307860b0ab617cc1c64007801a014c00f8085017e01cc5a08d470066001c00281bb06723d840048d1a80e7035402c807301e102fe05e80bf1691021600f800d00a64c4c3d2401f80a6003400f8059152a2a6c90b8a30803f0034029801f2626021200fc4a9017a0ec45728a4515e2003c19f801f084207447118787054e2af2029c00d00a6037c02d80ff010205bc02c929901ca0d7c08a8d39128a34946a3843304be135453289110a3e15cc2b785f10a3a0e3208ac05906be18f4254813b01ea110c04f91e9261e4b6c29481a51a561584096860f0c16011207fd2990f49039694c80bd0f4a01646aa809f1a91014e006805b01ca03fc0b7805281ff016454a809f1535014e1b280ff00a62b0a07fc0ff00b5039602d8365017a2b9454e8af1000a027c0e8835b068a2ab43c392db214a04c455e816f251a1334565400d801a20640728172822302f42468487171d039606f800d821a00140728111001a) (ReplayFast.packedGroup 6 0x460028065038e187c17140078006001400380111c2a3dd40018323095a4ab40558db08023058400180051df60c8c61684ad002202ac6d9401180063bec5778f4b093e0c5400d40078006375c77d8dd8800b000c002801102de001a014d1270ca1001e0018005000e01f40018005000e00a4542802f800609c4563402980062b1c00182751dfa29ba012cf6115dd008600182568023021c03e8a98801b000c03e4007800635a40018279155100160b08003000a001c0064005800600340088351095a04ec002863b0042253c6a284430bea12440128d5305be1e0413f8d1f0f9e1f5465690a10fb61d443b581631c7a05641f0870b089a38b406380c5025a1584307860b073234f2012c003000a00340108d45000617d4248867f05be3eec68f4021801a09e4008c003002200340028ae1153207345774011801a00140018a990c7600747df8ab8800f001c5eb400d82de000c0028c0300062b1c0018dcb000634a419d8780800b000c008800d000a35442078e7c8023000c54c800d80060014006800504f2000c0028a5902760044577863d1f121e2c032840f0bfe15f45428021157204c430882e903c900860018a85019a007e13d8a6e80230764007c00304e22a12006c27915d9001e13c8a58800b05bc0018dd7158e34a424f868501f64602001c007000a003c82480050006003c0038063006d00160018007000a00a40128007000a00bc006801f20920cd4246805d094a0014008800700420d4c0198281174200e43ef87e30daa1cb410b814c80731b44154924317b900861e2805d0022001c1228bdf01ea359200fc02500ba007c3c2857a803f00440178aa106a601742528007000a084c3ed86d125360aa454f86090b360da48e4809b04d249b40108a4c801b0014008800d000e007c6b580fd20922faa017c025000e001400880bd155a35b4019904917d900960038005004a00a619c90ca804b00440068a33169a007c0798281004a10d45a74025801a02f40088b5900ba001400382451ef239642cd8611099100460018010804303741294011801a001c05e80292626004401084a709761e143c3878f0fb61b543528025065a01741e191c10da202341ba800500d242ac2b6806121a63622012c00d00524c4c01084a709761e1c85287850fb6004408b86d100b900860088029007202f402e803b004a0412008c00d00524c4c01084a709761e1c36a802f23820cb40038005007a00441a9803f034a02ec177859b2452324201ec007000a084c0069313094e12ec3c383690672010c862816918410046002800d00524c4c01084a709761e1c36a802f00ba470419690a50c7a001c160801107c6373403490a709e60b6c34d8052805f0084014800d2626001c002805d007a0c8c1a9803f034a0bbc2cd9229005d00f60069313094e12ec3c28007007a2dac8e48169160500f60068007017a07245b891c902d201e2010c029001a001c05e83b10072017401d81050502131c010403b8072001c05e800500ba0ce402a857b057e383201cc00d017a2e3c5cd809f00b900de0068172804b0c8c0068111094a00941a683a68053004407b8004802300340039337003e016c25284bb0f0a1e1c3ed86d5214a0044368800500520c8c1a9803f034a0bbc2cd80372452030408b4037805e015405d8c90805f003458b809f163900a6003801f001a4cdc02d84a509761e1c36a8011000a084c3c287db0da2429405e802f06c600a419c81170d6643140b48152805f016c008800d01b6021402a809f16e100a602d86d5002242940068007000a0ce48e4816903f6077c86281eb00aa37d2008c00d017a0fd404f8010804b003405e8b6500aa36aa010c00d017a2c7c02a8c92801b00940038005001a00840188029000a058402e810d1e6a00bc01b8039086610d4604403986a6129400382130a3e12f4308878717ba2fdc85284d5050215b41c48ba2806f00bc0148353000e00140b0810d1e6a084c1a2803717c610cc140891124862e8201bc13d006d00be014805d000a05840868077005e2fdc04f8bf28053037c0144037a3ce00f423a402982c2017401b816f017a2ff4632910f021100860068161017a008406f8c1c8043003402e84a5000e00140b08213004a02f42448433097a1e1c852816f180e008461784d50ada00a45f6838905e100a60b0805d017a027c6114021817a0034003800502c2017424484a5004a10cc25e816f180e1e3c3528345027a127c18b8459059e143c050828100422ec45fc82a105ba2fb2006c007000a00c402e8025001a122424380291ec2366c0128039001a00a40028007245a0a0401d403982de00941ef800c8053003405e8286801b04ec02e84a5000e001410983450102091405e80290c7a0d7c7b0853d0ed200dc01c810d008a3de472c92cd097a00342cd851d0c16030c062878504d24284185917b025a11543a8856101a616843d9828d0d3a18541948d5f13420e0415c80d9072e0af2022c03700ba00a47b08433086a364a006c05d1ec20d7c31e813b094a020400382451ef2396496684bd0a3a182c3c2800d214236848bd812d08aa01142b08750807300dc002800700ba00a429e876906be3d8431e813b094a084c12280bd081e05bc4c48d87019610cc08482610a3e24443c2800d018e0314307860b21421acc6ab917b0616)) (q (ReplayFast.packedGroup 6 0x21201ac0bb02ce03640398035009e3bf401c4073817603640278efd008609d4039403581b210fc0278efd1d1a1f7c37087310e160f848bd90e1055618242cd80c304a20b2c213803501f102ee0b88051022a05c4015816d0102059c05d80d9009e3a340c8805681b305b40b88115000e022e040802b0152485c06c400782da001a01cc10704ea022a01bc053007200da08cc27500dd000e00184f4822f000c1b341158006053a089c00323fd04460018e5c821f000c55c410d80062a62084c0031959041e0018bd6820b000c6a840ff80062e5a07ec003158d03ee0018ad881f3000c68f40f580062d82079c0031ab903c60018d9e81d7000c6cc40e980063632073c0031b6103960018db281c3000c57040df800637ca06ec003183d036e0018da681b3000c6e540d78006351206ac0031c11034e0018e0a81a3000c6f540cd80062e42065c0031c1d031e0018e10818b000c60740c180062c1a05fc00317e902f60018be88177000c60140b980062962059c0031b8502c60018dbc815f000c65e40ad800635d2055c003155102a60018d68814f000c6bf40a580063602050c0031509027e0018cfe8137000c66b4093800633ca048c00318bd023e0018c52811b000c61f408b80062eb2044c00318ed02160018c9a8107000c598408180062dba03fc003173101f60018b7a80f7000c5c2407980062d5203bc003171501d60018a4080e7000c64e40718006323a037c003163501a60018a6e80cf000c63f406380062bb202ec0031689015e0018d2880ab000c6154053800637b2028c0031bb101360018c2c8097000c700404780063852022c00315dd010e0018d52807f000c6f7403d8006377a01dc003159d00de0018d708067000c69a40318006338a015c0031bad00a60018ac715720ba455440258ab21a1490f401d81da0042005c61106b6014403384d8800f000c0a7800b003a383c33f816718563eec00183510cfe053c6bf80071b62498414581311c46182437181dd0e320b440d6923d035d0076001800b0cfe007415d90e5197a09c4043401d8006002c0b3925f0c7600745c88b07000619fc15d8fbb21ca1a4c5988b61168a1824174802a803b002c0b380030cfe00940148e05183e00747dd8da6803b000c194863b051600741068d45046a33ca014c0030cfe4acc15d8fbb19f22f0c8c68cca804b000c33f82bb21ca02b41be8cec8017000c0a78025001635fc7078b971c2a37fc70484ab02ce30ac01991c10da600dc16a84e51aa1002e001802502ce002c6c08b551af235d45f484ab08821e4465e80290061002e001814f0456000c21f816700762e445838b8b095606843c08b6100161f3a01dc003087e00940b392171c0a307c6f984ab03421e446d38cf30053002c11e40258006053c0148b971c2a0094001814f1afe383c2558e0900664704369843f001500a60b38003029e47641158003005200ec01e8283242e33cc647804f04ea351201ec003163609ec13a8b31009e2d1201dc00316aa317c13a8283010e013c65e4029800610fc1f192a7247a15643ba80ef0e9200f401c8437007608cc5c88879160e2e2c08f8028807b000c5aa8be91ae2021c1848091032100ee00192172156307c0c88d448073000c5bd92171bc900de001814f1936012c13d8cfe8067000c6bf8007063236c2018c0031af22fa47b08d5c805b12ac31e8139093208f414190a10fb645ec870870b07c2183c22a87510106034a015c13103c900960b38c2a8047000c737401f8006335c3118ac68037000c7408003158e2a141388a98802300140c1400780064052002c003000e01f40b08003000e00140748a59157200947288004800f000c003800502c22fa455480111aba3d847288d808023000c0b092ad02de2fa46c08d691c82000c9168e34800f05bc00180110036001c002801f00460584018803900060014003801b0022007c01180310055008e011802d1ca205840018bf5178630642768c2c805b000c015c32f095a00f2011c00302c208d40118c2d00ee2fd2011c003065e12b4055828118da000c0118185046a12b419780ab1b66367c4cd81611d0a022c016810f1b4e00a624a84ad027618ec22185f50f021f3c3ea90a10fb61d443b58159253611341eb83d5025e183c3058398803f004400d800700062ae4197816100662962008c0050036004400f84c704fe000c0188028803f000c00280110062131c00d801f15090046002801b000e00440158036807309fc5e140378b6609fc0018281048e30fa008c003000a4ab4577816114b22b640088a8501664aba008c003000a058452c92ad15de47641b4832f027a0d14109838b0022029c5374033895a02aa014c281187d006e001801b000a058460180031b1a0a2c7288dd90006454c10390d1035a48f200dc0030036335c0028ac7000609f42638c768037000c0038005046a00c46ec8dc3092a006c6c680290bea372a014c32f0051006e0158004802348a40dc841900dd001e0018005000e006c0088aed006636c40d08f748067000c2638f128023006c0038005002200e40b08047006e01942a6803f0c5e000c019803a807f153470f403d815600ee13f8cca807305740024037800629640d08ab88037058400d40338006184418c804d21a206b4101401b8006006c6c68c031ec2001a00dc0031bae) (q (ReplayFast.packedGroup 6 0x3b6400190490105000e07680050a9616dc0018015004e00a4080809709b61b4c3ed80c90da20092014c0ed000a152c2db8003002a009c2bf80610e621b540834003822601fc025800303e50096079921701b5008e0b4801b00463b640768005015216dc074828b0a9601441ac8015010204e4085803901661c14102402382d2007e82480ed003d008621f80ee803705b400840178922126403b400f8112015c137809a8013045c08482750119001e27d80bb000d00160068001801200140004007800e02c40b8803b001e01f400b80950662006c37086d507fa081402988190079006e00d868b02d203140b8803b1cc600cc1b1909e8037459c01f4017801600c2007c017000f001c008800f002a014a007c0070c8e00ec0068036800f04540b3800701d605b403e80d1001e03140298271006600b4956803e800f001c068400f806a00c2003c167018a001c00786e1214a006c019827500ce3bf41388030803704540298f61007e059411a803d255e00c200bc16f01610056323801324b6005408a8010802b04540b980150b1e04542be858706d602dc100805f0382005a00ac78b0d0a005492d85d50ab2016408a8016802b191c08a8013002a15342ac806524b6016400bc01f0011005634280170bba191c009925b0b0e15f4036858f022a1a1431b80150035005e00b85f90bfe038a00bc5c30f161a143238b87022a004c20d91cb02e500562ff82d2801f388c062400b8d1605bc00b9167001e002c19c90cb002a010a007c00b067247b4009816922ce003c05f80e51cc60e7c91c86e1004603c2007d167001a002c19c91ed002605a491c8021017a0294731800f0dc2008e15b83ac8043002c0b48021009a031c8c680d280430054005c02101da002c008916700fd00860b8816f0011002e19c91ed002618ec0b480ed001a004406080f500f20cbc865805d0016033200ac33923da004c0b4814502e200240068023004202f48659239002a021a011c14502d20ce48f681710012004c06e90cb2472035c00ac30d002a0962010c33923da004c19a8169238200ac09285f50da61b5c2b690a10e2a432c621818705620a2c05f8e6301f100560a2833923da004c0b4856d0b22005400bc17100110056006800f005603741cf80de801f02f41cf80ac801300240b4800f002a03f4087801700520bb477e8068802f01d4004800f002a005c022810f01fa0d34193837b0e5e1f6c1564017846a02d40c78419018500560048017001e0d1c00a836b02ba163c34290df08ce057c01280d8802f018c007800900ea04fc055921701c100560b48008801f0284004800f0a9604340b4802e801f0284004800f02d203f400a84c700450056022801500ea043c050800104621b42007c009021a05a4007400985f2011401080fb017201d40b980410012011c050831b002d011e0318139002e0d841f681bd0155002603a802101f602e417c804506be05cc02080470d160cd41bf830b061a012407080090142027439c820f0aee1192004c0b9008a0d7c0238009021e191c24b80cf000101260b980750172010417c8045004203ec1af80470012043c19a863d0156002c000404782720ce419b80a1053e02aa020c173004203ec03a810d06c60ad4031868b03fe101c05580a125660382007c00f01f9008617c80208057470486381fc804305cc01080751032018c05580e10032016a010c1730d16102408781730172011403580e10206016a009c021002a004c006802b068e011c3448ba50081011e00a80ed0042004c015815d01b100e601c80a9064e01e201cc323065a0202015c0ed003e0cf486580388027008400a802b008e058407680f7096608b4024916325ae004c8c34047802a03b4010802b10320262015c02b00420054023868904d6156402c923d21c6082c047404781da0262015c015004205a402c80ed0d36006a010c015004205a4013c02b004e09e4082402780560084824827f013d00860768055013205bc07f80e70042029c065918d01a900860768020802b009c00a806301ce19fc023816700aa3d840654027802a005c03181430056041401a8271013d005e00a817100c5005600a8059022a206407d810f0142009c135816f021a01d40b48355041e04e419880b9002e011431e84af0e721b4c85087db0c2a43848bd82cd09c1009e08a80a1021e02ac0b7807502720cac08a881901f60cf4344903f021a009c10780450e7218f491a402384f601a200ac115021e1a14008802300523e0411780a101c20e9407d801500f613bc01d4023822a03f400880750d0a04540a280230156013c0a385ed032a0382027c28b009e1a1408a819f055e0382027c115014205141a6801500f639a403980e080471a1408a8f81009e08bc07080fb002a01ec1d2803b072a405a00fc023003d022e006808a813300440b9407b80f603ec04e807480f7026404a807a8223021c13c80a8811f00c41398032807300e4084827d011d00e61398038821718f431d8046820f0c9c327814b015a049406f4101816602b417480f081b30444061c0fd021a09d403440bb81760c240d8810081770c2405d83c70772400a05dcffd078241ea039c2e90516042a027c00d013e0454050403984ee023201ac2bb01b205b405d8035009e3bf408c805c806b02ec01a811501b2013c77e810504ea) (ReplayFast.packedGroup 3 0x6000401a80050016001c004400b8006008400040078006000421f923d254e156400340098012003a002c1710002000e0768011000a00340058003002a016c00d827304fa005c0428013098e041200bc0ed000a005c00c8091017a021c03c923d25aa06e4369851101e5006600c806f00ba030491e8e51035a06e403f80a301e9006670c86d32142006403880dd01ae48f471181b901b5006e0578093013e006404140078e92001a006c0ed0132000e0b4800304f2007400a808a8007000c0068111003a005402e8105242e035a001c169003e008c13f81690036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34821 : (runProg 6 (evenMask 217) (s34821,get4 s34821 0) p34821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h24 h60 h64 h76 h80 h103 h108 h120 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R Z6848 u68 68),(R u1 Z3 1)⟩,⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4666 u106 106),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1966,(R Z5262 u107 107),Z1966,Z1966⟩,⟨(R u124 Z2985 124),(R Z5810 u112 112),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4182,(R Z7740 u64 64),(R u1 Z206 1)⟩,⟨(R u24 Z1218 24),(R Z4806 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2326 109),(R Z5380 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3297 124),Z6090,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u24 Z372 24),Z4316,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1484 93),Z5064,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),(R Z5502 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,Z6380,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R Z5158 u106 106),Z1659,Z1659⟩,⟨(R u120 Z2764 120),(R Z5646 u112 112),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3741,Z6586,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4016,(R Z7106 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z1098 24),(R Z4707 u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2023 103),(R Z5296 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3038,(R Z5960 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z281,Z4206,Z281,Z281⟩,⟨Z1317,Z4827,Z1317,Z1317⟩,⟨(R (R Z2381 u106 106) u112 112),Z5418,(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,⟨Z3333,Z6148,Z3333,Z3333⟩⟩,⟨⟨Z476,(R Z4348 u107 107),Z476,Z476⟩,⟨Z1500,Z5088,Z1500,Z1500⟩,⟨(R u49 Z2588 49),Z5530,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3587,Z6420,Z3587,Z3587⟩⟩,⟨⟨Z927,Z4505,Z927,Z927⟩,⟨Z1736,Z5195,Z1736,Z1736⟩,⟨(R (R Z2810 u39 39) u56 56),Z5678,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3795,(R Z6628 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,Z7496,(R u1 Z44 1)⟩,⟨Z1146,(R Z4763 u112 112),Z1146,Z1146⟩,⟨(R u120 Z2072 120),Z5325,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6006 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z299,Z4246,Z299,Z299⟩,⟨Z1360,Z4850,Z1360,Z1360⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5442,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3395,(R Z6204 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5108 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z5558,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3639,(R Z6504 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z971,(R Z4535 u112 112),Z971,Z971⟩,⟨Z1825,(R Z5216 u107 107),Z1825,Z1825⟩,⟨(R u120 Z2868 120),(R Z5719 u107 107),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3852,Z6696,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R Z7585 u92 92),(R u1 Z104 1)⟩,⟨Z1193,Z4785,Z1193,Z1193⟩,⟨(R u45 Z2299 45),Z5350,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z6046,Z3211,Z3211⟩⟩,⟨⟨(R u103 Z342 103),(R Z4276 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z4884 u106 106) u112 112),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z5467 u100 100) u107 107),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,(R Z6262 u75 75),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4419,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5133 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2693 49),Z5597,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3690,Z6550,Z3690,Z3690⟩⟩,⟨⟨(R u24 Z995 24),(R Z4596 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5237 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2895 49),(R Z5759 u100 100),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3883,(R (R Z6805 u64 64) u68 68),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R (R Z6855 u64 64) u68 68),(R u1 Z11 1)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4672 u106 106),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1972,(R Z5268 u100 100),Z1972,Z1972⟩,⟨Z2999,(R (R Z5845 u106 106) u112 112),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z232 65),Z4187,(R Z7767 u64 64),(R u65 Z232 65)⟩,⟨Z1254,Z4812,Z1254,Z1254⟩,⟨(R u45 Z2331 45),(R Z5385 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u120 Z3305 120),(R Z6099 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z388 80),Z4322,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1488 93),Z5071,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2554 113),Z5512,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3545,Z6392,Z3545,Z3545⟩⟩,⟨⟨Z894,Z4469,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2772 120),(R Z5656 u106 106),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3761,(R Z6598 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4028 u107 107),(R (R Z7216 u74 74) u92 92),(R u65 Z31 65)⟩,⟨(R u24 Z1108 24),Z4731,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2027 103),(R Z5302 u107 107),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z5974 u68 68),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z287,Z4212,Z287,Z287⟩,⟨Z1327,(R Z4833 u112 112),Z1327,Z1327⟩,⟨(R u45 Z2386 45),(R Z5424 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z6156,Z3351,Z3351⟩⟩,⟨⟨(R Z483 u12 12),Z4363,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),(R Z5092 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2602 113),(R Z5537 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,Z6432,Z3595,Z3595⟩⟩,⟨⟨Z933,(R Z4514 u100 100),Z933,Z933⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5201 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u120 Z2818 120),(R Z5691 u106 106),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3811,Z6660,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R Z7516 u92 92),(R u65 Z68 65)⟩,⟨(R u24 Z1151 24),Z4769,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2146,Z5329,Z2146,Z2146⟩,⟨Z3175,(R Z6014 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z308,Z4251,Z308,Z308⟩,⟨Z1369,Z4857,Z1369,Z1369⟩,⟨(R u49 Z2495 49),(R Z5448 u107 107),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3424,(R Z6216 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z689,(R Z4396 u106 106),Z689,Z689⟩,⟨(R u93 Z1536 93),Z5114,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5571 u106 106),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3645,(R Z6516 u92 92),Z3645,Z3645⟩⟩,⟨⟨Z982,Z4547,Z982,Z982⟩,⟨Z1834,Z5222,Z1834,Z1834⟩,⟨(R u120 Z2874 120),(R (R Z5732 u106 106) u107 107),(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3861,(R Z6712 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4161 u106 106),(R Z7689 u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1198 u88 88),(R Z4789 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2314 109),(R Z5356 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R Z6059 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4293 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1414,(R Z4892 u107 107),Z1414,Z1414⟩,⟨Z2522,(R Z5474 u106 106),Z2522,Z2522⟩,⟨Z3488,(R Z6280 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4425,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),Z5139,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2720 113),(R Z5603 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,Z6560,Z3708,Z3708⟩⟩,⟨⟨Z999,(R Z4603 u112 112),Z999,Z999⟩,⟨Z1936,(R Z5242 u112 112),Z1936,Z1936⟩,⟨(R u113 Z2933 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z3947 u106 106),(R Z6812 u68 68),(R Z3947 u106 106),(R Z3947 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4003,(R Z6903 u74 74),(R u1 Z18 1)⟩,⟨Z1065,(R Z4687 u107 107),Z1065,Z1065⟩,⟨Z1976,(R Z5275 u100 100),Z1976,Z1976⟩,⟨Z3018,(R (R Z5856 u107 107) u112 112),Z3018,Z3018⟩⟩,⟨⟨Z256,Z4194,(R Z7807 u64 64),Z256⟩,⟨(R u93 Z1286 93),(R Z4816 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2335 45),(R Z5401 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,Z6118,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z408 1),(R Z4331 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),Z5075,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2558 113),Z5519,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3555,(R Z6400 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z907,Z4480,Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5178 u107 107) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2776 120),Z5662,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3765,Z6608,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4043,(R (R Z7256 u64 64) u74 74),(R u1 Z36 1)⟩,⟨Z1127,Z4754,Z1127,Z1127⟩,⟨Z2041,Z5313,Z2041,Z2041⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z5986 u68 68) u92 92),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z291,Z4220,Z291,Z291⟩,⟨Z1332,(R Z4839 u100 100),Z1332,Z1332⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5430,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3359,(R (R Z6172 u74 74) u75 75),Z3359,Z3359⟩⟩,⟨⟨Z531,Z4369,Z531,Z531⟩,⟨(R u29 Z1508 29),(R Z5097 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2612 113),(R (R Z5544 u100 100) u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,Z6440,Z3615,Z3615⟩⟩,⟨⟨Z957,Z4520,Z957,Z957⟩,⟨Z1789,Z5207,Z1789,Z1789⟩,⟨(R u120 Z2822 120),(R Z5700 u112 112),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3818,Z6674,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,Z7531,(R u1 Z90 1)⟩,⟨(R u24 Z1158 24),Z4773,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2159 u44 44),(R Z5334 u107 107),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3181 u64 64),(R Z6022 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4258,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1381,(R Z4866 u100 100),Z1381,Z1381⟩,⟨(R u49 Z2502 49),Z5455,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3430,(R (R Z6232 u64 64) u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z712 80),(R Z4402 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1556 29),Z5118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2663 124),(R Z5579 u112 112),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3661,(R Z6528 u92 92),Z3661,Z3661⟩⟩,⟨⟨Z986,Z4552,Z986,Z986⟩,⟨(R Z1844 u44 44),Z5226,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2883 120),(R (R Z5738 u107 107) u112 112),(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨Z3874,(R (R Z6755 u68 68) u74 74),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4165 u107 107),(R Z7699 u92 92),(R Z163 u12 12)⟩,⟨(R u24 Z1203 24),Z4797,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2318 109),Z5362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,Z6068,Z3259,Z3259⟩⟩,⟨⟨(R u24 Z356 24),Z4305,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1434 u12 12),Z4903,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2526 49),Z5480,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,Z6352,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4436,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1594 93),Z5146,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2743,(R (R Z5612 u100 100) u112 112),Z2743,Z2743⟩,⟨Z3718,(R Z6567 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z1003,Z4619,Z1003,Z1003⟩,⟨Z1945,Z5249,Z1945,Z1945⟩,⟨Z2953,(R Z5788 u100 100),Z2953,Z2953⟩,⟨Z3980,(R (R Z6830 u68 68) u92 92),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4009 u100 100),Z6992,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z4702 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2012 103),(R Z5280 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z3029 124),(R Z5875 u68 68),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z263,Z4198,Z263,Z263⟩,⟨Z1307,(R Z4821 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2339 45),(R Z5407 u107 107),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z6132,Z3325,Z3325⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4336,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1496 93),(R Z5082 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2578 49),Z5523,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,Z6412,Z3575,Z3575⟩⟩,⟨⟨Z923,(R Z4492 u107 107),Z923,Z923⟩,⟨Z1730,(R Z5186 u112 112),Z1730,Z1730⟩,⟨Z2785,(R (R Z5667 u100 100) u112 112),Z2785,Z2785⟩,⟨Z3773,Z6618,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4048,(R (R Z7344 u75 75) u92 92),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R Z4758 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5318,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3105,(R Z5994 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z295,(R Z4232 u107 107),Z295,Z295⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4844 u112 112),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5434,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3382,(R (R Z6192 u74 74) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4377,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5103,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2616 113),(R Z5552 u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,(R Z6494 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z967,(R Z4529 u107 107),Z967,Z967⟩,⟨Z1819,Z5211,Z1819,Z1819⟩,⟨Z2831,(R (R Z5710 u100 100) u106 106),Z2831,Z2831⟩,⟨Z3824,Z6682,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4140,(R Z7545 u64 64),(R u1 Z100 1)⟩,⟨Z1186,(R Z4779 u112 112),Z1186,Z1186⟩,⟨(R Z2210 u44 44),Z5340,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3206,Z6030,Z3206,Z3206⟩⟩,⟨⟨(R u103 Z335 103),Z4270,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1401,(R Z4871 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2510 113),Z5462,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z6254 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R Z747 u16 16),Z4414,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5126,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z5588 u100 100),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3671,Z6538,Z3671,Z3671⟩⟩,⟨⟨Z991,(R (R Z4568 u100 100) u107 107),Z991,Z991⟩,⟨(R Z1894 u39 39),Z5233,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z5746 u112 112),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,⟨Z3879,(R (R Z6795 u68 68) u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4169 u112 112),Z7733,(R Z167 u12 12)⟩,⟨(R u24 Z1209 24),Z4801,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2322 109),Z5371,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3291 124),Z6082,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4309,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1472 29),Z5060,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2530 49),(R (R Z5494 u107 107) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3503,Z6364,Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4448 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1611 24),(R (R Z5151 u100 100) u107 107),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2757 u56 56),(R (R Z5638 u107 107) u112 112),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3733,Z6578,Z3733,Z3733⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z4652 u106 106) u107 107),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1950,Z5257,Z1950,Z1950⟩,⟨(R u124 Z2973 124),(R (R Z5802 u107 107) u112 112),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z3984,(R Z6839 u68 68),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3994,(R Z6850 u68 68),(R u1 Z4 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4667 u106 106),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1967,(R Z5263 u112 112),Z1967,Z1967⟩,⟨(R u124 Z2987 124),Z5816,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z207 1),Z4183,Z7742,(R u1 Z207 1)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4807 u107 107),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u109 Z2328 109),(R Z5381 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3299 120),Z6092,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4318,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5066 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),Z5508,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,Z6382,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5159 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z5652,Z2768,Z2768⟩,⟨Z3756,Z6588,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4022 u106 106),(R Z7144 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z1099 24),(R Z4708 u112 112),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2024 103),(R Z5297 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3043,(R (R Z5962 u68 68) u74 74),Z3043,Z3043⟩⟩,⟨⟨Z282,Z4208,Z282,Z282⟩,⟨Z1321,Z4829,Z1321,Z1321⟩,⟨Z2382,Z5419,Z2382,Z2382⟩,⟨Z3337,Z6150,Z3337,Z3337⟩⟩,⟨⟨Z477,(R Z4350 u112 112),Z477,Z477⟩,⟨(R u29 Z1501 29),Z5089,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2589 49),Z5533,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3589,Z6426,Z3589,Z3589⟩⟩,⟨⟨Z930,Z4507,Z930,Z930⟩,⟨Z1737,Z5196,Z1737,Z1737⟩,⟨(R u120 Z2815 120),Z5679,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3799,Z6654,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4127,Z7497,(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z4766,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z5326,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6008 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨Z1363,(R Z4852 u106 106),Z1363,Z1363⟩,⟨(R u49 Z2490 49),Z5443,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,(R Z6210 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4388,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5109 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z5566 u106 106) u107 107),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3641,(R Z6510 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z972,(R Z4536 u112 112),Z972,Z972⟩,⟨Z1828,(R Z5217 u112 112),Z1828,Z1828⟩,⟨(R u120 Z2869 120),(R Z5720 u112 112),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3854,(R Z6700 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R (R Z7587 u64 64) u92 92),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),Z4786,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2306 45),Z5351,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3228,Z6050,Z3228,Z3228⟩⟩,⟨⟨Z343,Z4280,Z343,Z343⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4887 u106 106),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u113 Z2518 113),(R (R Z5468 u100 100) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,(R Z6272 u75 75),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z805 80),Z4420,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1581 93),Z5136,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2700 49),Z5599,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3691,Z6552,Z3691,Z3691⟩⟩,⟨⟨(R u24 Z996 24),(R Z4599 u107 107),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1924,Z5238,Z1924,Z1924⟩,⟨(R u49 Z2902 49),(R Z5760 u100 100),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3885,(R (R Z6807 u68 68) u92 92),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4000,(R Z6857 u68 68),(R u1 Z12 1)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z4675 u107 107) u112 112),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1973,(R (R Z5270 u100 100) u106 106),Z1973,Z1973⟩,⟨Z3011,(R (R Z5846 u106 106) u112 112),Z3011,Z3011⟩⟩,⟨⟨Z244,Z4188,Z7770,Z244⟩,⟨(R u29 Z1255 29),Z4813,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2332 45),Z5388,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6100 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u80 Z394 80),Z4326,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1489 93),Z5072,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),(R Z5514 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3546,Z6396,Z3546,Z3546⟩⟩,⟨⟨Z903,Z4470,Z903,Z903⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5173 u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2773 120),(R Z5657 u107 107),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3762,(R Z6599 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4031 u112 112),(R Z7248 u74 74),(R u65 Z32 65)⟩,⟨(R u24 Z1111 24),Z4732,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2028 103),(R Z5305 u112 112),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z5976 u68 68),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z288,(R Z4216 u100 100),Z288,Z288⟩,⟨Z1328,Z4836,Z1328,Z1328⟩,⟨(R u45 Z2394 45),(R Z5425 u107 107),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,Z6160,Z3352,Z3352⟩⟩,⟨⟨Z524,Z4364,Z524,Z524⟩,⟨(R u29 Z1505 29),Z5093,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2603 113),Z5540,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z6434,Z3596,Z3596⟩⟩,⟨⟨Z934,(R Z4516 u100 100),Z934,Z934⟩,⟨Z1765,(R Z5202 u107 107),Z1765,Z1765⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z5692 u106 106),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,⟨Z3813,Z6664,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R Z7517 u92 92),(R u65 Z71 65)⟩,⟨(R u24 Z1152 24),Z4770,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2156,(R Z5330 u100 100),Z2156,Z2156⟩,⟨Z3176,(R Z6016 u68 68),Z3176,Z3176⟩⟩,⟨⟨Z314,Z4252,Z314,Z314⟩,⟨Z1370,Z4858,Z1370,Z1370⟩,⟨(R u49 Z2497 49),(R Z5449 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3425,(R Z6218 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R Z694 u16 16),(R Z4399 u107 107),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z5115,Z1553,Z1553⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z5572 u107 107) u112 112),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3649,(R Z6518 u92 92),Z3649,Z3649⟩⟩,⟨⟨Z983,Z4548,Z983,Z983⟩,⟨Z1837,Z5223,Z1837,Z1837⟩,⟨(R u120 Z2877 120),(R (R Z5733 u106 106) u112 112),(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3866,(R Z6722 u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z147,(R Z4162 u106 106),(R Z7691 u92 92),Z147⟩,⟨(R Z1199 u88 88),(R Z4792 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2315 109),(R Z5357 u107 107),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z6060 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z347,(R Z4294 u112 112),Z347,Z347⟩,⟨Z1415,(R Z4893 u107 107),Z1415,Z1415⟩,⟨(R u49 Z2523 49),(R Z5475 u107 107),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R Z6288 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z811 80),Z4426,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1591 93),(R Z5141 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2731,Z5606,Z2731,Z2731⟩,⟨Z3710,Z6564,Z3710,Z3710⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4604 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1937,Z5245,Z1937,Z1937⟩,⟨Z2942,(R (R (R Z5774 u100 100) u107 107) u112 112),Z2942,Z2942⟩,⟨(R Z3950 u107 107),(R Z6813 u68 68),(R Z3950 u107 107),(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,Z6946,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z4688 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2007 103),(R Z5276 u100 100),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z3021 u60 60),(R Z5862 u107 107),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z260,Z4195,Z260,Z260⟩,⟨(R u93 Z1287 93),Z4817,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2336 45),(R Z5402 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z6120,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z414 1),(R Z4332 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1493 93),Z5076,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,Z5520,Z2575,Z2575⟩,⟨Z3559,(R Z6406 u92 92),Z3559,Z3559⟩⟩,⟨⟨Z920,(R Z4486 u106 106),Z920,Z920⟩,⟨Z1712,(R Z5181 u107 107),Z1712,Z1712⟩,⟨Z2777,(R Z5663 u100 100),Z2777,Z2777⟩,⟨Z3767,Z6610,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R Z7257 u74 74),(R u1 Z37 1)⟩,⟨Z1128,Z4755,Z1128,Z1128⟩,⟨Z2045,Z5314,Z2045,Z2045⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z5988 u68 68) u92 92),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z292,(R Z4226 u106 106),Z292,Z292⟩,⟨Z1342,Z4840,Z1342,Z1342⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5431,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3372,(R Z6178 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z533 u12 12),Z4370,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1509 29),Z5100,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2613 113),(R (R Z5545 u100 100) u107 107),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3616,Z6444,Z3616,Z3616⟩⟩,⟨⟨Z959,(R Z4525 u106 106),Z959,Z959⟩,⟨(R Z1791 u39 39),Z5208,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z5701 u112 112),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,⟨Z3820,Z6676,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4137,Z7540,(R u1 Z91 1)⟩,⟨Z1160,(R Z4774 u100 100),Z1160,Z1160⟩,⟨Z2161,(R Z5335 u112 112),Z2161,Z2161⟩,⟨(R Z3182 u64 64),(R Z6024 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z4260,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1382,(R Z4867 u100 100),Z1382,Z1382⟩,⟨(R u49 Z2505 49),(R Z5457 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R Z6238 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R Z722 u74 74),(R Z4403 u112 112),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1557 29),(R Z5120 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z5580 u112 112),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3663,(R (R Z6532 u64 64) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z988,(R Z4553 u100 100),Z988,Z988⟩,⟨Z1871,(R Z5228 u106 106),Z1871,Z1871⟩,⟨(R u120 Z2887 120),(R Z5741 u107 107),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3875,(R (R Z6756 u68 68) u74 74),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,(R Z4166 u107 107),(R (R Z7704 u64 64) u92 92),Z164⟩,⟨(R u24 Z1204 24),Z4798,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2319 109),(R Z5363 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z6070,Z3260,Z3260⟩⟩,⟨⟨Z357,Z4306,Z357,Z357⟩,⟨(R (R Z1437 u12 12) u60 60),Z5057,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2527 49),(R (R Z5489 u106 106) u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R Z6358 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),(R Z4444 u106 106),(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u93 Z1595 93),Z5147,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2751,(R Z5616 u100 100),Z2751,Z2751⟩,⟨Z3719,(R Z6568 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1946,(R Z5251 u106 106),Z1946,Z1946⟩,⟨Z2964,(R (R Z5797 u106 106) u112 112),Z2964,Z2964⟩,⟨Z3981,(R (R Z6833 u68 68) u92 92),Z3981,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4012 u100 100),(R Z7000 u64 64),(R u65 Z24 65)⟩,⟨Z1091,(R Z4703 u112 112),Z1091,Z1091⟩,⟨(R u103 Z2013 103),Z5283,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3030 124),(R Z5954 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z264,Z4200,Z264,Z264⟩,⟨Z1310,Z4824,Z1310,Z1310⟩,⟨(R u109 Z2363 109),(R Z5410 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,Z6134,Z3328,Z3328⟩⟩,⟨⟨Z465,(R Z4342 u106 106),Z465,Z465⟩,⟨(R u93 Z1497 93),(R Z5083 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2579 49),(R Z5525 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,Z6414,Z3581,Z3581⟩⟩,⟨⟨Z924,(R Z4493 u112 112),Z924,Z924⟩,⟨Z1731,Z5192,Z1731,Z1731⟩,⟨Z2787,(R Z5673 u106 106),Z2787,Z2787⟩,⟨Z3774,Z6620,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R Z7490 u92 92),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z4759,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5320 u106 106),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5996 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z296,(R Z4234 u112 112),Z296,Z296⟩,⟨(R (R Z1357 u74 74) u92 92),Z4847,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5436 u106 106),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3384,(R Z6194 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4378,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5104,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2617 113),(R Z5553 u107 107),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3632,(R Z6496 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z968,(R Z4531 u107 107),Z968,Z968⟩,⟨Z1821,(R Z5212 u100 100),Z1821,Z1821⟩,⟨(R u103 Z2832 103),(R (R Z5711 u100 100) u107 107),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3825,(R Z6686 u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4142,(R Z7556 u64 64),(R u1 Z101 1)⟩,⟨Z1190,Z4782,Z1190,Z1190⟩,⟨(R Z2211 u44 44),Z5341,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3207,Z6032,Z3207,Z3207⟩⟩,⟨⟨(R u103 Z336 103),Z4272,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1404,Z4874,Z1404,Z1404⟩,⟨(R u113 Z2511 113),Z5463,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z6256 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R Z748 u16 16),Z4415,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5127,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R Z5592 u107 107),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,Z6540,Z3672,Z3672⟩⟩,⟨⟨Z992,(R (R Z4572 u100 100) u112 112),Z992,Z992⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5234,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z5752,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,⟨Z3880,(R Z6797 u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4170 u112 112),Z7735,(R u1 Z195 1)⟩,⟨(R u24 Z1212 24),Z4802,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2323 109),(R Z5373 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3292 120),Z6084,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u24 Z365 24),Z4310,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1475 29),Z5061,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2531 49),(R Z5497 u107 107),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,Z6366,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4450 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5152 u100 100) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2758 u56 56),(R Z5641 u107 107),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3735,Z6580,Z3735,Z3735⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z4654 u106 106) u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1954,(R Z5258 u100 100),Z1954,Z1954⟩,⟨(R u124 Z2976 124),(R Z5805 u107 107),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z3986,(R Z6840 u68 68),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3996,(R Z6851 u68 68),(R u1 Z7 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4668 u106 106),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1969,Z5266,Z1969,Z1969⟩,⟨Z2990,(R (R (R Z5838 u106 106) u107 107) u112 112),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z221 65),Z4184,(R Z7747 u64 64),(R u65 Z221 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z4808 u112 112),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2329,(R Z5383 u106 106),Z2329,Z2329⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6094,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u80 Z381 80),Z4319,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1486 93),(R Z5067 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),Z5509,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3525,Z6384,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5160 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2770,(R Z5653 u100 100),Z2770,Z2770⟩,⟨Z3758,Z6592,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u106 106),(R Z7169 u64 64),(R u65 Z29 65)⟩,⟨Z1105,Z4729,Z1105,Z1105⟩,⟨(R u103 Z2025 103),(R (R Z5298 u107 107) u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z3051 u107 107),(R (R Z5966 u68 68) u75 75),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z285,Z4210,Z285,Z285⟩,⟨Z1322,(R Z4831 u106 106),Z1322,Z1322⟩,⟨(R u45 Z2383 45),Z5420,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z6152,Z3339,Z3339⟩⟩,⟨⟨Z478,(R Z4351 u112 112),Z478,Z478⟩,⟨(R u29 Z1502 29),Z5090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),(R Z5535 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3591,Z6428,Z3591,Z3591⟩⟩,⟨⟨Z931,Z4510,Z931,Z931⟩,⟨(R (R Z1759 u100 100) u106 106),Z5197,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z5687 u106 106) u107 107),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,⟨Z3800,Z6656,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z61,Z4128,(R Z7500 u64 64),Z61⟩,⟨Z1148,Z4767,Z1148,Z1148⟩,⟨(R u45 Z2090 45),Z5327,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6010 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z302,Z4248,Z302,Z302⟩,⟨Z1364,(R Z4853 u107 107),Z1364,Z1364⟩,⟨(R u49 Z2491 49),Z5445,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3417,(R Z6212 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z4393 u106 106),Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z5110 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2651 u56 56),(R (R Z5567 u106 106) u112 112),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3642,(R Z6512 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z979,Z4545,Z979,Z979⟩,⟨Z1830,Z5220,Z1830,Z1830⟩,⟨(R u120 Z2871 120),Z5723,(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3856,Z6704,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,Z7588,(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z4787,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2312 45),Z5352,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3229,Z6052,Z3229,Z3229⟩⟩,⟨⟨(R u103 Z344 103),(R Z4288 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4888 u106 106),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2519 113),(R Z5471 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z6274 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z806 80),Z4422,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1582 93),Z5137,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2708 113),(R Z5601 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3696,Z6554,Z3696,Z3696⟩⟩,⟨⟨Z997,(R Z4600 u107 107),Z997,Z997⟩,⟨Z1930,(R Z5240 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2921 113),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3886,(R Z6808 u68 68),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R (R Z6862 u64 64) u68 68),(R u1 Z15 1)⟩,⟨Z1042,(R (R Z4676 u107 107) u112 112),Z1042,Z1042⟩,⟨Z1974,(R (R Z5271 u100 100) u107 107),Z1974,Z1974⟩,⟨Z3015,(R Z5852 u106 106),Z3015,Z3015⟩⟩,⟨⟨Z247,Z4190,(R Z7775 u64 64),Z247⟩,⟨Z1278,Z4814,Z1278,Z1278⟩,⟨(R u45 Z2333 45),Z5389,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R Z6106 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4328,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1490 93),Z5073,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2556 113),(R Z5515 u107 107),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,(R Z6398 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z904,Z4472,Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5176 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2774 120),(R Z5658 u112 112),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3763,(R Z6600 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u112 112),(R Z7249 u74 74),(R u65 Z34 65)⟩,⟨Z1114,Z4751,Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R Z5306 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z5978 u68 68),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z289,Z4218,Z289,Z289⟩,⟨Z1329,Z4837,Z1329,Z1329⟩,⟨(R u45 Z2395 45),(R Z5426 u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,Z6164,Z3353,Z3353⟩⟩,⟨⟨Z525,Z4366,Z525,Z525⟩,⟨(R u29 Z1506 29),(R Z5095 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2604 113),Z5541,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z6436,Z3613,Z3613⟩⟩,⟨⟨Z936,Z4518,Z936,Z936⟩,⟨(R Z1787 u39 39),(R Z5203 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2820 120),(R (R Z5693 u107 107) u112 112),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3816,Z6668,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z88,Z4134,(R (R Z7521 u64 64) u92 92),Z88⟩,⟨(R u24 Z1154 24),Z4771,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2157 u44 44),Z5331,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3179 u64 64),(R Z6018 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z317,Z4254,Z317,Z317⟩,⟨Z1376,(R (R Z4862 u100 100) u107 107),Z1376,Z1376⟩,⟨(R u49 Z2498 49),Z5452,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3427,(R Z6222 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R Z695 u16 16),(R Z4400 u107 107),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z5116,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z5575 u107 107),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3651,(R Z6520 u92 92),Z3651,Z3651⟩⟩,⟨⟨Z984,Z4550,Z984,Z984⟩,⟨(R Z1839 u44 44),Z5224,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2878 120),(R Z5736 u106 106),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3868,(R Z6739 u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,(R Z4163 u106 106),(R Z7695 u92 92),Z160⟩,⟨Z1200,(R Z4793 u107 107),Z1200,Z1200⟩,⟨(R u109 Z2316 109),(R Z5358 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z6062,Z3237,Z3237⟩⟩,⟨⟨Z353,(R Z4295 u112 112),Z353,Z353⟩,⟨Z1418,(R Z4896 u112 112),Z1418,Z1418⟩,⟨(R u49 Z2524 49),(R Z5476 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z6292 u64 64) u75 75),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4428,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5142 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2734,Z5607,Z2734,Z2734⟩,⟨Z3715,(R Z6565 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u24 Z1001 24),Z4615,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1940,Z5246,Z1940,Z1940⟩,⟨Z2946,(R (R Z5781 u100 100) u112 112),Z2946,Z2946⟩,⟨Z3978,(R (R Z6817 u64 64) u68 68),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,Z6951,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4691 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2009 103),(R Z5278 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3023 u60 60),(R Z5868 u112 112),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z261,Z4196,Z261,Z261⟩,⟨(R u93 Z1292 93),(R Z4819 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2337 45),(R (R Z5403 u107 107) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3321,(R Z6128 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z420 1),Z4333,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),(R Z5078 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2576 49),Z5521,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,(R Z6408 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z921,(R Z4487 u106 106),Z921,Z921⟩,⟨Z1723,(R Z5182 u107 107),Z1723,Z1723⟩,⟨Z2778,(R (R Z5665 u100 100) u106 106),Z2778,Z2778⟩,⟨Z3769,Z6612,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R Z7312 u75 75),(R u1 Z38 1)⟩,⟨Z1140,Z4756,Z1140,Z1140⟩,⟨Z2048,Z5316,Z2048,Z2048⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z5990 u68 68),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z293,(R Z4228 u106 106),Z293,Z293⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4842 u106 106),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2424 109),Z5432,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,(R Z6180 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z536 u12 12),Z4374,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),Z5101,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2614 113),(R (R Z5546 u100 100) u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,(R Z6446 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z960,(R Z4526 u106 106),Z960,Z960⟩,⟨(R u103 Z1810 103),Z5209,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u103 Z2827 103),Z5707,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3821,Z6678,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,Z7542,(R u1 Z92 1)⟩,⟨Z1161,(R Z4777 u106 106),Z1161,Z1161⟩,⟨Z2205,Z5338,Z2205,Z2205⟩,⟨Z3183,(R (R Z6026 u64 64) u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u103 Z333 103),Z4262,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1383,(R Z4869 u106 106),Z1383,Z1383⟩,⟨(R u113 Z2506 113),(R Z5458 u107 107),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z6242 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z724,(R Z4404 u112 112),Z724,Z724⟩,⟨(R u29 Z1564 29),(R Z5122 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 Z2667 120),Z5586,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3665,Z6534,Z3665,Z3665⟩⟩,⟨⟨Z989,(R Z4556 u100 100),Z989,Z989⟩,⟨(R u45 Z1879 45),(R Z5229 u107 107),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z5742 u107 107),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z3876,(R (R (R Z6768 u68 68) u75 75) u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4167 u107 107),(R (R Z7722 u64 64) u92 92),(R Z165 u12 12)⟩,⟨(R u24 Z1206 24),Z4799,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2320 109),(R Z5367 u107 107),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,Z6078,Z3261,Z3261⟩⟩,⟨⟨(R u24 Z359 24),Z4307,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1468 29),Z5058,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2528 49),(R Z5492 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R Z6360 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z830,(R Z4446 u107 107),Z830,Z830⟩,⟨Z1604,(R Z5148 u100 100),Z1604,Z1604⟩,⟨Z2752,(R Z5620 u112 112),Z2752,Z2752⟩,⟨Z3722,Z6570,Z3722,Z3722⟩⟩,⟨⟨Z1005,(R (R Z4650 u106 106) u107 107),Z1005,Z1005⟩,⟨Z1947,(R Z5253 u112 112),Z1947,Z1947⟩,⟨Z2965,(R Z5800 u106 106),Z2965,Z2965⟩,⟨Z3982,(R (R Z6834 u68 68) u92 92),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,Z7087,(R u65 Z25 65)⟩,⟨Z1095,(R Z4704 u112 112),Z1095,Z1095⟩,⟨(R u103 Z2019 103),Z5284,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3032 124),(R Z5956 u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z267,Z4202,Z267,Z267⟩,⟨Z1311,Z4825,Z1311,Z1311⟩,⟨(R u109 Z2364 109),(R Z5411 u112 112),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3330,Z6138,Z3330,Z3330⟩⟩,⟨⟨Z466,(R Z4344 u106 106),Z466,Z466⟩,⟨(R u93 Z1498 93),Z5086,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2586 49),(R Z5526 u107 107),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3582,Z6416,Z3582,Z3582⟩⟩,⟨⟨Z925,(R Z4495 u112 112),Z925,Z925⟩,⟨Z1734,Z5193,Z1734,Z1734⟩,⟨Z2802,(R Z5674 u107 107),Z2802,Z2802⟩,⟨Z3793,Z6622,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4123,Z7493,(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R Z4761 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2060 103),(R Z5321 u107 107),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5998 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z297,(R Z4235 u112 112),Z297,Z297⟩,⟨(R Z1358 u74 74),Z4848,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5438 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,(R Z6198 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4380,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5105 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2626,(R Z5554 u112 112),Z2626,Z2626⟩,⟨Z3633,(R Z6498 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z969,(R Z4532 u107 107),Z969,Z969⟩,⟨Z1822,Z5213,Z1822,Z1822⟩,⟨(R u103 Z2833 103),(R (R Z5712 u100 100) u112 112),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3830,(R Z6688 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4143,(R Z7582 u92 92),(R u1 Z102 1)⟩,⟨Z1191,Z4783,Z1191,Z1191⟩,⟨(R Z2212 u44 44),(R Z5342 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3208,(R Z6034 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z340,(R Z4273 u100 100),Z340,Z340⟩,⟨(R (R Z1407 u75 75) u92 92),Z4875,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2513 113),(R Z5464 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R Z6258 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z758 80),Z4416,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),Z5129,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2687 49),(R Z5593 u112 112),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3675,Z6546,Z3675,Z3675⟩⟩,⟨⟨Z993,(R Z4588 u100 100),Z993,Z993⟩,⟨(R u109 Z1905 109),Z5235,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z5754 u100 100) u106 106),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,⟨Z3881,(R Z6798 u68 68),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4171 u112 112),Z7736,(R u1 Z200 1)⟩,⟨(R u24 Z1213 24),(R Z4803 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2324 109),(R (R Z5375 u100 100) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3294,Z6086,Z3294,Z3294⟩⟩,⟨⟨Z366,Z4312,Z366,Z366⟩,⟨(R u29 Z1476 29),Z5062,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2532 49),(R Z5498 u107 107),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3506,Z6368,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4451 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1648 80),(R Z5155 u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u120 Z2762 120),(R Z5642 u107 107),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3737,Z6582,Z3737,Z3737⟩⟩,⟨⟨Z1009,(R (R Z4655 u106 106) u112 112),Z1009,Z1009⟩,⟨Z1962,Z5259,Z1962,Z1962⟩,⟨Z2979,(R Z5806 u107 107),Z2979,Z2979⟩,⟨Z3988,(R Z6842 u68 68),Z3988,Z3988⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3997,(R Z6852 u68 68),(R u1 Z8 1)⟩,⟨(R (R Z1039 u68 68) u92 92),(R Z4671 u106 106),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1971,Z5267,Z1971,Z1971⟩,⟨(R Z2997 u106 106),(R (R Z5841 u106 106) u107 107),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4186,(R Z7758 u64 64),(R u65 Z227 65)⟩,⟨(R (R u24 Z1227 24) u56 56),Z4811,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u45 Z2330 45),(R Z5384 u107 107),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3303 124),(R Z6098 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z383,Z4321,Z383,Z383⟩,⟨(R u93 Z1487 93),(R Z5068 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2553 113),Z5510,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,Z6386,Z3531,Z3531⟩⟩,⟨⟨Z883,Z4468,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5163,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2771 120),Z5654,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3759,Z6596,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4027 u107 107),(R Z7207 u74 74),(R u65 Z30 65)⟩,⟨(R u24 Z1107 24),Z4730,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2026 103),(R Z5301 u107 107),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3079 124),(R (R Z5968 u68 68) u75 75),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z286,Z4211,Z286,Z286⟩,⟨Z1323,(R Z4832 u107 107),Z1323,Z1323⟩,⟨(R u45 Z2385 45),Z5422,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,Z6154,Z3341,Z3341⟩⟩,⟨⟨Z479,(R Z4352 u112 112),Z479,Z479⟩,⟨(R u29 Z1503 29),Z5091,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2591 49),(R Z5536 u107 107),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3593,Z6430,Z3593,Z3593⟩⟩,⟨⟨Z932,Z4512,Z932,Z932⟩,⟨(R Z1761 u100 100),(R Z5198 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2817 120),(R (R Z5688 u106 106) u112 112),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3810,Z6658,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R Z7514 u92 92),(R u65 Z67 65)⟩,⟨(R u24 Z1149 24),Z4768,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2133 u106 106) u107 107),Z5328,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3158,(R Z6012 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z305,Z4250,Z305,Z305⟩,⟨Z1368,(R Z4854 u112 112),Z1368,Z1368⟩,⟨(R u49 Z2493 49),(R Z5447 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R Z6214 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z688,(R Z4394 u106 106),Z688,Z688⟩,⟨(R u93 Z1535 93),Z5113,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2652 u60 60),(R Z5570 u106 106),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3644,(R Z6514 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z980,Z4546,Z980,Z980⟩,⟨Z1831,Z5221,Z1831,Z1831⟩,⟨(R u120 Z2872 120),Z5724,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3857,(R Z6708 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R Z7688 u92 92),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),Z4788,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2313 109),(R Z5353 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z6058 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4292 u107 107),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1412 u75 75),(R (R Z4889 u107 107) u112 112),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2521 113),(R Z5472 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R Z6278 u75 75),Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4424,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1583 93),(R Z5138 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2713 113),(R Z5602 u107 107),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3707,Z6556,Z3707,Z3707⟩⟩,⟨⟨Z998,(R Z4602 u112 112),Z998,Z998⟩,⟨Z1934,(R Z5241 u107 107),Z1934,Z1934⟩,⟨(R u113 Z2928 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3894,(R Z6809 u68 68),Z3894,Z3894⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R (R Z6873 u64 64) u68 68),(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),(R Z4686 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z5272 u100 100) u112 112),Z1975,Z1975⟩,⟨Z3016,(R (R Z5855 u107 107) u112 112),Z3016,Z3016⟩⟩,⟨⟨Z255,Z4192,(R Z7786 u64 64),Z255⟩,⟨(R u93 Z1281 93),Z4815,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2334 45),(R (R Z5398 u106 106) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z6114,Z3318,Z3318⟩⟩,⟨⟨Z406,(R Z4329 u100 100),Z406,Z406⟩,⟨(R u93 Z1491 93),Z5074,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2557 113),(R Z5516 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3550,(R Z6399 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z906,(R Z4476 u100 100),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2775 120),Z5661,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3764,Z6606,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,Z4042,(R Z7254 u74 74),Z35⟩,⟨Z1120,Z4753,Z1120,Z1120⟩,⟨Z2030,Z5312,Z2030,Z2030⟩,⟨(R u124 Z3089 124),(R Z5980 u68 68),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z290,Z4219,Z290,Z290⟩,⟨Z1330,Z4838,Z1330,Z1330⟩,⟨(R u45 Z2398 45),Z5429,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3357,(R Z6168 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z530,Z4368,Z530,Z530⟩,⟨(R u29 Z1507 29),(R Z5096 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2605 113),(R Z5542 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z6438,Z3614,Z3614⟩⟩,⟨⟨Z941,Z4519,Z941,Z941⟩,⟨(R Z1788 u39 39),Z5206,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z5696 u107 107),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,⟨Z3817,(R Z6672 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4135,Z7523,(R u1 Z89 1)⟩,⟨(R u24 Z1155 24),Z4772,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2158 u44 44),(R Z5333 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3180 u64 64),(R Z6020 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z321,Z4256,Z321,Z321⟩,⟨Z1380,(R (R Z4863 u100 100) u112 112),Z1380,Z1380⟩,⟨(R u49 Z2500 49),Z5453,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3428,(R Z6224 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z696,(R Z4401 u112 112),Z696,Z696⟩,⟨(R u29 Z1555 29),(R Z5117 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u120 Z2661 120),(R Z5576 u107 107),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3656,(R Z6524 u92 92),Z3656,Z3656⟩⟩,⟨⟨Z985,Z4551,Z985,Z985⟩,⟨(R Z1840 u44 44),(R Z5225 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2880 120),(R Z5737 u106 106),(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨Z3873,(R (R Z6754 u68 68) u74 74),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4164 u106 106),(R (R Z7696 u64 64) u92 92),(R Z162 u12 12)⟩,⟨(R u24 Z1202 24),(R Z4794 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2317 109),Z5361,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,Z6066,Z3258,Z3258⟩⟩,⟨⟨Z354,(R Z4296 u112 112),Z354,Z354⟩,⟨Z1424,(R Z4897 u112 112),Z1424,Z1424⟩,⟨(R u49 Z2525 49),Z5479,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,Z6350,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4432 u100 100),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5143 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2742,(R Z5608 u100 100),Z2742,Z2742⟩,⟨Z3716,(R Z6566 u64 64),Z3716,Z3716⟩⟩,⟨⟨(R u24 Z1002 24),Z4616,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1943,Z5247,Z1943,Z1943⟩,⟨Z2952,(R (R Z5782 u100 100) u112 112),Z2952,Z2952⟩,⟨Z3979,(R (R Z6829 u68 68) u92 92),Z3979,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R Z6982 u92 92),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z4692 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2010 103),(R Z5279 u107 107),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3026 124),(R Z5874 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z262,Z4197,Z262,Z262⟩,⟨(R u93 Z1293 93),(R Z4820 u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2338 45),(R Z5406 u107 107),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,Z6130,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z421 1),Z4334,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),(R Z5081 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2577 49),(R Z5522 u100 100),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3574,Z6410,Z3574,Z3574⟩⟩,⟨⟨Z922,(R Z4488 u106 106),Z922,Z922⟩,⟨Z1729,(R Z5185 u112 112),Z1729,Z1729⟩,⟨Z2780,(R (R Z5666 u100 100) u107 107),Z2780,Z2780⟩,⟨Z3771,Z6614,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4047,(R (R Z7343 u75 75) u92 92),(R u1 Z39 1)⟩,⟨Z1141,Z4757,Z1141,Z1141⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5317 u100 100),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z5992 u68 68),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z294,(R Z4231 u107 107),Z294,Z294⟩,⟨(R Z1355 u92 92),(R Z4843 u107 107),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5433 u100 100),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3375,(R Z6182 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z618,Z4375,Z618,Z618⟩,⟨(R u93 Z1527 93),Z5102,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2615 113),(R Z5550 u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3619,(R Z6448 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z962,(R Z4528 u106 106),Z962,Z962⟩,⟨(R (R Z1815 u100 100) u107 107),Z5210,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u103 Z2830 103),(R Z5708 u100 100),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3823,Z6680,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4139,Z7543,(R u1 Z99 1)⟩,⟨Z1167,(R Z4778 u107 107),Z1167,Z1167⟩,⟨Z2209,Z5339,Z2209,Z2209⟩,⟨Z3205,(R (R Z6028 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨Z1386,(R Z4870 u107 107),Z1386,Z1386⟩,⟨(R u113 Z2509 113),(R Z5459 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R (R Z6252 u75 75) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z741,Z4413,Z741,Z741⟩,⟨(R u29 Z1565 29),Z5125,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2669 124),Z5587,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3668,Z6536,Z3668,Z3668⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4564 u100 100) u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z1880 45),(R Z5230 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z5745 u112 112),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨Z3878,(R (R Z6770 u68 68) u75 75),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4168 u107 107),(R Z7730 u92 92),(R Z166 u12 12)⟩,⟨(R u24 Z1207 24),Z4800,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2321 109),(R Z5368 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z6080,Z3263,Z3263⟩⟩,⟨⟨Z360,Z4308,Z360,Z360⟩,⟨(R u29 Z1471 29),Z5059,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2529 49),(R Z5493 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,Z6362,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4447 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5150 u100 100) u106 106),Z1606,Z1606⟩,⟨Z2754,Z5624,Z2754,Z2754⟩,⟨Z3724,Z6572,Z3724,Z3724⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4651 u106 106) u107 107),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1949,Z5256,Z1949,Z1949⟩,⟨(R Z2968 u60 60),(R Z5801 u106 106),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z3983,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,Z7099,(R u65 Z26 65)⟩,⟨(R u24 Z1096 24),(R Z4706 u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 Z2022 103),(R (R Z5293 u106 106) u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3034 124),(R Z5958 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z270,Z4204,Z270,Z270⟩,⟨Z1316,Z4826,Z1316,Z1316⟩,⟨(R u109 Z2365 109),Z5417,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3331,Z6146,Z3331,Z3331⟩⟩,⟨⟨Z469,(R Z4347 u107 107),Z469,Z469⟩,⟨(R u93 Z1499 93),Z5087,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2587 49),(R Z5527 u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3585,Z6418,Z3585,Z3585⟩⟩,⟨⟨Z926,(R Z4496 u112 112),Z926,Z926⟩,⟨Z1735,Z5194,Z1735,Z1735⟩,⟨Z2805,(R Z5675 u112 112),Z2805,Z2805⟩,⟨Z3794,Z6624,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,Z7495,(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R Z4762 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5322 u112 112),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6000 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z298,(R Z4236 u112 112),Z298,Z298⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4849 u100 100),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5441,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3390,(R Z6202 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4384 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5106,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2628,Z5557,Z2628,Z2628⟩,⟨Z3635,(R Z6500 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z970,(R Z4534 u112 112),Z970,Z970⟩,⟨Z1824,(R Z5215 u106 106),Z1824,Z1824⟩,⟨(R u120 Z2867 120),(R Z5718 u106 106),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3843,Z6694,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4144,(R Z7583 u92 92),(R u1 Z103 1)⟩,⟨Z1192,Z4784,Z1192,Z1192⟩,⟨(R u45 Z2297 45),(R Z5347 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R Z6038 u75 75),Z3209,Z3209⟩⟩,⟨⟨(R u103 Z341 103),(R Z4275 u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1408 u92 92),(R (R Z4883 u106 106) u107 107),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2514 113),(R (R Z5466 u100 100) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,(R Z6260 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R Z776 u75 75),Z4418,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1569 29),(R Z5131 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2688 49),Z5596,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3689,Z6548,Z3689,Z3689⟩⟩,⟨⟨(R u24 Z994 24),(R Z4595 u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5236,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2893,(R (R Z5756 u100 100) u112 112),Z2893,Z2893⟩,⟨Z3882,(R Z6801 u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4172 u112 112),Z7737,(R u1 Z201 1)⟩,⟨(R u24 Z1215 24),Z4804,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2325 109),(R (R Z5377 u100 100) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6088,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u24 Z369 24),Z4314,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1483 29),(R Z5063 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2549 113),(R Z5501 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3519,Z6378,Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5156 u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u120 Z2763 120),(R Z5645 u112 112),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3739,Z6584,Z3739,Z3739⟩⟩,⟨⟨Z1019,(R (R Z4656 u106 106) u112 112),Z1019,Z1019⟩,⟨Z1963,(R Z5261 u106 106),Z1963,Z1963⟩,⟨(R u124 Z2983 124),(R Z5809 u112 112),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z3990,(R (R Z6847 u64 64) u68 68),Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34821 ok34821)
