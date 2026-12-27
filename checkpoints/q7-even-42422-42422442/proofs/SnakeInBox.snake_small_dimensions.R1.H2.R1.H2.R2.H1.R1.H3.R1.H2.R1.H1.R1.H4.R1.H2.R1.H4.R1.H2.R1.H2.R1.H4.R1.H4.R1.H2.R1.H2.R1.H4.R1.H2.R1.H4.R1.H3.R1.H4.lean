import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s41895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8560172030501967134728) (lf 57349)) (node (lf 1466531) (lf 98966986031156) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 7895990176750040891422) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1130511267736879112) (lf 1990819) (lf 1990819))) (node (node (lf 11208417415) (lf 3539321) (lf 8560262105793049591822) (lf 11208417415)) (node (lf 57728185999369) (lf 756690501989793808) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 7084369471799921393704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726061) (lf 738675560972320788) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206178758790) (lf 783715955829489692) (lf 9076680890955053170744) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 100060658843664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 9298113870836938735660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896951) (lf 1130522264866586662) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782210711) (lf 954870334661230632) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 7822203199355556839452) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 963869282746941492) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1098997066737025112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293515) (lf 1152999579327774732) (lf 1597575)) (node (lf 125906229436549) (lf 105558217064483) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 9297978755151535980574) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 140754333794312) (lf 15638241445) (lf 15638241445))) (node (node (lf 92368171745412) (lf 98966985793588) (lf 1153040261795479572) (lf 92368171745412)) (node (lf 1044936279962452104) (lf 819741997224149008) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 954855485617045544) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960233) (lf 1130537656821645332) (lf 16040960233) (lf 16040960233))) (node (node (lf 46731190509573) (lf 954852741669879836) (lf 1153056756886061112) (lf 46731190509573)) (node (lf 3691421747) (lf 116553870311440) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7896026214343152943150) (lf 1761367) (lf 1761367)) (node (lf 7852597337) (lf 1130522266074546232) (lf 7852597337) (lf 7852597337))) (node (node (lf 12416360585) (lf 878307491996762156) (lf 12416360585) (lf 12416360585)) (node (lf 3825655861) (lf 9297978754052024352796) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 963870382258569270) (lf 6510321693) (lf 6510321693)) (node (lf 3211543) (lf 1099008061853302892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8707691942095406694412) (lf 4630683653)) (node (lf 100616656707719) (lf 1135014321366990912) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 7896161313535881281566) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 1044920335097200652) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 100059182293008) (lf 8560036937906308562980) (lf 24740957921293)) (node (lf 7315234853) (lf 963862685005709328) (lf 7315234853) (lf 7315234853)) (node (lf 12249124504285601103884) (lf 7895990184446622285868) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662515) (lf 1130533258909286422) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 878297595452440606) (lf 1153040265150922822) (lf 14295474325)) (node (lf 64324987297813) (lf 711654507863588892) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976533143) (lf 95663954690094) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088509751603462204) (lf 1044942876092203076) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 33537050976269) (lf 810743601377476654) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526453) (lf 7896161312436369653788) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 1135012667535917120) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 140754334695542) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 7305586271203111387150) (lf 1543577607)) (node (lf 57727112241189) (lf 6443073603) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 6641611585233067819048) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 1130494775464869902) (lf 15638257833) (lf 15638257833))) (node (node (lf 17043571204107) (lf 6442737680) (lf 9076626837863919976486) (lf 17043571204107)) (node (lf 7449468971) (lf 95662343831568) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 9297978762848117375020) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 1130531060825522212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044239291965458) (lf 86867861594142) (lf 1153055660595642472) (lf 10256777044239291965458)) (node (lf 9002857885867424759956) (lf 9297915703657241051164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 864790089602433076) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 1062958374113345606) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 95663954444323) (lf 10671546511) (lf 10671546511)) (node (lf 1564851) (lf 9297915704756752678942) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 1135024762163822678) (lf 843843) (lf 843843)) (node (lf 3424565) (lf 1153011673687425032) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 1153030365385375752) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1135014320561684532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 7084360459103108497438) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1130522262853320712) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122313) (lf 3391869) (lf 1153049057485979662) (lf 1122313)) (node (lf 101716168335497) (lf 819740897712504848) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 9297978760649094119464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590573) (lf 828747553519894548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957193) (lf 810737553593761820) (lf 1153030368606601272) (lf 1140957193)) (node (lf 4362461225) (lf 1135007169977434128) (lf 4362461225) (lf 4362461225)) (node (lf 134705007239381) (lf 6715425586424339398702) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259798) (lf 1130533259983028262) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10134659209) (lf 107213658783784) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 6715425576528734748700) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 864791189114060854) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 140754334449752) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3277139) (lf 6789140486433576091660) (lf 1335443)) (node (lf 8412526037914533249156) (lf 954868685058244672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532543) (lf 7896071241543333707806) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 698140415009931276) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 86863767650320) (lf 8707601875600417259542) (lf 2885804043)) (node (lf 11745468587) (lf 954849988058529808) (lf 11745468587) (lf 11745468587)) (node (lf 12101460469257547055112) (lf 7896161319033439420456) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1958121) (lf 747682760361295894) (lf 1958121) (lf 1958121))) (node (node (lf 10182981046450943836164) (lf 963856087936163868) (lf 8560262135479863541828) (lf 10182981046450943836164)) (node (lf 16308936883) (lf 963886874261880848) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 864786791067549742) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338862825560) (lf 1130533261190987832) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1777801) (lf 94568939356204) (lf 1777801) (lf 1777801)) (node (lf 35737953542185) (lf 7896071240443822080028) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 954868679756546112) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 1130538762238869612) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 1153029266142167052) (lf 10000343173)) (node (lf 127005875364007) (lf 117658683621448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 9298122870339612098590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 1071941932861472780) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 107215269134352) (lf 8707691955289546227748) (lf 42334217805837)) (node (lf 95119232770189) (lf 810742494416699408) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958087) (lf 7084360466799689891884) (lf 1958087) (lf 1958087)) (node (lf 9224480056519836713138) (lf 1107970730551590934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 819744752982736926) (lf 1153056757825585222) (lf 99516339626117)) (node (lf 101716973740197) (lf 711654509474201628) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 9298113871936450363438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 1071964473856475204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164998020038606860) (lf 819750794189783086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 9298122869240100470812) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 963886874261880904) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 8559919828922833928200) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 9076545759876487626766) (lf 2617368583)) (node (lf 31338833174537) (lf 963886881576763476) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 783718699239850024) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1130511268139532302) (lf 7315742795) (lf 7315742795))) (node (node (lf 25840603750407) (lf 138546786885648) (lf 7969885243834116915238) (lf 25840603750407)) (node (lf 61026049810471) (lf 95663954444304) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309182611) (lf 7896071249239915102252) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1098968479434702884) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 1135014319085289502) (lf 1153056760375722092) (lf 12282159251)) (node (lf 1499191) (lf 7084324429206577840156) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 9298023803242437673012) (lf 14564376788) (lf 14564376788)) (node (lf 3293443) (lf 1098987171132375110) (lf 3293443) (lf 3293443))) (node (node (lf 12953313437) (lf 1135014320159031342) (lf 12953313437) (lf 12953313437)) (node (lf 1466539) (lf 7084324430306089467934) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1130481580922486792) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 7969741112153366380552) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1153040260990173192) (lf 1106053)) (node (lf 99517413531813) (lf 954870335600754742) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 810734800788160542) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 1130533257969762312) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740061023700435124228) (lf 3506557) (lf 1153055654555844622) (lf 9740061023700435124228)) (node (lf 128105521160357) (lf 954848888546885648) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 7896071247040891846696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 891797948303196180) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570224147) (lf 864780749122306076) (lf 9076770962947600744504) (lf 5570224147)) (node (lf 3020234769) (lf 963875879145439248) (lf 3020234769) (lf 3020234769)) (node (lf 134704738771093) (lf 7822230230848925761582) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805122822326) (lf 1130538757541249062) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1515671) (lf 783720904101576748) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925158) (lf 7896017197248293535772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 9298023804341949300790) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 1130534363923857512) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3359063) (lf 9076536751577721241612) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 963875884313002048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228243487) (lf 954849988058873886) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 828747552983023628) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 107213658325008) (lf 9076770944255903072278) (lf 11476787339)) (node (lf 15772016811) (lf 774711497837576208) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 9298122875837170237480) (lf 1663115) (lf 1663115)) (node (lf 2105581) (lf 882790749182656534) (lf 2105581) (lf 2105581))) (node (node (lf 10537312403) (lf 107212853477404) (lf 1153049061109858372) (lf 10537312403)) (node (lf 8929043885775664726162) (lf 1135024762163740688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 9298023799943902789678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 1130537659237564472) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 963877534184423468) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616424) (lf 954848888547246108) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832803997) (lf 963875879145537600) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 1108016360619688046) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 8781623033578455236620) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 13087014984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559293) (lf 6715389554328785485864) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 140747891376140) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 5100560400) (lf 7969885242734605287460) (lf 95118293049477)) (node (lf 130304812884109) (lf 94563100622864) (lf 130304812884109) (lf 130304812884109)) (node (lf 13624729743) (lf 7896017206044386557996) (lf 13624729743) (lf 13624729743)) (node (lf 8389566549) (lf 828752501791981604) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 107212987498526) (lf 1153049062452035672) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 6641584557038233780252) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 7084369478396991160372) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 1107993270875504708) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572181645) (lf 878307492130979886) (lf 121506572181645) (lf 121506572181645)) (node (lf 516123) (lf 6641584558137745408030) (lf 516123) (lf 516123)) (node (lf 193520556818524) (lf 963886874261880908) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326251) (lf 6789041405042750504968) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 8560117990604973473806) (lf 4765048839)) (node (lf 2751766537) (lf 1135023665269669972) (lf 2751766537) (lf 2751766537)) (node (lf 46734412128261) (lf 9297942731852075089960) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943787) (lf 1130522263255973902) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765196806) (lf 711654507528044572) (lf 9076843010646034153510) (lf 9961448981879765196806)) (node (lf 131403384971431) (lf 98960878764048) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 954857684640268332) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041811574325428) (lf 140754334023716) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429708439) (lf 810740302842593320) (lf 14429708439) (lf 14429708439)) (node (lf 65424767508503) (lf 7895981168451274506268) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 1135006070465953844) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 140750777180230) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 878307492533633076) (lf 1335331) (lf 1335331)) (node (lf 2056363) (lf 7895981169550786134046) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130485978969063432) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 7305739390291907379208) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 9076861008551869251592) (lf 1597573)) (node (lf 125906229469349) (lf 107214598307894) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 819741998700740638) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 1130537656016338952) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083120300038) (lf 3408255) (lf 9076626827968315326484) (lf 9740205152083120300038)) (node (lf 1044936279962468516) (lf 756691601501437968) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 954855485617012776) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958119) (lf 1044920335634071572) (lf 1958119) (lf 1958119))) (node (node (lf 29139004465171) (lf 107212853280796) (lf 9076861034940148318264) (lf 29139004465171)) (node (lf 1369119578441187344) (lf 116553870278672) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 9003002018649834406036) (lf 7084369475098456277038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 1130511270958104632) (lf 7986913337) (lf 7986913337))) (node (node (lf 14564139159) (lf 810742495423397932) (lf 14564139159) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 819740899189112860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 100062001201206) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 1130538761970434152) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7231952416195958210572) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 105559559266368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 954849988058906654) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 891797947766325260) (lf 7986864231) (lf 7986864231))) (node (node (lf 15944059559947) (lf 95668450738192) (lf 1153055655092715542) (lf 15944059559947)) (node (lf 3020251173) (lf 864783491727163408) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 7084333445201925619756) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 1130522263792844822) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670547) (lf 774708756708950046) (lf 8560262136579375169606) (lf 117108525670547)) (node (lf 64324987412501) (lf 6420178592157042720796) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 95663954657326) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037532) (lf 891820488761327684) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1302683) (lf 107213927219244) (lf 1302683) (lf 1302683)) (node (lf 106115288719529) (lf 954848888547278876) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 954868680561950784) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 1130538762775740532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 1153055654421626892) (lf 13221798021)) (node (lf 1384489) (lf 116553870311491) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 7822194198753371848744) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 698140415144149006) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 94568470126730) (lf 116553870237712) (lf 9076861023945032040484) (lf 94568470126730)) (node (lf 1062952877763674252) (lf 1135001672419213328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 819749695282135084) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 1130512369127571492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 954849988058832926) (lf 9076897081329353392216) (lf 47832446984211)) (node (lf 134702591025301) (lf 756690504405811228) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 7896026217641687826484) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050817) (lf 972886381565771846) (lf 17249050817) (lf 17249050817))) (node (node (lf 10551960965571011592206) (lf 95662612439086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 756691603917439006) (lf 1548467) (lf 1548467)) (node (lf 876645) (lf 1135024762163740748) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 1152999579059339272) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 1153022669206519822) (lf 13355786375)) (node (lf 57727112224777) (lf 138549404860512) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 810740297004122152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792429613) (lf 1071941932995690510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 7305793459875714990136) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 98962489376784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 963864884029259820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974935) (lf 1130511269750145062) (lf 974935) (lf 974935))) (node (node (lf 100615985488019) (lf 92363808899107) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 6715398554930970476572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 1135006070465986612) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 1062968269717995608) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 107214463926324) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1130494775062216712) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 9076626821371245559816) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1153029265873731592) (lf 90117)) (node (lf 1351717) (lf 98962489499700) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 783713203023888414) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 891797947497889800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13355901063) (lf 3187075) (lf 9076770939857856561166) (lf 13355901063)) (node (lf 101716168335525) (lf 774704900767711248) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 819747495990444072) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 1130493676355878932) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 783712101566103580) (lf 7969885253729721565240) (lf 9346855575561)) (node (lf 3154485289) (lf 954863182198259728) (lf 3154485289) (lf 3154485289)) (node (lf 134704738771155) (lf 963864884700430380) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986667575) (lf 1044926383417786406) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145159) (lf 963877533915988008) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 9298122882434240004148) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 1130537661385048152) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3391821) (lf 6051198665889813790732) (lf 1204363)) (node (lf 6641602578041397330052) (lf 105564055633984) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 864777994706092062) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 698136016963354636) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 89620666875920) (lf 9076861015148939018260) (lf 1138699)) (node (lf 1400875) (lf 864777994168942608) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 963862685006004264) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936173) (lf 1107970730417373204) (lf 17248936173) (lf 17248936173))) (node (node (lf 46732801187861) (lf 954870333855924252) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 117653516156944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 819750796135940142) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597305) (lf 1044936279022436408) (lf 7852597305) (lf 7852597305))) (node (node (lf 14563844233) (lf 94568939323436) (lf 14563844233) (lf 14563844233)) (node (lf 35737953558569) (lf 864776895194464284) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 9298122883533751631926) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 1130537662727225452) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 9076626823570268815372) (lf 4630814725)) (node (lf 127005875314855) (lf 5100863555) (lf 127005875314855) (lf 127005875314855)) (node (lf 864796144030826654) (lf 954849988864278558) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6912794663) (lf 1130531059214909452) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 100066497314832) (lf 8707610890496253411364) (lf 42333143965709)) (node (lf 7315234829) (lf 92365419511824) (lf 7315234829) (lf 7315234829)) (node (lf 1663175) (lf 783720899605282860) (lf 1663175) (lf 1663175)) (node (lf 16577880275) (lf 1071941933532561430) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 810737553727979550) (lf 1153049061244076102) (lf 12147925125)) (node (lf 93089501971846011145191444) (lf 711654508132024348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1135002771931103278) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 1130531062973005892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 878300895061114926) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622761) (lf 954848889352650780) (lf 12416622761) (lf 12416622761)) (node (lf 778271) (lf 116553870311496) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 6051162634893771505672) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 7969669057857863204878) (lf 2617319431)) (node (lf 3825541159) (lf 13087014988) (lf 3825541159) (lf 3825541159)) (node (lf 1630403) (lf 6715398561528040243240) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 828747553117241358) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204103) (lf 10939531280) (lf 1153022670817132582) (lf 17043571204103)) (node (lf 3154436111) (lf 95662612267024) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 864785691287486508) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 1062939682415673380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 107212987695134) (lf 1153056760107286632) (lf 10256777044238822162438)) (node (lf 9002839869819446395028) (lf 6420241642551826022428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 7822284277342989189172) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 1130533262130511942) (lf 3219847) (lf 3219847))) (node (node (lf 12819095695) (lf 95663954616366) (lf 12819095695) (lf 12819095695)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 843811) (lf 698134917183275016) (lf 843811) (lf 843811)) (node (lf 3506485) (lf 6789149491433807593480) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 8560262102494514708488) (lf 155659)) (node (lf 88255274378863047984037892) (lf 864791194952532022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 810734799177547806) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 1044920334828765192) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133315338247) (lf 3416479) (lf 9076861011850404134926) (lf 40133315338247)) (node (lf 128105521160359) (lf 864776894657298448) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504384708614) (lf 864783492264230952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 1130504671472320532) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1224988445433233416) (lf 878300893853155356) (lf 8560262128882793775160) (lf 1224988445433233416)) (node (lf 3154452497) (lf 105557948629008) (lf 3154452497) (lf 3154452497)) (node (lf 121510599237781) (lf 7084360467899201519662) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259766) (lf 1071947981182058534) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12416376981) (lf 1134999476013858856) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 7084360458003596869660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 7822284278442500816950) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 1062977065811017832) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7231862344203410636812) (lf 1597587)) (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 864777996316704798) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 738675560435449868) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 89620801110032) (lf 7305658333195195957270) (lf 9597722763)) (node (lf 11611234443) (lf 963857187447488528) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 954855486422417448) (lf 1663051) (lf 1663051)) (node (lf 2105583) (lf 1130494776001740822) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645553156114) (lf 963877533110681628) (lf 8707836088069808390212) (lf 10182981059645553156114)) (node (lf 12282388627) (lf 116554675683344) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 7822284274044454305838) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862694456) (lf 1071957876786708536) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1777849) (lf 107213927055404) (lf 1777849) (lf 1777849)) (node (lf 4362543157) (lf 864776896805077020) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 105559559307328) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 140754334613612) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 7969885229540465754124) (lf 11074084997)) (node (lf 127005338427527) (lf 117660831105096) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575609) (lf 1134993975838244894) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 1098963530625744908) (lf 15638257831) (lf 15638257831))) (node (node (lf 80999653353768227677749252) (lf 4832124944) (lf 9076626836764408348708) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 819749693805658128) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630351) (lf 810742495758942252) (lf 1630351) (lf 1630351)) (node (lf 2007157) (lf 1130538756467507222) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 864780749256523806) (lf 8707908156658962727000) (lf 117108525670533)) (node (lf 134702591025331) (lf 9297870667660967264284) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076770979996205891734) (lf 963865984212058158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513899808129212) (lf 1130534361507938372) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663780156267462668) (lf 878301994572759086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 1134992876326617116) (lf 499763) (lf 499763)) (node (lf 1585320401457348696) (lf 1135023662652096584) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 9002641686692668473352) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 1153012773601722382) (lf 4764852231)) (node (lf 57728185999399) (lf 116559172075604) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 7822203205952626606120) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 891797947900542990) (lf 7315742763) (lf 7315742763))) (node (node (lf 81604190059559036492267526) (lf 138549404860432) (lf 8560262118987189125158) (lf 81604190059559036492267526)) (node (lf 61026049810447) (lf 1135002771930857488) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929188018558074372242) (lf 864785692898099244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 1130537657895387172) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429642899) (lf 774711505823563816) (lf 1153056760912593012) (lf 14429642899)) (node (lf 31339772796951) (lf 774704902646890524) (lf 31339772796951) (lf 31339772796951)) (node (lf 778333) (lf 954862082686779444) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 1130537660177088582) (lf 3318163) (lf 3318163))) (node (node (lf 1581215) (lf 819754099167117364) (lf 1581215) (lf 1581215)) (node (lf 1466523) (lf 774706002158518302) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 698139315229851656) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 8560036922513145774088) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 9003056017858387312648) (lf 1138821)) (node (lf 95119098552453) (lf 963877534855512118) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 9297969747952281223198) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 1071941932593037320) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9002749779680795328532) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 963856087935844368) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964805) (lf 864783493874843688) (lf 48933166964805) (lf 48933166964805)) (node (lf 1648378493627318318) (lf 1130512368053829652) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161207443) (lf 864776894858919964) (lf 1153040264211398712) (lf 14161207443)) (node (lf 4362444817) (lf 105559559241744) (lf 4362444817) (lf 4362444817)) (node (lf 134704470204565) (lf 7896017207143898185774) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 140748629696550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1777815) (lf 783720897659125804) (lf 1777815) (lf 1777815)) (node (lf 9076653869361651925142) (lf 810733701276532764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 963870381587365942) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 1099005862830047336) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1153011673955860492) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 963875879145463872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 516143) (lf 963857187447832606) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1130504670935449612) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 94560953065488) (lf 1153040261929697302) (lf 13624270987)) (node (lf 15771984011) (lf 783718697226534928) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 1134999473396383784) (lf 15772246155) (lf 15772246155)) (node (lf 2105577) (lf 1130511268676403222) (lf 2105577) (lf 2105577))) (node (node (lf 12147925139) (lf 1134996726765027356) (lf 9076861041537218084932) (lf 12147925139)) (node (lf 1482805) (lf 138546787385360) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 95662612480046) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 1107986673805738040) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 94564442800163) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 963856087936204828) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353181) (lf 105559559340096) (lf 16980353181) (lf 16980353181)) (node (lf 3408159) (lf 1130538762373087342) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 1153040261258608652) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 138546787188803) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 7084324435803647606824) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 140754333827084) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 10939367440) (lf 8560262117887677497380) (lf 774704907278172292)) (node (lf 846771849111306380) (lf 954857684640038928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 810742497369554988) (lf 14966907023) (lf 14966907023)) (node (lf 8389566517) (lf 1130504672546062372) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 89620801486878) (lf 9076861052532334362712) (lf 1237015)) (node (lf 103916265447589) (lf 6715371533333206204444) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 819754093060210740) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 1130538759554515012) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8117414155484147122316) (lf 107214061240366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 6715371534432717832222) (lf 417835) (lf 417835)) (node (lf 193520556818520) (lf 116554675683404) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391789) (lf 7969633025762309292040) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8707691943194918322190) (lf 9597689991)) (node (lf 7046766629) (lf 117654187327555) (lf 7046766629) (lf 7046766629)) (node (lf 97926090784102505085681668) (lf 6715425583125804515368) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 878288799225069596) (lf 1153049059096592422) (lf 96217938911371)) (node (lf 131404458746023) (lf 98961147199504) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 94564443029548) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 828753601303609382) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 878300894658461736) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258007) (lf 774704904257503260) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 954862082686812212) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 140754334302278) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 107214463893556) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 774706003769131038) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 738675560167014408) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 7969822176946659196936) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1153055654153191432) (lf 1138823)) (node (lf 125905424130181) (lf 1135014320695902262) (lf 125905424130181) (lf 125905424130181)) (node (lf 12684992669) (lf 7822239229252087496734) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 1107970729612066824) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083120300036) (lf 3441023) (lf 7969876226739257507860) (lf 9740205152083120300036)) (node (lf 1044928033423917192) (lf 774706000279355408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 963862685005971496) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 1130531059751780372) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 85767007789084) (lf 1153052358839484472) (lf 46731190509587)) (node (lf 1369129474180055056) (lf 117653516124176) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 9002984002601856041108) (lf 819750794525327406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986815065) (lf 891813891691561016) (lf 7986815065) (lf 7986815065))) (node (node (lf 1220745) (lf 878300894926897196) (lf 1220745) (lf 1220745)) (node (lf 1515577) (lf 7822239228152575868956) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1135007169977614390) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 140754334580840) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 7305739392490930634764) (lf 2483134469)) (node (lf 100617059377319) (lf 107215269396544) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575583) (lf 963857187447865374) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 1130512367516958732) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582155) (lf 107214061027344) (lf 1153056754604359702) (lf 24740152582155)) (node (lf 3020251149) (lf 92363808899088) (lf 3020251149) (lf 3020251149)) (node (lf 12249052438445024641036) (lf 783720897994670124) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986896979) (lf 1044920335768289302) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136283283) (lf 878296495940796446) (lf 8707836089169320017990) (lf 117110136283283)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1135002771931070510) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037500) (lf 1130512371275055172) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1269907) (lf 1135001672419213347) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 963856087936237596) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 9298113881832055013440) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 140753864188020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 6789068429939049660430) (lf 7231862348606289805445)) (node (lf 2751782949) (lf 116561319460940) (lf 2751782949) (lf 2751782949)) (node (lf 581699) (lf 7895981175048344272936) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1130485979371716622) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 116561319460880) (lf 1153055656032239652) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 810743593928343568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 7822239236948668891180) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 972867689868099620) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 1153055659521900632) (lf 47832447049751)) (node (lf 134702322458773) (lf 7822176177757792567324) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 819754094670823476) (lf 6510288983) (lf 6510288983)) (node (lf 17249042624) (lf 1130522267014070342) (lf 17249042624) (lf 17249042624))) (node (node (lf 10551960982613777399830) (lf 107214061273134) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 7822176178857304195102) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 138546787385420) (lf 942181) (lf 942181)) (node (lf 3309873) (lf 6124994647185017716744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 7969876223440722624526) (lf 10134610055)) (node (lf 3825541129) (lf 138546787385411) (lf 3825541129) (lf 3825541129)) (node (lf 125358554259650) (lf 7822230227550390878248) (lf 125358554259650) (lf 125358554259650)) (node (lf 68726792233005) (lf 1130534357884059662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 774704902311346204) (lf 7969876246530466807864) (lf 10671480967)) (node (lf 1071952929991475342) (lf 1135006070465789968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 94564443062316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974903) (lf 891803996086911014) (lf 974903) (lf 974903))) (node (node (lf 118208171532435) (lf 92369916067880) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 7084333436405832597532) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 7896161325630509187124) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 1130533263338471512) (lf 3383707) (lf 3383707))) (node (node (lf 1351843) (lf 954862087988478004) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 828747552714588168) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 1153022668803866632) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 7969885227341442498568) (lf 155653)) (node (lf 29140078370853) (lf 107214464090164) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 9297942726354516951070) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1130512367248523272) (lf 1876069) (lf 1876069))) (node (node (lf 13356032135) (lf 3219847) (lf 1153040261392826382) (lf 13356032135)) (node (lf 92919941079177) (lf 783712100156669968) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664485213765386246) (lf 7896026211044618059816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676909) (lf 747682760227078164) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 878297595318222876) (lf 8560181064089500958776) (lf 1140973581)) (node (lf 4362461229) (lf 963870381587218448) (lf 4362461229) (lf 4362461229)) (node (lf 119311307530389) (lf 9298122878036193493036) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805995245751) (lf 1130531060959739942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 92369916264488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 783712103512260636) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1135006070466150452) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1108004265991782488) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3440973) (lf 8707529812508821061644) (lf 1335435)) (node (lf 8412526040113757855906) (lf 105558217089088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 864777994974527518) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 698139315498287116) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 85766403489808) (lf 1153055654958497812) (lf 1006739467)) (node (lf 3154485291) (lf 86866250678288) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 92365419806760) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958125) (lf 140754333892628) (lf 1958125) (lf 1958125))) (node (node (lf 46732801122309) (lf 963856087935901724) (lf 8560181070686570725444) (lf 46732801122309)) (node (lf 12282405043) (lf 6443073552) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 9297978763947629002798) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852466233) (lf 1130531062167699512) (lf 7852466233) (lf 7852466233))) (node (node (lf 14564139157) (lf 107213927022636) (lf 14564139157) (lf 14564139157)) (node (lf 4362543159) (lf 864776895462899740) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 1135007169977778230) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 1108015258624950299) (lf 3375389) (lf 3375389)))) (node (node (node (lf 78582687194285503361908741) (lf 3440993) (lf 1153022669072302092) (lf 78582687194285503361908741)) (node (lf 127004935774343) (lf 13086851144) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 9298113863140357341214) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1062934733606715404) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 105557411520528) (lf 1153012775078117412) (lf 42334217707533)) (node (lf 59926403915789) (lf 1134999473395925008) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663119) (lf 9297942734051098345516) (lf 1663119) (lf 1663119)) (node (lf 16577880243) (lf 1130534358420930582) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 810734798842003486) (lf 9076861042636729712710) (lf 14295408773)) (node (lf 93091568025198314593337380) (lf 7822131141761518780444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 7896161322331974303790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719069) (lf 1062957274601717828) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164980977407000588) (lf 819750793317302307) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526441) (lf 9298113862040845713436) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 6443073608) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 6789032397843495747592) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 9076473702282449567758) (lf 4764803079)) (node (lf 2751782921) (lf 138546787221571) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 7084333443002902364200) (lf 1663171) (lf 1663171)) (node (lf 128108541542568) (lf 1130504671069667342) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 25840603766799) (lf 6442999824) (lf 7969876236634862157862) (lf 25840603766799)) (node (lf 7449468967) (lf 954858784151683088) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 864785691555921964) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 1130533259848810532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044239291965446) (lf 1134996726899245086) (lf 9076870070726705397868) (lf 10256777044239291965446)) (node (lf 9002857884217955877012) (lf 6641602571436743295004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 7896071253637961613364) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1071965573368102982) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 107214061436974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 876611) (lf 1130480481410842632) (lf 876611) (lf 876611)) (node (lf 3359031) (lf 7231871349203642138632) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 8781623031379431981064) (lf 286731)) (node (lf 88255274414891845003001860) (lf 100066497462326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 810734799445983262) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 1130531058946473992) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133315338245) (lf 3441021) (lf 9076870019049658892302) (lf 40133315338245)) (node (lf 128104447402121) (lf 85766739034128) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909063) (lf 864783492532666408) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 882790749048438804) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 8781623057767711047736) (lf 1543675923)) (node (lf 4362461201) (lf 105558217064464) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771141) (lf 810743595270570030) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 1130534359494672422) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14563860629) (lf 1135014319756378152) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 810733699665920028) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 7896071254737473241142) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1130533264412213352) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7305649320498383061004) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 9298023791147809767454) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 1130493675819008012) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 107212987154448) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 15772000427) (lf 86867861291024) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 9298113868637915480104) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17248919785) (lf 828747553654112278) (lf 17248919785) (lf 17248919785))) (node (node (lf 10182981059645083369476) (lf 89620667432988) (lf 8781623064364780814404) (lf 10182981059645083369476)) (node (lf 16308953267) (lf 1135023662652096528) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 7896071250339426730030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338057388088) (lf 1130534360702631992) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14564139145) (lf 954870334929666092) (lf 14564139145) (lf 14564139145)) (node (lf 3825639465) (lf 9298023790048298139676) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 1135012667535720512) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 1099009161364930670) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 8560262104693537964044) (lf 13221568645)) (node (lf 127005875298439) (lf 6443040803) (lf 127005875298439) (lf 127005875298439)) (node (lf 17248559295) (lf 6420241649148895789096) (lf 17248559295) (lf 17248559295)) (node (lf 16577847527) (lf 1130537656284774412) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 10939334672) (lf 1153022670682914852) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 864785690750451728) (lf 130304812884133) (lf 130304812884133)) (node (lf 1826959) (lf 810742496027377708) (lf 1826959) (lf 1826959)) (node (lf 8389566579) (lf 140754333909014) (lf 8389566579) (lf 8389566579))) (node (node (lf 117110136348821) (lf 864777994370547742) (lf 8781695132953935151192) (lf 117110136348821)) (node (lf 99517816152213) (lf 6346436651858344083484) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 9298122879135705120814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9335178535360133824700) (lf 1098986071620747332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312397) (lf 864786790262095907) (lf 10537312397) (lf 10537312397)) (node (lf 499739) (lf 6346436652957855711262) (lf 499739) (lf 499739)) (node (lf 1585320401457348696) (lf 1135024762163740744) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 9076428662987640897544) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3162479) (lf 7231952417295469838350) (lf 2617434119)) (node (lf 57727112241161) (lf 116554675683395) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336097181701) (lf 7895990182247599030312) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449960523) (lf 1130512367651176462) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961448974183116652550) (lf 138551552344080) (lf 9076770953051996094502) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 819754091852234768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 9298023798844391161900) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 1107975678689460260) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 878296496611885096) (lf 10671546503) (lf 10671546503)) (node (lf 31339772698647) (lf 774704902915325980) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 963869282075738164) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 1107994370387132486) (lf 3326211) (lf 3326211))) (node (node (lf 1581213) (lf 878301994975412276) (lf 1581213) (lf 1581213)) (node (lf 2056371) (lf 774706002426953758) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130484879457419272) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 1153012773199069192) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 9076842994153359736840) (lf 1204357)) (node (lf 125905692598437) (lf 100062001020963) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 7084369466302363254814) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 1130534357481406472) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 9002758786880050085908) (lf 79791760605864921497911300)) (node (lf 128105521160329) (lf 85768349646864) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 9298023796645367906344) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958123) (lf 972862741596012564) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 9076843020541638803512) (lf 7748434236364146507923)) (node (lf 4362412049) (lf 1135012667535654928) (lf 4362412049) (lf 4362412049)) (node (lf 9003002018649834406084) (lf 810743596881182766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913385) (lf 140754334040102) (lf 7986913385) (lf 7986913385))) (node (node (lf 12416376969) (lf 878297596391964716) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 9297969746852769595420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 954863182198439990) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 1130537662458789992) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 7969741114352389636108) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 963877535526600768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516127) (lf 86867861635102) (lf 516127) (lf 516127)) (node (lf 7047274567) (lf 882790748511567884) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 94568939094032) (lf 9076843001849941131286) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 810740295393411088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 6641611587432091074604) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753462198504) (lf 891797948437413910) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14295408787) (lf 1135014318951071772) (lf 1153052359644790852) (lf 14295408787)) (node (lf 31339638579237) (lf 6198817663272125448220) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 954858784151896110) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056427) (lf 1130538758749208632) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 94568939520044) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 85768350007324) (lf 101717107974313) (lf 101717107974313)) (node (lf 138553297895580) (lf 1135012667535753280) (lf 138553297895580) (lf 138553297895580)) (node (lf 3440927) (lf 140753461534830) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 9076842996352382992396) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 138551552344136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 774711499716657192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 698139315632504846) (lf 16577781927) (lf 16577781927))) (node (node (lf 85771370446980) (lf 13086851088) (lf 1153040262869221412) (lf 85771370446980)) (node (lf 1062952877763674276) (lf 963864884028997648) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 9297969755648862617644) (lf 16040648847) (lf 16040648847)) (node (lf 7852433461) (lf 882795697320525860) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650327059) (lf 86866519416862) (lf 1153051261475323992) (lf 30238650327059)) (node (lf 101716973625493) (lf 7084306414808068325404) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 819754093328646196) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014103650366) (lf 140750642962500) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1302559) (lf 95662612267043) (lf 1302559) (lf 1302559)) (node (lf 11584834534455200006170) (lf 7084306415907579953182) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 193520556802136) (lf 1135023662652096588) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178801) (lf 8559928836122088685576) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3309935) (lf 8781478919489890746382) (lf 10134560903)) (node (lf 31338833158153) (lf 117660831187030) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 7084360464600666636328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 756694358065217564) (lf 9076861025044543668262) (lf 10671480971)) (node (lf 131403384938639) (lf 954862082686615568) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 1135001672419442732) (lf 64327403610133) (lf 64327403610133)) (node (lf 974963) (lf 1130504672680280102) (lf 974963) (lf 974963))) (node (node (lf 14429642887) (lf 819747502097350696) (lf 14429642887) (lf 14429642887)) (node (lf 65424633159703) (lf 9297933718055750565916) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 963869282075770932) (lf 778267) (lf 778267)) (node (lf 3457285) (lf 1044953871208480856) (lf 3457285) (lf 3457285))) (node (node (lf 319523) (lf 98966985867316) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 9297933719155262193694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 1130493675550572552) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1153056753664835592) (lf 1204359)) (node (lf 99517413499013) (lf 105557948629027) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 7896026205547059920926) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 1130538755527983112) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342520455) (lf 3506559) (lf 7969885233938512265236) (lf 11342520455)) (node (lf 8560118005452542083208) (lf 783713199668314128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 92365419773992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958063) (lf 1062934734143586324) (lf 1958063) (lf 1958063))) (node (node (lf 46732801122323) (lf 107212853313564) (lf 9076897063737167347768) (lf 46732801122323)) (node (lf 1369129474045837328) (lf 6443040784) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 9003002017000365523092) (lf 819750794793762862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815033) (lf 1130512370469748792) (lf 7986815033) (lf 7986815033))) (node (node (lf 1515669) (lf 819749701120606252) (lf 1515669) (lf 1515669)) (node (lf 35737953558581) (lf 7896026204447548293148) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 954863183003811894) (lf 6510321741) (lf 6510321741)) (node (lf 3293461) (lf 1071986464089030764) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 7969822179145682452492) (lf 4630618117)) (node (lf 96218610196615) (lf 1135012667535654947) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 86867861667870) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 972862741059141644) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 98966985670672) (lf 6789149506826970382372) (lf 24740957888523)) (node (lf 7315234859) (lf 92364077334544) (lf 7315234859) (lf 7315234859)) (node (lf 12249124496039062568972) (lf 783720898263105580) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577896691) (lf 1130531059885998102) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 783713199668355102) (lf 8781623065464292442182) (lf 10537312389)) (node (lf 64325255864357) (lf 6715326497336932417564) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 954858784151928878) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585662906428) (lf 972885282054144068) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269899) (lf 1135001675037114412) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 85768350040092) (lf 12416639145) (lf 12416639145)) (node (lf 6510338079) (lf 963875879816708160) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 140754334679156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3228009) (lf 9076464695083194810382) (lf 1105927)) (node (lf 31338833174565) (lf 117653516156995) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 774711501327269928) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 738675560569667598) (lf 7047028777) (lf 7047028777))) (node (node (lf 94568470126724) (lf 117653516083216) (lf 7969822193439333613606) (lf 94568470126724)) (node (lf 1062952877763625100) (lf 819750793317302288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5704933395) (lf 7896026213243641315372) (lf 5704933395) (lf 5704933395)) (node (lf 134706483601589) (lf 1130522264732368932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832446984199) (lf 963877533244899358) (lf 1153056759033544792) (lf 47832446984199)) (node (lf 6936804533563976614036) (lf 7895963154052764991516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 9297978767246163886132) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 1044943975603830854) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 954870335063883822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 7895963155152276619294) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 9298122900026426048596) (lf 827459) (lf 827459)) (node (lf 3195187) (lf 7305586267904576503816) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 9076680867865308987406) (lf 11208351879)) (node (lf 7046897705) (lf 138551552344160) (lf 7046897705) (lf 7046897705)) (node (lf 116561454579844) (lf 810740298346299432) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429720636300764741676) (lf 1130537656418992142) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11745222791) (lf 878296495806578716) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 1071961176664260750) (lf 864791188308672528) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1135001672419475500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 1130512369261789222) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 107213658587176) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 783712101901647900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 954862083492184116) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 1071975468972752984) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 783713201681711134) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 1130504670667014152) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 7305793433487435923464) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 8560181037701221892104) (lf 90119)) (node (lf 29140078338053) (lf 1135006073083625524) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094009373) (lf 6715425577628246376478) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 972862740790706184) (lf 7315726437) (lf 7315726437))) (node (node (lf 7305658333200028598407) (lf 3375485) (lf 9076842997451894620174) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 810733698323546128) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736542807803314182) (lf 819747497601056808) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16980484269) (lf 1130494775867523092) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973577) (lf 810733698323603484) (lf 9002902921859335503928) (lf 1140973577)) (node (lf 3154485265) (lf 100062001020944) (lf 3154485265) (lf 3154485265)) (node (lf 121510599237829) (lf 1135001672419639340) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805189939383) (lf 1062940781927301158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237141) (lf 92365419733032) (lf 1237141) (lf 1237141)) (node (lf 135802102669463) (lf 9297942725255005323292) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 864791188845625398) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 1130538760896692312) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3457357) (lf 8707538819708075819020) (lf 1597579)) (node (lf 8412490009117514285188) (lf 107215269232704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 7822284265248361283614) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 1130484879725854732) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 107212852920336) (lf 1153056754470141972) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 86866519113744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532535098123534404) (lf 1134999473396219944) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 17248936169) (lf 738675561106538518) (lf 17248936169) (lf 17248936169))) (node (node (lf 10182836931262867980292) (lf 963859940924637212) (lf 1153030369411907652) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 138546787221520) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 864786790799114286) (lf 65426915254295) (lf 65426915254295)) (node (lf 7047159865) (lf 1062950677531951160) (lf 7047159865) (lf 7047159865))) (node (node (lf 1515657) (lf 94563100622883) (lf 1515657) (lf 1515657)) (node (lf 3825655849) (lf 7822284264148849655836) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 105558217130048) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 1108015261108060268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 7969876222341210996748) (lf 9463472261)) (node (lf 100617059360903) (lf 116561319460936) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592313) (lf 963857188119035934) (lf 4362592313) (lf 4362592313)) (node (lf 16577798375) (lf 1130533258238197772) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888517) (lf 105564055535632) (lf 8560118002699601379364) (lf 24740957888517)) (node (lf 90673421238057828838834188) (lf 783720896249823248) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1827015) (lf 6715425585324827770924) (lf 1827015) (lf 1827015)) (node (lf 16309182643) (lf 1130537656955863062) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295670933) (lf 878300893987373086) (lf 1153055658313941062) (lf 14295670933)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 954858784957300782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 1130533261996294212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478164998020038606868) (lf 819750800632234030) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992488) (lf 963856088607408156) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 138546787221576) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 7969624018563054534664) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 6789149494732342476814) (lf 1543626759)) (node (lf 7046766631) (lf 138551552344140) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 783718698971414568) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 882790748645785614) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 13087014928) (lf 1153029267886997542) (lf 25840603750411)) (node (lf 7449468943) (lf 963865983540641808) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 7822284272944942678060) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 1071946881670430756) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546515) (lf 1134993975838007326) (lf 9076897092324469669996) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 6715389547731715719196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 864790090944610356) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 1130534361642156102) (lf 3260675) (lf 3260675))) (node (node (lf 1302685) (lf 1135002774548742190) (lf 1302685) (lf 1302685)) (node (lf 2056383) (lf 6715389548831227346974) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 698136016694919176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 7305658325498614562824) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9076770936559321677832) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 107214598111286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7822230222052832739358) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 1062934733338279944) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926016521) (lf 3473789) (lf 1153052356020912142) (lf 40134926016521)) (node (lf 101716168319113) (lf 85767007469584) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430036103) (lf 7822284270745919422504) (lf 14430036103) (lf 14430036103)) (node (lf 7449960495) (lf 1130511268542185492) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422740499) (lf 864776894657355804) (lf 9002983986652628320312) (lf 3422740499)) (node (lf 4362444841) (lf 954868679756480528) (lf 4362444841) (lf 4362444841)) (node (lf 119311307415701) (lf 810743595539005486) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 1130537658029604902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237129) (lf 783720896249823267) (lf 1237129) (lf 1237129)) (node (lf 7010591510958326464662) (lf 810733699934355484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 864791190456238134) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 1071984265065775208) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8707601870102859120652) (lf 1089541)) (node (lf 30239724216359) (lf 963875879145439267) (lf 30239724216359) (lf 30239724216359)) (node (lf 516151) (lf 86866519457822) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 747682759690207244) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 92369915805712) (lf 7969885235038023893014) (lf 13624254603)) (node (lf 11745452171) (lf 1134993975837704208) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 963862685677174824) (lf 1925323) (lf 1925323)) (node (lf 1941737) (lf 1130504671606538262) (lf 1941737) (lf 1941737))) (node (node (lf 10182981059645553156100) (lf 85768349966364) (lf 1153040265016705092) (lf 10182981059645553156100)) (node (lf 16308920467) (lf 117654187327504) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 864786792409727022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693417238545760312) (lf 1098979474550980664) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972878684649324680) (lf 963864884028997667) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362543145) (lf 85767007830044) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 954868679756578880) (lf 16980353237) (lf 16980353237)) (node (lf 3522845) (lf 1130537662861443182) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 8707836057283482812428) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 6443040835) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559225) (lf 6641602578033813061672) (lf 12953559225) (lf 12953559225)) (node (lf 16040911047) (lf 1107970729880502284) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 13086818320) (lf 7969876235535350530084) (lf 95118293049483)) (node (lf 130303739076749) (lf 94562832187408) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958031) (lf 7822230229749414133804) (lf 1958031) (lf 1958031)) (node (lf 8389566565) (lf 747687708499165220) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283269) (lf 878307491057238046) (lf 9003056061838852423768) (lf 117110136283269)) (node (lf 134702322573477) (lf 6420223628153316507676) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 1135002771931267118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652382) (lf 1130537660042870852) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14832345237) (lf 864786796906020910) (lf 14832345237) (lf 14832345237)) (node (lf 516147) (lf 6420223629252828135454) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 138546787385416) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 1152998479547695112) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 7969822180245194080270) (lf 4764917767)) (node (lf 3825541157) (lf 116561319559252) (lf 3825541157) (lf 3825541157)) (node (lf 46734143692805) (lf 783718700582027304) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040960235) (lf 972862741193359374) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879765196810) (lf 734173611149213724) (lf 1153040263003439142) (lf 9961448981879765196810)) (node (lf 96218744414351) (lf 864790088797028368) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 94563100852268) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 140748495478820) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 783718705078321192) (lf 12282224791) (lf 12282224791)) (node (lf 65424767508519) (lf 7822194192156302082076) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 98962489540660) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 1130538759688732742) (lf 3350935) (lf 3350935))) (node (node (lf 12886196380) (lf 864790095440904244) (lf 12886196380) (lf 12886196380)) (node (lf 1400987) (lf 7822194193255813709854) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 698140414741495816) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 7231952413996934955016) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1153049057083326472) (lf 1335429)) (node (lf 99517145063557) (lf 100062001127478) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 819741998432305182) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 1098963530357309448) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9002839851673342902292) (lf 9740205152082650513412)) (node (lf 828755251310133384) (lf 1134992876326060048) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 92364077596712) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 1130522263658627092) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 85766739353628) (lf 1153049060304551992) (lf 1220629)) (node (lf 1369129474180087848) (lf 5100863504) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8117540287063797563540) (lf 9297969756748374245422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913369) (lf 882806692436803640) (lf 7986913369) (lf 7986913369))) (node (node (lf 14563860617) (lf 810742501865848876) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 963870381587398710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 1108013062084804712) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 105564055797824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 1134993975838048286) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1130511268005314572) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 107213926793232) (lf 9076861016248450646038) (lf 1155085)) (node (lf 1417261) (lf 819747494782369808) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 6715398563727063498796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 1130512368188047382) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 878294296917508126) (lf 1153055658179723332) (lf 99516339626131)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 963865983540854830) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 140754334187576) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 94564442988588) (lf 1286299) (lf 1286299)) (node (lf 12416639157) (lf 1134992876326420508) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 7896161332227578953792) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 140754334629998) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 9076861010750892507148) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 116553870311459) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 774711499985092648) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1130484879860072462) (lf 15503777959) (lf 15503777959))) (node (node (lf 94567463469188) (lf 116553869975568) (lf 1153049058962374692) (lf 94567463469188)) (node (lf 1062944631225090188) (lf 94564442800144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 7084369473998944649260) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329169461) (lf 891802896575283236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836371475) (lf 107212987531294) (lf 1153052360986968152) (lf 47830836371475)) (node (lf 134702591025317) (lf 756690504137375772) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 7822239241346715402292) (lf 5973401685) (lf 5973401685)) (node (lf 1720439936224313406) (lf 140754334285892) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 34636696838159) (lf 95668450983982) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 756691603649003550) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 117654187327564) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 9076437670186895654920) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3342703) (lf 9076626824669780443150) (lf 11208302727)) (node (lf 57728185999397) (lf 1135024766928781398) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 810740296735686696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478765) (lf 1062934733740933134) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222795) (lf 878294296783290396) (lf 1153055656166457382) (lf 11745222795)) (node (lf 855780147877691534) (lf 963869282075574288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 954857684640301100) (lf 64327135043605) (lf 64327135043605)) (node (lf 974951) (lf 882796796832153638) (lf 974951) (lf 974951))) (node (node (lf 14429905047) (lf 864783498371137576) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 6641611578635998052380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 98962489573428) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 1130531064315183192) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 98961147322420) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 747682759421771784) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 9002839845076273135624) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 7969633027961332547596) (lf 1335431)) (node (lf 125906229502117) (lf 107215269199936) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 819742000042917918) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 140747891343368) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342520453) (lf 3539327) (lf 9002983966861419020308) (lf 11342520453)) (node (lf 1044936279962468488) (lf 810734797835190288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 1134999473396187176) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 1071941933398343700) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465157) (lf 954848888546943004) (lf 1153055657374416952) (lf 29139004465157)) (node (lf 1466419) (lf 138546787188752) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 7822239238048180518958) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986683961) (lf 972878684984377400) (lf 7986683961) (lf 7986683961))) (node (node (lf 1777813) (lf 864785697394393132) (lf 1777813) (lf 1777813)) (node (lf 31339772813353) (lf 819740900531290140) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 9298113876334496874550) (lf 8389402717) (lf 8389402717)) (node (lf 3162391) (lf 1130534364192292972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8560117989505461846028) (lf 2483200005)) (node (lf 127005338443943) (lf 1135012670153392192) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292319) (lf 1134993975838081054) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 1130522263121756172) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740152582149) (lf 107214463729680) (lf 7969741127546529169444) (lf 24740152582149)) (node (lf 3020201997) (lf 954855485616750608) (lf 3020201997) (lf 3020201997)) (node (lf 12249124504285601153036) (lf 7822203208151649861676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662547) (lf 1062934734277804054) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 783715955963707422) (lf 9076770970644182138950) (lf 12147990677)) (node (lf 64325255864341) (lf 7084261378811794538524) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 963865983540887598) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585126035516) (lf 1130522266879852612) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 1134992876326453276) (lf 106115288703145) (lf 106115288703145)) (node (lf 778327) (lf 9298122889031309770816) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 140753998405750) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 6789077437138304417806) (lf 1006706695)) (node (lf 22542605918217) (lf 10939531340) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 9297933724652820332584) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 747682759824424974) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 117660831105040) (lf 8560118003799113007142) (lf 1171471)) (node (lf 1433647) (lf 864786790262095888) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 819749696624312364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 1044925283906158628) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777031044682629126) (lf 89620801650718) (lf 9076861061328427384936) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 756690505747988508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 864790089333997620) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 1130531063107223622) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 963877534318641198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 756691605259616286) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 1135023662652194900) (lf 827427) (lf 827427)) (node (lf 3277107) (lf 7969732104954111623176) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 1153030365788028942) (lf 13355835527)) (node (lf 7046766601) (lf 711654505045000208) (lf 7046766601) (lf 7046766601)) (node (lf 125357547602052) (lf 9297969753449839362088) (lf 125357547602052) (lf 125357547602052)) (node (lf 16980484331) (lf 140754333843470) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745353871) (lf 783712100156727324) (lf 9002893914660080746552) (lf 11745353871)) (node (lf 1071961176664227982) (lf 100060390408208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 954857685445673004) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896983) (lf 972868789379727398) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985488007) (lf 107213658619944) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 783712102170083356) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 9298113875234985246772) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1130534362850115672) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 963877534721294388) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 7822203200455068467230) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 882790748243132424) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 7969876220142187741192) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p41895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352979c6c50e154bc60868162a5df043409652ed8c921e72975c5f70bf200b2974c45b06ea4a6495f92b1a562205a973c63f090d4b962e28596a5734ae43e7520388c6191c90152e38c761a4a970c63b090d4b7e0e6804f01a915362a687cea5bb019424352db80ca4ada96cc88510a2179a12ac1fd04a94b5e32492d58c3e1992969d23d01254b4628983590dd94aee4089250a4ab019495d80928137190492a40998132000404d52cf870a0952966c459006e11da960c46125814b2e35e87430dcd4b263d387b2a58f0ac41fa523da47a2012962c03725554b0e35e8708a583015c24052bf83ea190c11b52058c964812923c1f506da491c04c52bd85c608d295dc78725731fd440c9250a56f116c31f852309114ad600880210c52143424052a9a552025a959c77d012d4ac641f87cca55f121c9138858a55b0b9411a52ab88b218542788476a5531e1c2a6c7f51032121a242c45b0909152e2a585850a994a9e2b384e10a914a9635e86290c054a8e2798476a45b18a4286922ca30311848c052a1806e025a94fc04f039a496a94ec375250d4a6e1b38814a53318fc2958488a52f217c94ac097252720fc3c243978ca601e42484395872a0f841cb5291808e49b2947c61d0cc9487e0f9921ea51b1b9c19486eaa50f07d4943528b8f921e4e43d8792a51307d41348235248a025a943c63700da08da942c1f5021a0db411b87a382c61f2c1b3c8730f45053e10b814f06c70d9c1ec8362a50706d42dd84350ea645dc0ed51c7810a471a940c1710b8e1522378c1410b621462375c6f10bda1baa93fc6d30daa36ea93ec62d045549ee05580d2a4f31af437452778d7a18a43744257887e110412b5275887a0e3a939c0c5177921863fa8860901f220c4078486841707cc01d82c5041549c635e91a8a4df02ac080526d8156035a388c7310eb51c3638685f50e2149ae0fe92698caa095a933c43923a5499644f87f387aa20043f9526386f2226c3f3c87f0fcd498616a82dd0556035292fc70b0e120e342a3525d870e151a92dc0ab01a949660de81b701a9495e0ff82ab005948e60329238a4ab0dbc11b5253803e180a928c643090f116c2435159a2b21c8c3909110a2b344743939158a49f116c0388488a49b0c941fa524b87ba0fbc169524983fa19443015247846e49163ff877ca48701cc90e5241a4822bec3688af4a4831b4c36a8b2ca47f02543ddc7bb247b22143bf485d90ba1f6643d87d8a477197c11a87ff10b11f5644187d4a473116c2438095246f203c91ac8830ef948ce15482f6a4633cc419d8ea0a45f1b4463d482d90fe20b2916c461009a1202444c6030e661b0c2cb477191121dc442185cea4570ff42245229911a21f639587738ee621f223ac45908e9489e441880ea44b0dbc641522383e6082a910c7330d7e165a90fc33b0c1a00fc106521d855202c4080521b8dc61d2206ec1710b8e079206cc0d90026037290cc6df0db2180a90bc6f90e9d15be204867b0e7d1306424884b0ff912f625e856f098148562cd855f0b9520d629788350f691d2e39887490e961af43118602a42707ec025862b06ae0a3c114521180ae11f23b1c4e70996151a3b0c00f0ec61d82907c0af01ad48362e8920b8eaa482644a8840a40f187c23d520583fa0e0c14582548f871834105479d88c61f0a3b5c76b0f39480e29c8490a40306fc0f751ff81620bbc08051fd865a0fd2878c4630c921242876d0ed21d61c7c87850ed8e4e1c7487651fb864a0e423f4d1c10fd141c683890810e3a41ba838c71f0e3641c23f5c8730fd547e623081fb00b200b23ccc8850f3121b6441886ca3ef10340f751f58986131c8f9c53f0b2d47c673d8e790b2d47be8e0885aa3db18b402c847e901720fc40551eb8b6607ba8e0c8850f751c3e35e870e8f8714ec248476f8ede1f0a05ac1bd01691ec68e087b0a3d3193c32b82f8a3cf084c01651df8996477a8f2c5ad0b42341a8ebd1d70f61478e34682fc8ef71ec43bd91e1908217428efc4c905f9477632a8254a3b707f412b51d981fe0bf28ebc897108147560f38b7a8273052c09c802c828b04d40a2802ca3a70aa417e51d1a38617428e7c1fd0cae095a8e6c8070f1b21ec3c6479b90e61e6a433c87b10cd472e398874aa393221440251c78cae0952418c897106147163d388428fa7222c3e951c3a2fa210a8e0c897110d20de4258836906b1dcc41a51bf901620fc3e051bd881e467a8ddc7e110fe1ea28dcc805110a216a8dbc4290866349a8dac6d3080a1cf28d9c7e110fe22328d8c2a905f146be2f4870aa35b1ddc44851ab816e19d48cf51a98c9a1c2a8d3c895110d4676201919ca34b0e648d1c3e9060146860ff820107e9467e15482d8a33b16b4369873ca337461c22451998ff21e9e44587a6a32f084420a82d2a32b11942338596a327233c466802ca323136c297518f864a462a8c6c3ff07fa2eda8c5c2a9082a0fd28c4c1b30b5a071a8c3d17d0ff1461621284231a35460e2d6873ca30318a4240484f8f721ffe44187c48ef31de43ff475f8ebe213c2f3517f89c214628bec88b111145ee3fb9179912e1ec28bbc89d0f6f212c3db4895912e22528bac0b705b145ce20a82d4a2e3225444b87f68eef1ddc3d6516f836616841fe81c68bab06d42de842703b5174e2ea856b0ba545b633983ef0b2d) (q (ReplayFast.packedGroup 6 0x13a627486c5022914162858504a67f01bc99f470f8caa0e34387538d9082173a9c5c43708a94e262e787df108517662ec9384a60f01ac97082e7260d4e1e192835c84af195412940f18562180a077c2572705001e078800701dd4e161738692a70717240f246718ce202b415a538184c620a28e6c611014a00f416180cd239a11d29bfc63704ce485a239c4f308e54bf603692fca6b31af49ac537da44e49429bdc61508ed4de63058856a6ef172421f81e4a6eb0b8c11a47658eca03b29b9c61f08fd485e1719216a6e3191c332536f8a4a4a129b6c4f32611431e1468077014142f632392c2912f225c863826721791d963c98764a6d7190c1319284a6d311fc23e86290a31460605287608a27144c8c0536380f243c276cced71db2165a99dc367001d469621e91a4a61f0fa41cc5309a57a182c020885b239211da974c06905c618dc11a52bd8c16197a952c64f09214a66928928ba5624afa19bc2bb066e1dd2944c06b243545b68b69250a4bf189423f5247887a0e4291dc4b10059486e928864305c645b290bc0ed251608d28b6c81921831f3c11a489784fa098c860488b8ca2094a442c79b001d220e32b849090ff195492f487980c64a22439c269248d215e31b923a90ab181c9ad47a380e21e8a429c0712611212e39a916c9093017c99d483f80c64af22efc06d0bbd20f623092a4907701c4974483988b64a62414c071261d1f0e0f987c2904f1cc490d48238b7e485a0e3c1b3038d07760da81dc841f07cc107420983e60822106c1f3041907260d981c8839706cc0e541c583660712239c45908e511e622c847883bf06d40ef41db836a076a0ecc1b503b108e60fa8238846307d4118448988b6122211ac1f5046908ce0fa82328917116c2454801893e4d8a3d7c8010f5d1fd64258848854f1fd4153476d8fea1db23c3c7f50f0d1f4641f87d08ed320fc3b44817907e205a022c8790089208643c8826903721e440d479590f21e523f0c87f0fc11f7e44587de8eeb222c3ba481f9116208a3f7c8970fdd1f9644b87e489bf21cc26f476790e61d9a256c88509590c8e44283228f1722143c547dd91061f723aec8830eb9179e42b85e6903b21542f347f190a6179a2bcc83d0af11fbe41c85788fbf20ec2bc44df9052137a256c81f09591f7640e84ac8fa3208425643d58fe20f523bac7ef07a90c8e3ee83228ecf1f7c19142a78fa20a9a022c7750089003e3b3800e8ecb1d94007475d8eba003a3b4c769001d1db63b6800ea5c301ac97052bf80e24afa1cbc463072d4b6e24d92da84af07f412b527d83f649f2105c61304154946038925081bb06e406e521f84ee487a908c4612421481e23092068f3b020c3ce51ff80fa47fa08ac1bb02291b2639986c8856b07fc15a425383fa094a128c1fd04a1074e0db81d2845707ec115422983f608a2112c1fb0449089e0fd8226849f07f4127447d88c211f2339c7350ce51d2639887488e8f1cc43a3449188c61242198c201066113ae23384ea844707ec11141e5837207923a6c7310e99460e205918288ff118423f447b88c211ea8eec08123b9150e3298542a40b020490251cf810a473a8f6c46123d94d9e1f483e307214d9601685f704a54cf60b3802c85bb0a2499e42d785ae0f6c16e52a3893e4a8a9b1c041254548ee133923aa6c3118c29c8396a6bf189497d518f887a463a3d6c7ad07aa212c3f8535d80ee0a2496747cf8fea1f3a9adc27d0cbd4bf613592fca6b31934384523b83ea0b9491d454d8c6a15328eec1fd071a47729abd2af0cbd4d563b08810a6a716342a753518b8a15229a7c1fd070a195412852cf83fa4b3a415c88b10554a8e22c860b25454cfe22d933ea69b17240f7447788b211da11bc1f5046d4bf60fa863725f94d2e20c83f4a693040c04a5269810207f41c69268a597188c96553478c6a121a001c00301294d1635e870aa67b07f499e53438066025a9a0c0f700594cfe2928488a55b07d495651c783fa0e148e3533d8706471a99dc63725794ce60578596a66f182c318865ea5a31af431492d0a59f195496753358d7a48d632a87088f1f48d43c748618f0e218432f533390c21e1a3c2c09105861e1418c883f0fb54cc629c870ca65f1f3c2f387f510ad4bb604192ec8f8b1f14441932d8efa0242282c5050b2d134e26985968a87118c041854309214cae083809090a31a4c2f3886f110a2142942c06d25094ca629c8708a41b16ec9065327886e0e4a992c6670d2521964428864a64703b443dc8830f1d21c643d8870a6430b0c30884b925ed4c7e032810d0f454c763ea83188f470dd429587a3257d21de34987cf0fea21da960c61f0a1e4b023f6c8970fda0f5298dc10d263313cc020812ca57b07d413292bca62f4c1c97053098a4a4c2298ac7870fea2064242531381ca48e2984c45b04d24c22988c097248a4c3a984c64326124c3e1b692bea61b07f48e3451fa51603b228dc51b0afa147a97cc07125f14ae603892b901354c2e323870e890311842405309a5621222983c0ed0f26204a982c58d0b0e1512981c3e905ed4aee30182b10d2e0bf2402c805110a01c495d47d58faa1f12980c64b051a4b5297fc04109e6043423b816310061e7e441879e8bbf177c2eb92fd86da08da97dc46100a611fa97cd2b72562026e0fa809aa5ef199c33e52f5839a) (ReplayFast.packedGroup 6 0x1bcc1c94fe784760bda7eec65d202d3f6e8558fdd00e201bc7ed4fdda1563f9c0368fdca15701840318065215548de031849b0c86025c91b8488a7c718649e153cd8c42012c113532b80be4caa9e4d3c10f7602620e8c04f02a206dc0e88596a733190c11a534b8dda1b9c192934aa47f00d4084923f0bd54e56306865ea54700cc9a1923d25454dee27b937a911701f4445539386da0ec29b9c78701314d2601984a1274d4ab60288226a2d30cec104516784e2185c1a080910f76083219ac055066945961438228a2bf0fd43608330a2a70edc1c9514581020e0c12a5119a526024286cc0550c560d6c114505780a611f27d4c107255917ae30693c28a6f18b429b400b80161aac8b445d9830e0e4a283c5fb0bd61bb2005d1652792002c8af85d920ae141c7d490d921eb183431893ab27854066018805f26913ea680c9153228a4a4c42f8fa8a03345143be87ff22ca4f249c99019223243d4899c0630bb544668a2929310be141c8b2800b22be18c49e492bd0cbe44cc30286090e4e01648b3911906ae0a0c11451458a0e176482b93c92726406485bc1090131422e29d88829f53141c8b2800b22be18c49e4865f257a1814304913322ce143429bc0590901147e43080948a0f002c8af851f216e14dc86c860d0a0d14de9c990190016457c25191ed2265147e2ec90570016457c9c99019093a4514252915326e645943ce8657099643d4845806305da029428f93e28a0f176482b800b22be4e4c80c849d228a4dcc01893c900c202449c990190016457c2519133094a454c24e91450bb2415c01893c91f523e9c3bf877d23821ffc1068537272a141c851c4c30a65141e283847b242218a4851834122cd14de005915f22ca4e4c80c808500fe14da9cad3932032002c8af849d228a459444184cb0a6f43d49f1908a8a6714dc2998596a6e74e4c80c810327991766005915f27924e4c80c85d9093a1294251914522a644cc02992fb23da11f430285e90c524364276850f0f3a459c01a90a3216e0d040868fa5a73208322ecd37327924e4c80c8fa52116017c04b8fa521164594005915f0c624f243be929310da217c2ec865e9f4b3e949ca53e385da4e429efc65f274b217c94980989f4b4e4c80c806522ca002c8af863127923e94029913326af182c9ab4fa5a7264064032916527923e9484592e110321e1c04b9373a726406401a803721b244cc97ac62d25f53e96055939320323e9401992f521454aa631893569f4b002c8af9393203201948b286312551002e9c990191f4a042482b927b226600dc00584cb228a4dcc8b2863b00ca4aa69e492a8901f203c3dc527b8c3e4bea7d2c00b279245949c990191f523e9c93d914500ca4e949b9849b092e415c8a9913300624b0485193e30efe1df48e087ff0bb643d4325807d27be436415f93c30412185c19d91671f4a44629f1d3932032415c0188090a74b459493d914527924e949c790f4a74b4e94899916524f6451431d93932032002c9e48fa91f4e01f49ef90d9006a48e29efc0590fa5144e02b8512a74b459493d91450c764e4c80c93c9255b00dc91c527b8996002a7d2c28b251d1f4e14393a489a7134426945db8c7a4ab2163c1cd24f5002e8b293932032422c02f82e7020e002c88c85db0ffe489c43d80a921ea192c14580ed0146029482b82c7228a0214986825307020bf415487d3039a013c06d47d3a116002c88c9393203245942ed87ff015243d4145922710f6017c08382e701da029482b82c7228a4c341b48085240a42dc3cf90a3021a058c29090f08bb7002c88c85db27264064083805f27924cb22edd393203200bc01a803321b2428c19ac2910c420c6e1aa822880174e4c80c800b005e00d401b90d92266188423f42c7a6e64b82054c63d107d003619e93de801745947d293c905ce4e4c80c810727ca017c9f1877f0efa1e043ec887b000e03b4006800b0152470418c831b07f6111c2e18753113222743e987750f6e0b1c19a81db041a0dac2ed8322a7cb4e4c80c810722ca0b9c02f93c90062029499193e3a726024480c53e18c3211d29e9c63d0062040c9e953df8c2e08329eec497090d4f6e0a38360a7b30c941c95399a73204b29ebc4f3237d4dce9c9901926e6125c0299132a7ab192494753d385da4f4604a924504694f3e40b8486a79b132c8455323a6461df29e5c65704a5024e0498486a7934e4c80c93c904e243629b9d3932032125c9b953c9a72640649e4826521e94f2612c9393203209fc8af8621278f192c3324093a46e024a8dcd1b90cbd4f1603493bca78700ec15f9222a783010419d820ca77f01b41b68236a77b02940829216a77718ac114539383524e4a9dcc325087a0e4a9dbc57b0a914ed620a919ea7671924332517f828e45fa9d8c16b02294ebe149804b00ee4e929d6c621044d4eae8e0885b0cbd4b9627092e4a75301c432192aca74f13cc23b5373a6e644ca9c9d15327261c9c8af86b322d146fe30c9223237e11da9d2c64b0c424e8e12a82530452463c11353a18c5a08a29cfc3e305b14e763168226a677043499d8162a6ab0434052803908b64d5499f539b80821164086888526354e663cd87bea72f0e6c1ca836d19094e562659144a727069c88c53918c6e09b411a538f8c8601c4172916c88e70104239488b85ea222a285c43f0725))) (q (ReplayFast.packedGroup 6 0xf412c8285050e383c7c58109092e019404a94eda6664af2a66c3dd07de0b64a5c81bd037607ec01681b7135223f4a7883dd07de0b640de81bb297207ec0168203279e0f94a6482f929d952e69e783dd07de0b640dd83e5037a53044d494ef05f207f401694cd297239043598e50a99b06dca6654f1a9963912a77d4c129db530ca7485950376162c0de94e503fa00b4a75c46309ad53a60de81b90201539e17381011c455306a7394c11c89539e15f82c31dc55396a7282e705c63c2aa72c5950b16160c2c88e5f299f0b948f853cf87ba0fbc16c81bb07ca06f4a6793cf099e0bdca7294e703f647e4a70802d08c653a47178e231c6a38e4034921b092a125c72082931bc553a616194eb2985539e1f283dd07de0b64a6784cf05ee4f3c0dd81bd29d20b0ca7394c3005a1184a75c9a909723bdc1718e66a9d338bc7118e2b05c60b04a6154e787ba0fbc16c93cf036e0b0c47c89a9018622d2a72d4cf04b2538435494d0a9c306ec0de94e0a9c7491404a54e1844e07ec2f7802ca9bf109c22449a9837606f44d489ab00595376a6e825b04e237daa6ececf04ca37caa68d4d104e6099c76754d19dbe096c78153cf87ba0fbc16c94cf037606f49e7802d29a23d142f8847ea9a33c1c0fd8ee304b639149f187b90ffe53442648f60a9a3190c03894d0a79f0f741f782d9299e3c1c722846108c63d147b0803d0c8601c49e78ee3057e186412d92230f721ffca68d375099e39da9e7cf0708c63d8432184611e8a00f42f7822704b24f3c7c582931c1e042424b9238a79f096478384631ec201c432184611e8a12549e780710c8606f40dc87cd25d208d473b82df0201533e0dd81bd03fa00b423084630bde53447228f451ec200f4a678ee3044e096414282871c1e3e2c08484a329b718d491c54cf836e0afca6754d98d523e2aa68c46108c6532416086131356534471a8e3900861aa47208635092a535e13994d5a7561f0aa68c4b929a1534e3548f40a9a311843558f54a99317bc2318461036e532416194cf9356533647e94cb818622daa64ce351c7238ac308822704b20a141438de31c8200dc25180650c6a4a5c32f54b987ba0fbc16c8e45037606f472494c703fa52e4016825904e617bc1138e2aa98f3924722860707ba0fbc16c81bb07ca06f471782f905ca530c1608e2b03f647e40168e3508c638e4a62c071092a215aa61c1bb037a26544c8802ca97318c430381bb037a07f4016846108c638d471c84950cbe216491394bf297253061608e2aa97f07f40dd81bd297e096413f8de3009600b42f78226a97f06f40dd91f91c6a18c40fe94bd005a118c2f78e39044e125414292dd1bc552f60de81bb23f238d4017804b1bc6128c32f885f2526025c99580651c4652ee2658e38a973118c71c84951349209e2d78419104d52de1ab8224a96b03240e454b384760ef414f54b195ca157c57054af88ce118c2a354ad8b3e466c39f54ab8fce1feaa54c1ff03fa0bdaa53c5bb036616843ef54a5855e0bf2a51c6830cfe180aa50c6db0dc2180aa4fc5bb27da527690485cea93717d42f486eca93308ec93a829f07d21a9c17c54978b42521a9f6c42f27d952562d09487292747142e754918b42521ca47d1c50ba1161e2c685870a9152360ee948ba3ae173aa3ac56728e9522644a9179086a517c0ee868d01be135a9a9c5c526a6135aa43c40701820722a42c23b05f5520e1208394a903107c3a454498b665122a3fc13f06c551f6315822aa8f708f414b42ff877a090414b42fb85fe0f8c17d54798d3a0bf22b7c59d0ee215baa3bd22109d5354e1d583a51aa551d60a08516a8e708ec9b3d36705f150561d594148af31de42bc452f8df214baa38d17d27f5372e36986d51b9551be346822d08720be2a36c65504a151ae2cf91b4a8d304c4a33c4e70229519620991caa8c701f412754618a86220c1c8545f886a170c3aa545d896202d2a2dc409080e2edaa2cc627044d504e08b941286b30d6437452658df60c849328752a7eb1cac9fa8752a3c7037c8f154578c4e0892a2ac23b05f10d1619083a10689514e2cd85610b95514631586270e994fb62dd93eca89f120c26b544d8ac213f2a25c67b0b521d02a24c41f2395511e2d4856ea88b08f4016452f89b6155c2975443905a13f2a20c24724e950fe34286810c05508e2df9422a87b10a43a9543b91264feaa1cc4050dae1cf2a1bc32706b94fae2e084350df24fac9fd543584220d72a19c625090150c63798153072950be120838ea85b170c9f7542b845a0dda8d9c40523661cf23dac7e70f6950a6314847ea84f194412844e389c60452417c7af105d22063bc8880a84b45f439e54238df21d4aa10c2d905a6189c114541f881616b433a873ea83b04fc1b0541b8e860b52a0cc21106bd505e2708546a82b1b543954b8da36a2e32a09c6cb06c1504603e802ca81f1b443698d6aa81b1a1c8e5540b8ab6174aa04c4350ea6501e8bb81dca80b488437651b3a3660d1aa01c89922fa46d2a00c3e905a94ffe1f182d4a7fb1694368873ca7f71b448c153f9a34e1cf29fbc72b27eb1dcc44d53f38a06165a9f8c7030ea54fbe21793ed8df61d4a0e5c12303954fae8d38752906f20dc44e488f8c56089225fc88f104212fa9f4c05724bd4f9e28886eaa7cb015411141df886a077c3a990ab82a6) (q (ReplayFast.packedGroup 6 0x1adc3af4ea38c960fac2c89205259e3a8c31092e38c063a9ea5b86c89d47162c24185910a9e3b547538eed097214ac67c4c57802e00641f5859100b23b7c7518ed08edf1a4412c83ef07ca0c7417c85830b1616542c8884b279e005c00c83eb0ede315c234878504e609bc7058dfb1d47192c30f92cf0c064a3c3644c578ede378c9e7831d0d22315c33382df1bfe4c84431886d25c652e23b7d3cf0096530402683dd07de0b641f2831d05f21a4462b81b70b1616443b787851c6a09cc1378f411e2e4d7490281ad1ea23ac479e85490a4e2dc467c80c315a91dbe1f783e5063a4f3c02594c10b06165402486670d220be416f802f07ba0b642c585910ede38ac990886310da1a4c31d91df1db11dbe12c83dd0b060fac2c8827304de1dbc25c8e411c4a38c4325928f035a392c28c836509ee0d04667476f8c22199c0db8b6d0cfa218c434886b10da202c3b7869308f2083c31786390246095474483851d45315e70994bb04de069c7954691863a4f3c017869118ae1e14160861324461ee443694bf1c2601347a454bf85be0fbc1f286670d2618eca5c804d23be3ce2a5cc3ef07ca477c7014c5787ba0fbc16c82df07ca0bf4a5c94bb0cce315c6f1932110c6477c43692e31c05315e02594c118ae38aaa5dce1300963b9aa5cc611005e0b0491187b90f7a21b443394b91c92384c62bc4b9013e315aa5cc6670d264c8431d94ba9d0b47043eb47858f0a01640268df28f0b37fc0258ed48d230fbc1f2831d05fa0b7c9e7802f0f0a5304348861324461ee43de886d0fb20c641f783e505be042472491df0cce1a4c31d8e388f0b0fbc1f2831d05f20bf416f93cf07ba0b640dd81bd23f21e140848e4929c2477c3338e390c7601943498487102e21d23c2c055037a06ec8fc82df005e3a14a5c94bf0f0a538671a8497297552fe0de81bb23f202543bf877d0f02472491387d906320b0c71a8e250c224dec72594bf1c820a1c325928ea97339247a482c30972315c10b823b0506333466c83a11e553a160de81bb23f20194a5d94f305860c643eb886526421f6e2658f388d2300bc2ca858b0b061644a608e2b02120c643ed9293012201942658ed8863b4f3c1ee83ef05b23a14a6094b929de1a4418e8df30212539ca7894e11d9d53c674294ef063a539c3488df302120f741f782d9279e52e4a60802f037a06e4a7c91db29f61e043ec94f729e153f62de948ca9f7042401785950b16160c2c8809100ca018476c8ea702ee220aa7cc62f0cae192c76b8edf00ca181c24e851ea9cf37cc12c94dd04fe094c3258ede863b53bc742831d04b25374138827304a6192c705431d8d2253bc1ee83ef05b24f3c74294b9298206f40dc820b0f7a1f64a7b831d0202379a18ec6911d0a530410587bd0fb2042418e8445226706dc4ccc1b903dd1a46a7783dd07de0b649e78e85297253042c1858b0b2a1644425802f1c56378c309827124461ee43ff94e70d2244cc71746918cce38ac309802f04e2488c8e0885b0f824a4c3dc879f03e6005c00c94f91c82192c14586911c6a11644cc875f0d6e198c30149998c7638e4265932b1c451a467188e2b03e6005c00c83dd07d6015c30f8e2506ba180c19d86b7133232d4348875ea9f318c432f84a3093a129471a8e391c7a015c8458883239e3894714852106d253d603092f0a9cf0f741f782d9037a06e4a738c4ca9df0f741f782d9279e3a14a5c94c129de38aca7a825904e6096c72092a91c5d53d6a748e2305ce027c62654efa79e01341ee83ef05b23a14a5c94c1037a06e4a7794f504161ef443387d9264253dc0808e66a9ef0b9c0828318a9eb01340de81b91daa12e465e82e729e3040472e54ef809a53c476a84b929dd53c612c804d04e6096ca7784b91e824aa477b54efa9de32f2a5cd4c11c923b9ca7894f51c2601347a484b918ae09cc12d94b8a9eb53c4724810904e22ac2a78c6131c9200bc12c820b0f7a1f043c69293101653c40268e13021247c612c85950b16160c2c8932b012247c403294f389963d92a78ce49005e06e47a484b9197a2fb423a94f1013e384aa78c5950b16160c2c88109092e03347b280e7297b132c8f84e85a79e0f741f782d9037606f48fc804b1d0a3d247248e1309720b0c0848ad0a9733c2c7c792a98c96094a742c1bd037647e49e7804b07ba0fbc16c86671d0a52f471a8de30c2252e471782530cae192c71c8e41092e019413f92a8a9730994a5c54bd858652f425c8cbd18ae53be1858ad0a97b0b0c6ff93331dee094c32b864b1e723d0424e827f18a94cce172826518993a1602a804b037a06ec8fc802f04b2085ca5e82c31d0a37fc08493331dee5386172863d00c6533618c87d504694cce12c81bd037647e414182871e2e3d0431894c910aa4ccc85b54c987ca0fac24e84a51e723cf48e788830cae1e74a63c53907253a1616181b7097218449908cbd16da333443482e5101611d423c81231d0a37ac14384a31d3152f612c8667009606f40dd91f91c6a378c30894b91c5e0a1c7208631297952e6172863d00c621de43b8234a79f0f741f782d903760f940de93cf297207ec10191f929c200b423194cd29de0b0ca648e491c6a38e471794c705f20b9472082931bc6125c4e954ef88c60fbc0db83e51c8a3e747a28f6129de0be478382e513b6032448254ef8c76) (ReplayFast.packedGroup 6 0x6ac22a478d80e2215a3c4c0a5020a4c1a1acc2730bd5062e06681bb037a062c1ac8de31bfe47e46f9827321ea384c348c6a31c3d175e2648f3886b3154406687270e421c6c1ac81bd037647e413f86b11ca23a9c77743598b06164478b8f4d1eaa0d647a8418b8aa2033423487270e421c6c2eb827f0315175e2c185911bf6385c70f8e1b06b3188c96586bd0e860d6428b418b819a1c9c2eb818b2392216c95e80cd0e4e175c0c591c910b64cdc38d872108d215442c185910c6a18dc34885150f1a162c2c88f6d1df61af443f4691819a218435187888baf00dc38d87210c161dfc94991c910be11dc99b84ed10c253b431a86370bae118c3518fbf0d223eea445c85f257921867d88fb525963eb23edc06509111e3626484cb1c92406473c4789a16e39420c5c27f006e20040c58e310212406404a8e6300ca132c78d418ba16e38940c5809700c238a2348c6230d7a4b2c7da8f130be719bc92445d79eda3dc49658f688a3f019423cc275012d11ce1348096863b06ec0de92ea844b17cc345420386de31ca066d3cf07ba0fbc16c82031c8a0c747a282251c1e012ca6080cd1ec2012402584731cee0fbc0db83e529d2133c17c8479159e2dac0618cee88f33a7477183dd07d6124c24a8f791f1606b41468f2706ba09bc19d8c4e88e73d840828acf05bb124c23940cd8992080c9e782251c1e012c77183dd07de0b6418e8f451c8a0b749f187bd0f1a00bca6080491d3a3e7423c83e50b06164426591df1cee06a417380cd0a2e11ac65f42dd8b16164412d826f04e63c1c7938f8b05ba4d749b181ad0a9111e68df84f308e706a47bc422584060f741f782d9279e0c747a28e45005e005c00c81090a3e3b8c02a82251f1611cc23c84a304fe536a239c20307ba0fbc16c93cf063a3d1400c8017005e391428f8ee300aa08947c584a304fe3a740848e7700be4064951877d25263de43ff885f25d23c1c99b8f9d08e6132491c8f6088e718cc31a8fa71ec214e444142259e8a147c771810908e6089424b84a11ec23de432484c909961e747ce8e771d7e0294173805f26461812239c6210b2a0fbc1f2825904ca09ec7838f270c96094c34886030ce6222c95d42259e8a147c77186211d3a175c3bf877d23921e643ff9227044a11cc7b092511e0e0a1c9e344738c42192423992030cca002c14382911e0e026c79344739d3a3d140db85830b223de428b847309e633c40648bb0844b1884004806500c601847b08f071d7e0a1c97682251ef20ccc98c45d78212175c30280951ef23afc03292ed1ec1147e13893e30f824a4c85b932b092e147a18ece45005e0164026805729823b8c7078e9d04e2042418e85d71ef2181475f87891f1642dc048849d00c63d848458f068f1300bc3028ebf25da315c7b0460580c202422ebd0b72656126c28fce7708f3132c7b0431d9c8a09c43bf877d23821ffc91392230bd645a42eb86050c2e3e2c7938fa108ea3de418e8f6127aa0a2c783806326ea176c73b84d51f3911d6286847a863b019424d92db18aa12247d383bd0a424c2a101d3cf07ba0fbc16c831d08ea11e410185910b06013402485170096147c1618789097233dc4308e950fb613247484861836e2db41ee83eb024633343eec1a706b91e2602687851e7a132479c94d30c2609cc31a84990f11080e23c93cf063a11d428f802f1c0e132470187dd09721e146ff861300ae37ac10191c110b61aa470582730c6a126432f47dd88ea0c749e783dd07de0b6428f84790992380c70382c3005e1f6c3c28dff00ae37ac10187bd0f1a2184066c0a5020a03323edc49319dd1e269d5820a8cd31a9c70f447988ea0f741f782d9279e0c740d485510a3e0b0c01781b1036e06e43ed84590c2212e44d38b6d17da133c67d8de70b7a16842e680a5020a210406687890f1a13244038e0308f244643ae84dd0fde19a43ee47dba79e0c7423a81a90a3e00bc3c28dff03e6015c6f582030992380c22d9119099e379c05287daa23301ac430c4cf1bcd083e13986a91c15080e30982030586082c107825929ba09cc1a086511c164a3c70b47db9bd61ee43ae810d032637ba28fc02f1bc601340258e35298238ac3ed861104e61f0c8e0885b099238e424a86350cbd11d618e84750a3e132471c451f88ea0c749e7802f099e388c083851f0fb71aa47204475863a4f3c01781090fb611d4430851f099e39ca28fc0650c0e09fc24e86350a3d21860328109005e21848e68f4100b23b7c138820b22321f028e6c109092e1dba430c60704fe127431a8861203111d601784c91eba09fc23a877f099e4cac73544758c0e16540dd858b0b0616440de91c92382082c76c91f91e7212e425184749d4f17ac3e09293216d3a8e2de84352919315e03280908fb71aa418e476f89724732348c3eb0b224b3c753431da79e005c00c83dd07de0b642ca858b07ca160c1f5859110960c7417c869104b21dbc138827f04f63a8c3ed8ee71f1e315c7954ea387d616447158e411c62315e310864b259e4b8a3edc5830b2a4f3c2c5859110960fbc1f2831d05f21a4412c876f04e209fc13d8c5705fa00bc00b801907ba0b640848ea3297212e43ed54b985862b42751cea31e82184499084b9092e21a6434880b08e93a8e31d845b0586199c3258ea31da23c5c3108611264212e43018863134e)))) (q (q (ReplayFast.packedGroup 6 0x1abc16c49a982121e146f785251bee06dc1f283eb1bf60e3c1b68b9d0186365a3c2c09300ea01dc03c8073135206a43c28e2b0a4a069c0cd8e51020a398c72f936b1ca939467188e2f26d63892715ce39020a39aa4d4ce29020a39623c2ce3d020a39ba049c0cd012626a44c7809f0f09276e71589db092a127c7ac4e2b9e723d0424c8f3c93b74aec7ae49a9819a1abc72881bd037638ac01680cd0126263c3c28e810d4a1ac44ed828513520afc77749a9836e23f4a6589a893b70fbc0db83e505f253a4a728905298603244ed4e819ca206f40dd8e2b005a118c0668093131e1e1412c859507de0f742c583e5056e0b4c1428ea71d023ce477b863500e247e44c78ef7099e4ef47334ea788c63c0c7ae864300e23a9c26793bd1ce53a9e231859507de162c1f291f89d03118c1f783e51d020be4a7494e513a6125477d8e6b1eca4ba43ea94f69d03118c2678e81092a3bec735863727893a5603492169d0306ec0db81bd1232291406191929ca306f40dd8e2b005a118c0668093131e1e1412c8e39131e38d43528e490d5e18ec72084950c16197c42c81a9244e38f499f818f1c5138ae06683ef07ba06dc1f281fb03fa0b4c35286b105f253a4a7294c31202275c0648e50931f18943eec04d08fd1e1676883dd07de024c753804b05a6263c3c28049005e06dc0d487dd1c4a3a3474a82bf06b2127c5588b4d0f82030c40593e08fbb16442c180490a2e012c3ee908b057e38f424f92ea8fbb0f740db83eb18b22d3409187dd189d1e16024804b011206dc2c185910f0a38ac74081a91db6145c2798c5916b6030455f4ed181263a9c025898f04fa09cc0d38ed09d4f0284049498f81263a9c8df898e9d4f3a9c72083ef07ba07ec00b81fd05a63b7ca6882bf1f69263e4c792a2a577124c7ba52a39d4e3d047208093019a160c2c892a325764b8c2658f5d0352066c7ba85171d32124c975c4f319314aee1f783e505fa4aea971c0930142024c753804b1dbe09bc0d38f22a57716542c594e92796135a951cf8f1e820fbc0dd83e50b0616440de8f0305f20b94a748e73020a2acca6882630c4e012c1148f23005a484c1aa8f930a3a3a6427b89dca3f30be4a7484d6a3e3390415f8edea117422c71a51cd9ce60b8c78151bf837606f4230804d0059446634e82f8a1170afc76a4fbf83f6012c0164fbb87de0f940de81b90202135417c4fb5837606f44b5896d00593ec61e182969f5b1a847d690bd1f613e9e0d58f229ed31bcc7aac5c328113d460bb81ae9c3f1ab477747c58d5a387a3c4c095248a176a3c0c0630f8a176a23ac1fb0059032e2658e728127032c7538e0b01260fbc4c783e509960bf423a8e411ce602947c782e700be042401880ed0f261e04995447584b209949e58f028127032c7538e0b1c820424018898f1f1e03341f781bb07ca06f47ae863b0f120be40fe84751f1e3d7431d8e0b021200c47a0849701253d3613d8f2281270194049478981963a9c705898f1f1e39040de81b91e9a07f47a88f41092e1e240808e729ea318ec7208109006203340dd81bd08eb118431291f9005a3b7c02b82711ea211d47ba849b24713d4674c8edf00ca042401891671f253d364c780cb1d4e3e3c31d8e0b00ca3904084803107de06ec1ee81bd1e06099417282350f9a4a4c04a84971e8247e41698edf05360afc9994ea78d5e03324ecc64909ad275601880371c69264e2ca858b09ad263e35280cc8faf00d40188e2a8bd7125c2648f5c8197033435280ca8baf13240c584a3093a175a0c5ce03092a37fa065c18b019a0fbc1ee8f5105a63d5425284a3093a032c71e8e2b1c6a38e401a862527d211ec2658e250a1a3d347118e4b00be459a065c27f07ba0fac01881091d6a032c7738f7d1e920afc2f5862527d211ec3e08e9f0a1a4a4c7d6836523e21e2e1a08c4e8197132c13f87d701963b6c3c58e6e8faf3b543c58e668197132c13f83dd07d6189492f805708f614341b280cb1d0239543c5c2bf0bd63a14a7b40cb87de0f9426582fd021200c413f81b701960afc72e80a500be0b9c54280c91a1e3a9c064811913aa27643b040cb821200c413f87d70f1647041ac8e5d014a017c17380cb131e264c65a81190ec11f5e08480310efe1f5c30294f70632396484594e49d6b0424018827f0b2a162c2c185911db23ce47b28f59057e17ac312847b0f7a1f0428687d925263da418c86050e2a0b7c1728eb51eda49a477d4f55819a1ac470f4f5183160fbc0dd83e5037a47e47a88de31c2637fc24a8e030996379c17e810505ce3d5412c8267279637da7aac1bd037607ec231802d036e2acc5428ae3042603245634f51837a06ec8fc83ef07ca09fc251849d1c6a3d2479c81090c62132c17e8e67014a017c173921715663bdc14194c89d4f1dfc0484e919efa4cdc79e488b80be0184737879d1cb117ee2fd868a83173a9c0c580cd0d4a3d44748827f037606f471e8f7d1eb200c4084863121ea019476d809523f24a4c4458f3c9ea303343528ea704fe062c0dd81bd1ea238f47be863121ea3b6c8fc8f3d257a217c9499019099639ba7a8c0cd0d4a132c1f783dd07ca0fac17e8f4d15762b84a72865723b6220c3ce853907260a0c1dc82d316160c145674f4d820e04247114ea78316381c748c0cd18af1ac44d3c3dd036e0f940dc81ef10c3) (q (ReplayFast.packedGroup 6 0xb747a280cd1ca23afc0418f610c8638d47228031020648e2728c0df1e0e2c6c0668153010e2c6c707833505ba3d14066805d1c6a39149e98d3789923e7258dc3350372033402e858b0b2201cc03b807900ea06a473b8f071ec23afc7bc85470c86149499f8c331636206407290c0866b0b747a280cd00ba0cd4707807300ee01e403a81a91cee3c1c7b08ebf1c6a3de40cd81f50c8639149aa8e9c866b09fc7c582dd1e8a0334008927b04b20fbc1ee82d904e24eb477142dd819a017400882dd1a6e01f403b8e771c1e041c728827f04e209ec7c58ee31e4e188419a91649ca3033469b80771c1e00dc03e8e77020e02147b082dd00ba02543be922725c23e74728863529b139460668d37010a3d8403e8e7705ba01dc7d48e0e9a6f0b74066805d1e0e34dc707803704ca39647b086431ca2269e7838e0f1ec2269c7bc826500ba06ac9888f269cb33c1c69b8e0f05ba03341f783e500fe39dc17b82e3020e2b824d3c26500ba190c4d38e519d7e01ec73b810729c620fa69bcf0705ba03341f7858b07ca1644039807900ea06a473b82f71ec23afc7bc854705c6149469b4def83363a7216ec2dd1c1e128c24b80371f163d847288ee30c320334010801113523c1c771825f01063afc03f8e7700ba0fbc1ee82d5020e0b8c6f78e45014a4f0c07587b89bdf03340088dee9ca303340418ebf004200444d48f0700fe39dc02e86211ca23c9c14893b29ca30994171836d2656491411842dd819a01e416e8f60819b388c0664e3580a64962711c3ef07ba06dc0de80d500a20b5406c4e17836e03626f7c1b7037a034a6f1c047014126a60dd81bd03fa02140164335806e0cd41ab8e9d1f424b4c9bd493d8502026243dc1bb037a3efa11ac3550a3103ae0fa887b0ffe08d411880eb0bc205543ae48ff8b860772454c60704da197a442cf651d863c2c4d38f7c90a716b4205873e8f170994789478582b61c0c764476fa2f61122348c4a3094a3cf2334c08527950c66132827f1e05070e1e08454838311140f7418b9d0a0c6201dc0bb0126017400883ef07ba378c01d8de700fa062c0e182d91c1e0b0c33481c083af06ac2a341c19bee0fbc1f28e1305f20b940e082590361070e3e2818a83630b9498e85da8317024c01d8de700fa37dc05d8de303160b9472c418b9bce01f470581b1053e379c0d8807d1bee099c02e807f1c06190c11a87c90fb2062c70787c723820d646f986270022070c15b83c30455070e6f3807d1bee099c02e807f1c06190ca6641b180fa37dc133805d00fe380c32182350f921f640c58e0f0022070c18c403b9bc602ec049805d014a00ec70180851bee06c49bf8e0a836300ec70181b103ae186c9d945cd871e098c1b68c62841f221409641c1a75a07020ebc1b1012600ec70180851bee0b8c1f280df07de0bdc6f1801107ba0b6470793ad05860706a6e8c4c8363024c01d8e03010a37dc17183e501be0fbc17b8de301760f740d882d91c1e0b0c56341b18d5e0964049803b1c0602146fb8de3014a02ec02e8e0b0c6e485a0c5c2c3063100ee0e0885303620b9c70987851c0e116c6f180a50176024c00883ef07ba0fac01d8283050e382c0c5862d24be120495a82d90a1e0d84115418b890637fc0c5876f0d22383a01dc093010237bc6f1805d1be600ec6f581a50d520a8201dc03b057e07cc12c810d0eba1ee41ac91691c160a2c6fd41c183620b9c70987851c0e120c6f180bb03ae378c049801107de0f741f5925f033e4ad416c8e0f1bd6385c161939d1be60d94107878a8363024c05d8de30f0a381c42980811bde06c4123805d0381075e6ff86a50d52383c705818b0edd070e15b89a88383116c05281b9033e37ac086803901da1e443c987611026178c45488c102b6122a0d8c09310a602046f787851c0e116c6f180a5017601740cf8deb021a00e43b281b1036e06e40fb81f911fe278449e81c1038616f42e681d70fda2102429c7851c0e120c06f80930326021a3c2c0930f0a37dc0408def0a4a15442c585910906151c6f180bb07de0f7442982e71c261a94711485381261e146fb80811bde15442c585910906151c06f83ef07ca214c17e86a50a4a378c05d83ef07ba388e16c8e0f05862b524d4c2bf28b237ca429c093010237bc29285510b161644241854701762b9a3c2c48301be024c11680870f0a098c0c88dfa8f0b024c3218de3014a02ec02e921681771e1405d8105020e378a05dc785012602ec6f18e2300fe01f403d8e391c5e38a413289a91c624e043e587cd0fd64a4c71a8e3d0936214a71ac9a91c6201740db81b903de067c2228e25272600cc19f80971c96125c95a8e3493531e8c4d381ab1c79269e29292368f4700cc0ce8e2481771e140848de70f0a0424049807d1bee07d403f8e0308b601ec6f7805d07de0f740db83e507d606e44d48e07033e269c0d581ef1bd637ec1c78445021a00e4131836d27021e8c3e387cb1c361e643b087eb017202ec1d8812916ce0cfc27682d92596385a4d4c1090f0a024c03f8e0300fa37dc32181f508b601ec6f7805d00220fbc1ee81b70b1616442a885250a8e26a40ce8deb021a00e47288e630f8e1f343cc8761102e02e405d848902522dc424984ed05b250cc6ff4e638bb639662678e129ca31e146fb809300220fbc1ee825929ba099c70593ad1c57) (ReplayFast.packedGroup 6 0xbd423189a9009e03b49d28633266e132474f463381da0bd423189a9015201449d281fd08d202643bf91c90c65204e99b880d8b2a162c2c1859129791f5e76a860d1e9218c49ef47a3a6e62032319c0ed257a18cc99b91c10c1611dc276865708c603ac9bd88011026083419987d701da03ac1ee85831f023a443d18f8490273b9c7768ee90cde1af431192488faf4704276860b0cae118c07680eb07ba160c10693c9066606ac7958f2f1e661e8e33786eb25961d2a3c8c60b0f1718dc32f47899daa3a343138aff059e08ac1aa829e85eb02a43c582f5005e00dc01a80eb036e06f406d82cf24be3b5217ad2591c2e014400880ed0b2a162c2c18591056e0bd48e087c31db21e2408384cf1cb90bd617a877f102202540839347099e39aa17ac1bd03720194031805f1df639ac17a81008f1702a407681b70f16019431a879124b203640178051056e3b9c40787c28f2318d407681b70f22496406c802f00a6014415b8ed50c1a53523c8c63500ca03b495793368f1703b40db8f6524b238d406c802f00a23ce415b8ed7266e47bc3e1478981da536a2f1c02f247102a607680eb012602ec008805d0152178c03e87a30f161e247178031012a4a4c42f925f0f251e2607680930bc601f43d180eb01521e2c3c4807b00ba02ec31b879113aa00c40198e391c521f5c7248e250f1a21cc3048e3125a2392a3c8c09300ba02ec07680950efa1ffc9c882e5012601740768637017601f403d8ec3110a21cc0d58f2a8f13024c02e80bb1c823c0c7c780310f111e2e04980110f22204c3c58f5c9027127440947d79c8238a47178e4f093a20ea3d1c0eb0d46024c2f1807b00fa02a402e80bb1ee21f5c0188e411c5238bc24e863510e61e8c71847d78176024c05485e300fa03ac3518f7100221f5c3c592551e05204e25191ed1e711f5e31a849d017603b491c4791812600443c58f5d1c72128c25286a51d691e2e24e849724be3d022f1c0a913260c6635280ea81530224049808501520a6c1f2807f07de0bdc02e801101da03ac264925f06323c0c7678e2f0bc63bda18cc09300ba0c647c78ee71c923d242f1c4a3247d0c663eb924b0126017405d85db0f9a4a4c04a879105da313484584a323e102a6049807f010a020c02e80bb01120c6414f84c923da03b43c580a91cf239cc72f93791ccd02a62f1877d25261ffc42f8793109202a47c747939e063c2c99b8ef68f1703b48f689d50f221e2c2518ef71d6221243e692930c091e2e3c889d51c823aec78191cd0f151e4673984a31ccd1e2e0528d368bc7025480c87a2866b474439f4319812601fc04280ed06321324a72431987ca024c03f83ef010a0bdc05d8ab281db03ac12c878b066a0c642f18aff0126021412c878b066a178c57f8093063201f407645e384fe09c476f40ed866a16542c580ed09ad0cd63c5833504b200ec7058aff04e637ca076c66f0f1609641f58591063219443e2914504fe09c47ae8e731d763b7c22d8065020e189c57f80931c8200840088031014a4924114835506ae3a64364810d269e0b7c07687910f261d8440985e327ba47b47a047c584fe3d323c5c6ad0f8a0cd412c8aff00762c6c325878a9637096430d866495ff014457f47c5866a1f141388e1e95ff189c1678226934f048c4984335831e066c19a81a904b2069c46589a70b160f941f58591218e02841c7807300f2151c57f82631dfe3bec2928e5f0c3609641f783dd07ca0fac17b826f1d9e08a41138361059e1b2c05d8b0515ce0dc41738fac95ff098c75449a79d5a3c7c2c58591014201e42a38f1b0a4a263c78f8e890b06164428b8f1709e6124c6e44335866a232e008804701250cd646581a71e460cd41318f029197069c19a827d04ce3bca19ac07724b2024a16ed23d268503ae066801105ba3d1419a88cb1e0e03ac73b807f00e601ec7b08e0f1d7e127424d8f8b1ef249ec30f92c1256a39142408e9d1f42269c01884ed021a3b8c12f861706823e92075c8cb1e0e0cd416e8f45019a00441f783dd07ca0fac06f80eb1d7e01d40418e0f1ec2127424d8f8b1ef249ec96092b51d3a3e844d38ee305b60d941a082f705c6530465a49a7a58249ec1f783dd134e0b649ce49a787de0f741f5829105b20d8493e40eb85ba3d14066801101d6269c70780351dc618b423f49a781d62c6c19a82dd1e8a023471a8e0f1c8a00e46f740eb85ba3d140758e35017503ae4d380cd013a0b747a28e351c8a02944d3825902a6037c4658f07019a017470780871ca21df457f80ea9ca3033402e80909a6f03ac9964b1b819a01e44658f6102a63c1c2c583e507d616440d481a71ef2151c793838f0a4a0db458249a7819a269c70780791ec2116c4658f0703ea0b747a2805d1c6a391405281a9034e066c7bc8f271d3a14941b6933a934f0b747a289a7020638d47224aff85da34da4d3c0df11963c1c1f783e505ee09941718ab291970cd416e8f45019a017403e808500ee39dc7b08e0f093a126c7c58f7924f6187c32592c1256a391474e8fa10062040c332828722ce3b8a19ac0cd134e02147b0845b01023afc03e8e771636383c19a82dd1e8a01740dc8e351c8a00c40819019014a2a944658abb0efe09043b0815515fd269e58d8e0f05ba3d140668e511cee01fc03d8e351d7e391401889a69ca33c1c58d8e0f066a))) (q (ReplayFast.packedGroup 6 0x6449c14f1b882a3c6a795cca510262d7a793c05309013c8e18a830d18dd3c7e05882b49e370b541a4c34907e93c5e0a681d29e27108c8cd4f0b8ef21122783d183022e1b2c28d4f038626334a77fc5c103b93bee3d388129def10fc1fa4ef382b617040ed4eef84320a82776c5ad290d3ba6192816f07253b9e1f482da9dc70c7c1b04edf839a0d7234ac6950d32180a285c3250a153b6e09f841703a53b6610882a09daf105410f8ed585520b52768c6970d36180a1bec49506f9165632185948f0309943c048a98c6e22a2767c3ff295911ce03184728a3f126c28f4ec98b365132035c06b262d37be314847a8c2f16e46f740ed8c2e03b2761c06527b90bfe04e82fe9d7f1384a3a4ebb882e507275ac41528313ac601f91689d5b09cc87a4ea980824e9a753c06926e9137e22f84de8ecf07e43b3432383f20c8a153c1f7054d12b622e84ac8fa311743e84e59880e3962727c5c31c9d39062178e409327102c4c94e9f80f2378a74ec07127313a6631594b69d231694a1c4e8d89424b12744c04126f53a16204944a8e1f14f43874e818c42459273cc26725d120e603788389cef18ec17393249ce7456438a871d0e36443a71ac5c91c691e2631387889353118c4d44e6f80b24e72735c5b32901399e14993cc910702144414e6380b249f272fc43522f222542e18e5d9c9e076c37981530a9139662d594b49cab16ac22491992969052e0a581d29ca30b9ca2f4e4f886a1d4a725c40b0b5a1e9c8be81c72826460a724c419028e1b8c1b04e45847649d2720c5bf27e138fe2d394869c7b170c8bc88951c73076c1b88752902716ac4094e35888203fc0f24e318b76173a717c2a908360b4c16a80d1019e00b411e8299052e1a8403982fa9c53387c30187330652462a712c32718ad387e11f869b2361385e09f83c306c60d7436083270c061a6c62b4e1386ba383e3568d369c0f16e42d085ce9c0738fc71e85969bff06049bb4835906a076a107c0a50072083a6fbc5cf1be748243a94def8aa646426f5c43d1fcd379e0b7843f071d34de1f483d904220b5262bc2f905fa02aca084b1b882a50041af49d587fe4ff24c9c5ad0391232e832852320c5222e0e488858f5e224c39f487380fa49aa424c77b03b9204e06181c8901b0d7409b92568f130144167822a8c67188c2f9437d806e182c31a80970efe1df48e4922708ee155c3ed437b86fa0f3c1bd45e380c64e422cad33f25624efa18cc1bb037a1e22076c341041903ae1a08c7a813301ec0c2403b81d61abc40980990bc620343198e07007603b40758e0b0632384c31885951c06118c4d4935f009e37fc6f5883b893e4db22cac5950b16513a409c0990bc620346f386331c0e03b40758df700d2204c701883b1c16126490d483b8132178c07586331c0e20346f38df700d2204c701803b01da49ec6ff84932435204e6fb803b26be13246ff8e13101e1abc705480f8c16127c42b480d8c6602642f18e07007603b40db9259099638d406c802f009e01447018dff056e37ac6f9849327ad1f5e1e282968bc703b431987d7012602ec2f1807901d6203404e8aba901b263c4ed45e38fae024c07586a100f2178a3ebc8cb24b11e4e0c785488d230e4c8e7463398ae03aa065c071019517ae02186192445178e2ca858b00e6135a2ebc02124a50bd605492950f81032e321916c8133026435780ea815318649e04099811203b407583ef036e0f94054809926be032c24e84a30d223ce492c8011005e013c02885d71d1a3b547a484cb05fa1834733805f020e0b9c54280910f021dfc3be8ef723821e7c32b8883239e08343ce852106d204640b18eb08197026405480eb26be03b47a0925909423dd424b8f5d006e0fbc1f28011009e032c2f58e991f1e132c73982fd00be02443c0877d1e061e7c32b8883239e1e74290836925e23aea04cc0ed07de0f940de81b905ea026478186331eba1e4c00885e3020e39cc26782f90201178e32185e28f27496405446338152203423182f5015206ec0de86331dbe1e260fd8051005918ce054809905ea3c0c07680630c663d0401b80cb012a1dfc8e4861924b2013c74c93a727923e9c7ba409985ea02a43198f4101da1e2423189a9009e014474c8edf0c32032c9e487931e46018475d819901323dd43bf91c92691032e08380ca8f270bd405486331e821e2423189a900a23b7c30c804f1d3200dc076809527921dfc79191c9274e06ac7ba478981d606dc0de8f5d0f123b7c167805101b51e2603286331e8200dc07681b70c3249640278e990f12041c73984cf01b23e3c15b863b101e488a3c4c61900ca00dc07680eb012a4f243bf877d1e4647248e0922708ee4dec9d3820d09da3e4c7ba83330c461bb435e8f971072066475d4633a6be03aa17ac0a9011203ac17a84630c6600bc01b8035006626a49af87888c670bd426480a905ea18cc23180ed0f2626a402980510fae041c2658e668f2702a417a8633101a03b4075935f1dee3eec0318e67020e0254a7287928c6702a4319880d80224962319c2f5099218cc305846905ea03b47dd94e5101a017c3c9810701291e4e3be92930ffe217c9c88792901b397c406806310ad18ce17a8463015226a40278633020e204c2658e549027132432b80ed020e2034409863110be4c2494984f3012e132c44546338152) (q (ReplayFast.packedGroup 6 0x4c7417d537b827e10642d981d31d7651fc735874d07c20fa402886a324da0bf29bcc5750ea54dde5f98dd319854db615484190d0e1d341ab82d4a64b04fc20c9324a6d706dc76f83f48aab029c9b583131eea3d941e18b7326da10a467d88130f4a1e9c41887f908920e9466f8325087a391411d8e4919e6054c0bb839119fe340c37985bf0aa94dd6409948719f5476634e91d8a6e71bcc727412f99f633fc67980c3025d4db61fe83fb16e54dae214831526d60e6c1e18b5f07fa11243fc87a71e554dae0538687062a1064398842925d23c8c5af8ca505524ed41fe881305aa014492c87a7231e1fe48878448a667061c71a52eba592374a717c6871a6d0ba61748750814f029c97580a71c5e0f0c18a8cb29c5f4ccc09f8417014e29f453c8315061a32cc6a78211286e38ba9aac14706c54d06379868d0ead4cf60818ffaa677084416b5333814e4bac3ad80a722662f2c1fe830d1a9e4ccc6d28325076e463c79b83af03de4c1c659533388520e9437d84490fee2254a118e4f1bc23efc62553258b6651fc0e982cf0e994c8e3a6931929414c76948829ea6330ac47d446cf8d9e31ba98bc745232a5282988c21706b94c2e10b8362a60f08ec6f352eb8626341a974c41904221a1c971d2611a6e4b4e0a1835c9e8b0ff440940a7814e3d141cd83ff085211243fb8895076e0f0c18a8c8703ce4b46a168bde9e8b029c1cd83ff085211243fc83c31e8a0ffc18a8f6524fa2d7a958c44103dd062663780e517bd02e67df81ee814f029c05c818925620c9421e8ebb1eca08ec7228391258b05dc85e92bb831e52ca958c0a70312079c189842907fe337c92283a5255f3c2c44f5245a48a337a712d30d0a9504be23584bc82570f841f48e24800b04bc002812a8313029c05c842903120c9421e83131eca08ec72283911bce054c3798bf30b86492e72791e3a2ee076a855ce4f2156076a0c4c1ef014e02e41898cdf0882478c3d288951c82062468151e3814e0c4c5b983ff102633ea77fd4a50059385e1008fa4831303fc06e40a7882a02e418a80a7036e04fc0c48325087a463c75d835d0e661cd431581fb042226243018ed1049246c20c4c13f08520aa420a83ff031208448cb8eff28fe0b541ae80d1110e224c311868104020f843bc8e170892286471e81e712c506261ff8c87194a16a40f38bdf1f4e1cf40c486cb07c23aea7d3c4292495062609f8ca50b52261439f873d0cea1b2c76b8ebb07da0ca47d340a7885210541ff80a7064a478c108823b1c8a0d740c48296a3c710f41548b5f24fa22643d990c717be38e6a2f91e311fd029e21482a9082a0ffc0538211232e0b5405b86750d021a1401d8fad0e7e221c44888930eee1de44c98d99089224c44968e3d1c5211045a440a788520b7c1ff8b5f190e029c93e844911321ecc7208caf1f7e2f7c2e18e389f7f05c471a4fa79dfe26247df8ed10cea3e9a951d0c703dd4a5605b888aa4fb45f43d385ad13261cfc05b8675276949561f0835c9f7f1cfc77f85a919490a9e365873d230615ac9f78b9e81733dd405c8325082a0a9c09f835d04223c8a153c0b9064a0ffc1868b850b5a3c8c1538eb5022e1b2c7df52538e6a0ab41fa40b981723dd2922d42d17e5374e2e18dd287a70f841eb836081733d041ff83d3061a348c60180b9248a492e4438893249338f47855245827e0ffc77f8f22a47f05b499e40b99a463d0405c43d383ce3d0418680b91a450a9e77f88910eee45ea053c5ad082a0adc3fc83d30f4e45f44c9881323061cfc053860f054d486e03980a09dff10541088efea3232d240728b8481732e142d683ff074a11243fc80b9243515562aa919089c7330c7768b8482cf059c271506381f6418a91ec2110cea1b2c58d4eff86ba0d8c69b86cb0cea1cea435c21105311b3e5ef8eff195d19f62b384e10de119ae2d6873e81731fe48be87a7082a0adc5c291831326204c1e986cf01720a9e33582a710d619f21e9c7f90fee06cc725831f0fd90ba61e982e906ed48e621881dca46f079c615521ba2fa1cfa90bc1e7175547e607e9340a3e306ec193918aa3df3ad41ae86cb022e04fc5d591cd8b5a102c7dfd193038d03e607c8fbea37f08740a183629dff03942188efea32746b48c146cd8d9a4b62887c3af221d36665cf88131b3145ee5c288131a8145b610e925aa2d349bc008926c9dbf10541648edea2cf392c3d951658102094a8acc6e706c1451609b814900593e9e76b8fa6a21f0e9464350f587d20be2863c16f1c6943061b18e6f0a35422e20a83e9069a0b4a831c0f5005940661f483db07de03c27f3c3e907b60d7a7dfc0f300593eee23294ea9f6b0d7c1b08055044d3eb62d485ad17793ea625786729f4f0aa420a91b105fa4ed416a81fd015601f47118211043a4e8c8c585f71f4b0c9c0164fa1836e07ba7cec4152316468419486029f2733ac1838d2e910b10242d688851dd93e3e67583c31f093e2e0c88e349f0b0c446494f8195fe0d927bec2af00593dc617c8f7105f93de609f836481e3468407883f49eeb0c341898cc29e8310947a04f7180fa09527b2c315062631727b0c3c31ebb34bc7acc30b19253d360ce83649e93487493791969e8b0f0c7914f418846348a79ec32907e9374e07281dc97872f0c4098dd29dcf3b9c1b24f3987ea468415686029e5f) (ReplayFast.packedGroup 6 0x464634093a51b1e10bc09b82a90bb24dec17e868d0df61d4444c9191242d4e9e7c581369f433e8434b51e3886a170c8f1945ea73b0ca4385468187821a02705d01704e63f82340d2cb026e1764705944f03fa07b449882a9082a084416a867500761a027fcc6f91b41382e96581371ff209240f681eb03fa176476b869d24ce037c6fd8963126210d447f91910f6537ee9ea87330e6a180a3e2c7c51c1609f46fd4ff9a5964c3409b81ed03d607f415485d90d3a499c7b880df00fa03dc2fb86550c964e747fc843511fe1ecc3db889d23224e9a7fccbdf183e0e9c37d8ff904fe44529cec19b031e06a4a1d854b0d964e7421a88ff0f661edc8be889d23064e9ea168b9ea73b2d2460f8c47101a460a9bdc0ff026d4b2e09b869d23614a5621a939ca4fb13542a55191881649f2830c325071d04de9d290611a5e0c2c9d29061026e0f0c6495061878204da7a4d21d07e9222e20585ad1115384e8c989928e83224c3a04d3781aa0b4a406c887039f22547204137a74a105409b8a3b146e073c7ae82111a6e0c94120824306ba203470981ee901b05244064e13882a0c940dc92531d6a08449d28a371476232c0b782a128ea0e4a69bd3a5026e073c7ae8211146e28ec20a8e1303de06fc09f8f4906ba0a841948d370c9650fa709d3a5026e073c7ae821111964f72707c18f052d073e9d28137146e28ec0e78211052e4dec46581ef013a203610884151019232e10893a50bb210540cd81e706ba4a545d541cfa74a04dc7ae4189a0c64e0a09bc5d9082a115470981890422513c0f588cb064a090475a835d0d96383c0db93bd039a05340e78137232e0b5c1f892570cea4b2c4f28963232a29bc1c980e50b6e16940a981d90f621ce2707c415064a0d7449881870286051c099839324ae4b2c16a48cb8422105422a91cf1e920a8432591db00fa02044658e0f06ba073435682d69c1f08447a48e0f0541232e108841523222d245cf90611d6a0d74a0e819f028e1b9c35e88caa0c3004400d83e901aa465a7a4d1cf042207f420a93a700ee4dec8ed8f490bee4184406cf9d232e0fa44065061a3222d245cf818f0352232e2a58bc702b6232c83053dd8542192c9ee91da8313384c2ec81eb031151666fe827d1c194fa62bd857f09ad1b3e91d84d6831310540f693e9064a1b3c1c986f303122e14a2c8c02831307b49f483250d9e0e4c1858188a83b1054a0e41898de606247aa8bde8d9f0c9420a815302ee1b3c1858b851806352c72585c1086a50e63d981daa7d319a4a13946d049e518c040943927d152b69a98d4aa90319541c953dd80fa4f72a3cc6e706bd50be2c984d69c27105422a942f04220a5c7098298a8eb1af430e8602a89f084420a840b252a3ad41ae86cb022e460c8d69188a52b16b420583e91a6e465c33a92949c27084420a819b1c2550be2ec942f064a0e44379944f03d6300c192841503da2e14a2cce4b1132393aa27d42f0bb207ac192838f082a07b40bb830b0d9f2d7c8b386cea89b0fa416c544ba43a49bc16c543b882a0d8c1b0821d1f4950be0f685d903d650ec6918c03170a1beca16942f1ea950ee0f594398616321c0c4943797be50ce37d8f54a85f226408287a713254dee10884150092011c9bd510fa21e3fb2a0ec21f0c3a0d7aa0ccf371f3609dc77854138caa01f412953e9a6a64fa299ed33d20895046323870aa813102c8c487af28754fc603980a100260402275c4eb0b2d4fa66918d4b18064f8e2e084351c82056c8f153e18866508a9efd0e31fda09d486253dd81024e0a9e0c7531c9622629dec415043a05241ae4f9d81a24f02714c04705a517669d28dc1078217646598a7d14f24ef47148f9d27af09249ea87330e6a3b5c30153d5a31e4f4e01d80bb279f19d47114e29a74a37049de8437064a38a4625839127a64f3c6a753d38de60aa417b80df1ea94f3e9de8325274a370421b83910de638a462593cd81ca3d529e5c07b24394e7615482f72362037c346939d11fd4ef69d28dc10bb238a462593bd08720aa46d293c98df63d549e3c0df28f14f1632582f8a77b32cc7cec30b1a9d3da617e82f70ca201dc12a46979dae1a5c34d8f9d1da117661088415277a0c941ae93a51b8210dc7148c4b1ed2353c0728f550de617629e1c19b06b94ef67148c4b274a37049de8da49f3b1ccc7ce53c1882a07340678fa506b94ef637d8f5501be03946a793b388721a748e94e29a74a07ac6e046819dae1a0471453ad85420a649d3c07724d54e9622280a6a73b45dca2f417f82fe50ba9ccc2a923b14e4e220918a9daf1a1476b51d9888247629c8c0d105a5218e4368862a6f7465c1f4835c9e2f16c478b52d181024d4a887cfe104c2405a7b4c43d0552105410883b504760b548d886a1053115561ff873c814f0c4c2aa80a7221e3dd47b283c303ce2fcc4da89b908524dec36d86e11da24b443fb9391064a10f4a42823b01be3da41c8539197e610a49228cdf11360e9437d87e708924e647aa52d197e645e444a88ff248a037ca42510f8b6604fc9c9936d036e1cc409f9393231e106418a81e7264a1b6c37092d11136227444f87e70f6e1de49c883150852443c4c48985190e2f7c2248ed10df623fc9ccc3cb06ee037c11682faa5a310649c892d1190d4e4e20c8f2307864e46108937f9c5e0d7298ec23f0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x14b2988c4e70b2d052620b8149262104be09793aea4430d849bb92210dcd4ef60538dc0a74b297c531802ca55b4ddc956835ca157170c21a9179112a42aa76dc5b31db54dde1ae862b06c14bae379854ea2ef12c426b4f7580de122a77bc81f1056330e25d857709f105fe21f817e97870c9477b43d587aa374a3d5cf751f2504be0f6812e87ab1edc1ea44e388124ff225ec299054201dc8ed412fa2ee12f409793bc897b04bc9e042a7912a393a097c2a7060e0a9c97584e308321d643a38675104e04dc219812f0f6607ac9bb412f826e207c09742a789c61d644138137198603045e187ab10424bac27184190eb235043a38675104e351c15384bca617050c98544e389c645de5c28137060e2dca271d3a509c50ba621588950fca0ba43f644e3826e138c7c95167822e051ca048cfe89c7103427181eb08660c1c09b9167064a45da271c40d25d604dc6a784e30f4a1ebc44a889327f6351c0a38361064a348ca1681eb18054f060538d2ea5d74bac9d7c137275e4ef61838137014e33aa9d7cf751a5d4e9e8c39182a64f194c38552eb83d64bac9d38307264d2f0e2038e3f17854c9e9d386e31a8e2e1471f87a5112a45e460185c3086a076c0a98e4f0de61bec6918325264d4e9e09b840d0eb2330c5f9843108aa10dc8bb537f8caa1c2a975c1eb25d54dee3bb889ca69f1e5c09652eb881a4bac219937b064a4d3a8c9d1931dd94dee975813708660c1c8bb536ba866312a8bbd37722ee49129a7c30722cf04dc6838b7322ce4dda975c6cb026e4baa992c18706b91d063d78740a5d7353c5c2919309c54ba62bd8516a5bf163c2c08516a5631e9421991791ba54526108947e83af1a1c76a4137826e45240eb8211082a0f0c09f937ea497466422451ef8dfa136c41ac5c11069452609b81d707864ba2167d26f0022496a0ebd1ef03ae0b3c09b82a90d0e4db48a485b325613d860729432933301cc03b82f68d2f17248ca437b82e65102167c1d7014e28dc51d91ef026e1cc416791f105520dec99291bf03de266407c869705f90dee09b91ef059e1cc41bd85b30d0e492a1bdc1d7055204dc39884151332462c1a7868705a90b3e8f781d7026e10541f08441087a07bc05385b3027e3aec51d8a371926363c615835d0db61b8416783a70df63d547278ed101be226c17d87e7045a4c34991837b0caa054c0ad8f60a4971054925936b25970fa41a782d4a497105416b835b03a547be0eb8f229ebb1bec3954f239e463d72167c41506b60b3c0e941d7882a04dc0eb83bf042246463ac868727fe11528a4c731082a3c6c16a858306ae1d320ebc3c103ad38a620a821d2721075e09b81d7082a37ee21c875908a9276620a821d1c51075e0f581d685e7105437086890e8d075e0eb8c0306162f7a0ebc1d705e526162e18435064a0e4483086818de6054c92542f3826e10543ac8455086e37ea0ebc137085a0bcc6378dd30b861edc44e8985131210543ac868708aa51243a3946507c61b6c370857b0afe1bec16a82d90eae0874346925b03ad17663ac86870d690bce179813687cb030c0e242f383da0da420a87590d0e209c8e584550e8e15ec2bf83e30db61b8416a82d903f6087429b80d524b6009c1858d471a820e9c0eb91a90df64404153c46b1a71075e35a867313b2180a09bc3e507864e9409b82a708720f942208c2b0b8610f46c784210df650b47aa889d01be1edc0ed815302b636f42e2868105e64c3426b858d03ad0f9609b82a708724e941f085d9082a0f9410891ee87cb04dc1538439088207bc09b82a70d0210f49d284391b1e0f9c1f283e1082a04fc1ae8c931b56023c3ad83a70cba3fec9d791169f43102c4094681854e4e9409b842108721104615843d1b1e1a048c84f2b84f609fc13290de91971a34a2f468181be0e0634e82fa854f04dc9d2868111960a9c1c083c3239e363c9a7824f010206ac2a5875b1b7a1bec8a490bb0a4a4572153d3a50d0204dc1f085d9082a3e841088eb506ba04fc7958bab03de1e943d7840b087e225444982a69f434e943408f5c9ec34d4c6de4f598df23d52795c117027e2eac6ccc40b2311232e9d286811ec21a049d28d991eba084446582969b334e943408d2f026e0f8420a844303de0edc09f835d04223d62340c137089604dc21b868107c60f8420a8d990422465c1ae92df0036476c0cd864b0541366609b84370d02473c2ec942728da518c1278081086e10ec6fd84211b3137ee691830b190d36660f68d9906162f7c9758f2a9b33300c7d085c30f4a45e40ed815b29591a0609b83e1082a1a0409b843b086e10842ec8dfb1a46307c6e987b30f4e07b45cf840b1b31485ea1f917b9f52180a7d0cb85081645ea795cb5f08163caa6fdc137087610841f085d9082a37ec09b844d1f420e9c8714fa1826e10ec21083e10bb210541178c031f4207b45c24fa18b864f047258375287137ee6378bdf1ba61ecc72581ed16bd1a0610893c3052d04de6fd83b70d024e9451b8a3b026e4b2c7d08681274a30ac6c7842f242e04da8c8d19111fd4b2e9d38dfba5964e943408a37147604dc9eb8681274a37ec51b8a3b026e3e8409b93a50d02363c6fd8c2b086a485e2e182a905fa037c0ee91918f6e2274a164dfb8d024e949658a37147604dc8c88325049208ec9ea8dfb19261c4410f941d2831) (q (ReplayFast.packedGroup 6 0x1ad2269c7310b5e13842b384d30a8d543e3d394baaa1b52ec8d68e90aa1705bc9c1550588165412a84c213013e0a82a83d1ad1f41541644c889f2a071ed4785550183f607f414c54ff8d6a53ee2679382868f048c1a354f9808e0352a7bc32b072508de31b8236a9e71bec17454f1885253be1d58448a9db1fdc44a9422a8571beca1552638532498c14f51a582a61bcc34691a4a9d71a34180542b885e0e8419081b50b86393c7aa92651136037c15187e728560bdaa74c3c508a9539e21b83b908a953963248602a9c71af4a4d870aa78f23fc9e383db29b9538611d91a4a6cf10f411d83b929c21edc44e8e4f28be1bcc3469366a9c30ee421a85c311fe076c06f815329b7536c6f554dd878a46eaa6dc3e91c894aee95d8e44a9b3171c0c092a68f6b102c3da547d86563912931c04b28f91db6217870324c6390208cc119023e1db2a6ac24705ed534e3848392a9a30b5402894cd8c4208a2a65d179112a42ac1f48e38a9930aa48d588990f6638e28d3d19d234e508a3d8c7b12369530e3d78893233953060bb94bf8b8a4a9aa5ec5c9254d52ee20185a70246071aa5cc7f9296f108c22451ab881616b43d3917d235538e621a8e389de710b477954b58da6464aa56c887236946ae4c991ab0e7d52a62d6944fa80650b29d0c7a7038d462613c91168fc301649d043438f521f841a147b58f4e45f48c4833f23050de60ad85c106f21ed40ed54458c3a1ba2a1dd43b1ab60ea46c7543b873e0e8c6b351bb887211521a3d1bb068d1d062d6840b0e82264aa1bc2d905aa509602893ba9ff3009400b80d49f1f225c7c7827304e23fd27c7c26f112d3b6e028804f06b90a9e37d8ff883871b8c0a39425279105e615387f6826f1bec9fb412f8c1a0832095ced10255029ea1d8f8f078650dc0e180a7146e28ec0bc8edb0b66106409781370d3a4c74991874329460ca475d543b9f1e0f0ca1b81c3014e28dc51d81791db604bc09b94491cd61b6c3708ed1263a528aa1cc325076e5072a1bc1c3025e07bc7c7943705df0f0c17754378386029c5d5813719d607bc0978d8f1b6650dc72c4f8f826e070c7c754378f4a22547208fbf1b79509657f8362a83b073495654098036004406b5407804e006406952d3842e4b4a71ec42f1c7a1e929eec5c3086a076a9e4c4190dc616bc3a653bd886a38f29bac19b26d523fe21a88fe838704bc21c81790eb210640e1536ba062012c1ae5359912a50b2983c26b1fd9459e310861d06c50e0607f83809f1f3d949624179a2ce05e409b80a71f1d4b167c28ceaa2cf0f040bc4fe78d1a3a1606f82fa910b19ec442417982f2459c742812f026e029c6758311192610f4192823b072239149628eba9d0b459c053817903ce30ac6c78fe707d23a149e4812e9fcf459c9de812f0d3a05e475d812f1d0a47948b38179082e06dc4658137014e079c09f8ceb1476363c61593770812077c44393fd1b721b747f39042a58f4abc3aa4e85a2ce05e409783e10882029c61580a71b8204dc6758ebb0d96363ca16889922fa3a146d95273a84a1eca922c2af28b947960ff81fd05f140a68fc9028a2cf07b40bc5055895e4b92821c4171e2e0534956503fa8be10d42e19406a0630d749bb82269fcf105c3738603263a3c5a7bec23f0c05384e11f82fa91971cd496341df912a232c21681b522f2225447f8fcd01be1fb415182fc82f305e405381df17550bbe192930683bf04dc0538ceb1b823bb43d78893288e36ca0bcc2ef064a1034097843903be0c447f38a7914fa32cc11d8e45130a312c709817f03c205e41b0835f1bd601547be4fe7881a04bc21c8fe708a940a617d94a5048e00b2709c6cb27ba08ec7228e13072206049ac4fe7864a04bc21c840d03d63f9c3658361030e066c0a3949924893f9e097919327ba2d2411d89849c2739140f0948483bf0c9409b8d07081a2dcc72587b3113204bc21c81eb22ce2fcc1b085c303be1b2c0828e129f9b10bc2e18e4f06e6076a177c12f1f9a1a741774fcd826e49ca177d1e506223f34206812f08721154a1d81eb1fce4dd406f941d26d640c4a1b888505820bbc21c82f90e321c548148287207d40c6206812f0872115418881eb01be5074a56903105df0fa4177836103361acc14f50318176103409784391e7a0be411f870b208622141609031050e1c8c82a5375881a10e4a5482fd05f652941f48361022e050c099814726ea29f4a228cb2a6eb491411e802d1262502453752458da232aa7f3c311025e10e49ee943901be041c17e82fb1f960a147f351e5826e341c5b9840b23ca49143d29374a48b22540f592449f9b1034097843908aa1aac365944f03d650e406f81051f9950e6a1c94b526d74dac6d254b5a32652b67aa8b489f9b07ac206812f08721154365944f06224f74a1d94a905fa0bec1f482b1047e3f341ae819b28eb1acc1504fcd8d960c449ee94390c560a14a3a919314fa36943018fcd26d551d64988b490c063d547e6c6bd020e3f32a27c13724e6384a79ec7331e795106027805106c550ee09b80d8a87350dc8c986fb1b4950de37d8b9e9c27341c7098b72a7bb4f74659541da86e321aa0cc2fd05ee194412a5273a4e62dcc0618cfaa4e7030493953ff8f4e521a9eed19316bd4f5e35e91af0dcd04be097813707821eaa9eac4e127834d7c28e53af906e) (ReplayFast.packedGroup 6 0x52548c18c5eac332d3c9f08b5c89d713ac910556b8b7637da85fc015217d3f8e0f781e32b9a4684acb4f2b9e563fac133827d1fc53fae7958feb04c63fd2558cabd15622ae42ce956a89d70c9c27545fb8bda17ea275c3ed065213aab0bc5b30d0e49b40e950bf80b24e1c0c24fdfa17e3fa412d8fdea17f09c413290bea8ef06dc3ad96150b6651dc3a65615836e1d6c38885b30b2d584e9348544ac2307ec0fe829cac1b583454d55ef83f657bab07d1ed06c5583653f8e59154d582e0618b3683b316f43bd81d880b7085c02d560988fe005c3015607ac0e22e418288b4ac0f0c4c18689909b9b15946e653b1864e4ec2112c5e90449522e2de948b03b1581616b82d524c20fa476d560395ba3bcc57355f5a3da57d2b00cedb01a957fe372835eabfb167c2d0859d177d57ee54d830f2b1d57e62cf859d164d57de73795f58a2e0d6c28a40138026004408053f38a124fca570d5f515c20c541858d2695c32c2c1848ae0abeb2aec633830d19153ce620a8f38abe720ac27c55f18b3e16842cd8bc4976715942ad8bb2976315942b08bb0abdf07f414b45338a6615a2af6c62508f53c9e3128f26abd7067c0d59220ab07560c1d783a517a557a60a1805aabcf16f48e855e5898614cc24780ccabc70c4c18a9574abc3105499d82111daa0b3aa62c30515b152c630594c490fb21f4635cda918d652c42b08309157d577eae38da8abbb07bc07f903cabb70ff41fd83ff16e9576603c95d7809602828ebd1d703b557562de948b03b5574eae795d1818a03045a155cf954e032453f43538096486a1a4c353069157360f081aeab2f050cacb55cbab96573413082791fd157367ef826d217d572e869900b04be43aaacbc13320c53b9e20a805300ae3b9aaacd5972ab13d3620a821f0c3a0b5458d83e91e9936de2ad85611b6d572630191e52a5d571ead283152ac1571603d807d20c15636a46958cab87523418a95c186262f32adfc1ab0a2d56f62cf859d187d56ee7798d18ab73167c2aa55b7956e3bcc56055ab862a0c346368ef318c53e767798afc88eb033c20b8f9d07c20d7408a84749f3b033c20b81b7234256ac1648f9cab6b16c420b8f17029a1bc4ad9c5170dca4beaad8c3071a5956be27092e50986151aad6c59f0b3a36d2a96cb0f15fa54b458855ab882e06dc7d2d1a11f4a0fd2435c3c310d556a63fa85d098d70c3418a856118d5569e2b08565163156962ad85611651562eac595878b7a1742abdc56116422b4ca238b2caacb0e9455b555997d2561c5fd503d956655ecaac903c9567559455955a38bea17a4373547983f60804a3c55a180f601cc0d7559f8ac23112acec65d0e5d3ec61088fb0ab375674acd830d062a2f3aaceca9d15460c2454c559b97f60c2c5ea54798c0217c4a3c559993aa0ffc8cd5597ab2e2f8c1868a9aab2f0c141898a9cab2b16f42138848ab270c4cac8c5611551563eac48bd4ab1b2a6c1878a98ab1755b4ac094472ae156265f483111545561e1838aa2ab0b10c4a7e558397aa0e9c60a558197d6158c5f7557f86262f8aabcc3a517cd443631e9284a07b55e46294781a1ba443487d903d1fe600f408487809b5315942b08da8aafb33844ea8cdaaaf72b7c6328311197155e61818307157155de2b08ad2aaeb31542b18c58aae7167c2ce859b1ba955c62b28c3690fb174c43e8844aadf0fec22494b70626109c5504c338b7a16e461985631881558e18a9562aadb158461c556ba91a0c4c54c548d8b7a109ca4655698b1a135aab3c265036141be83781071fe5556e1b086bd22b34ddc8ac4ab3aab62b1c1878ab2aacb0c4c18683151899558e1fd83ff15b155862ad85651935557e8378ff3020640f2aaeccb9081234c2aadc30506122ac2aacc30b06062b32aabc5ff0bde1bb2aaac48d0a9d549e2d792190e9119ae20587a722fa264c33580b72a4d554e36a953086ff0fd41bf82f6aaa305040e94ddf8c561ba26becd7d1bbe36126bec6d31af93afe2d88ebe85eb00dc17a47bb812e1eec911552faa5e55443014099803a0262a1dd43b190e31f41ce8c92a723084c9c8533da67a41e200ec023003a0402aa8c5d7004e0402362c3bb08a90cc6362833086f310b41bc41cb8806169c0e5554f836606d45a4554d8b5e1452aa5c575295951f60b4947c8edb056c3b6414b8b62106c068814aaa93100ca155547891a152aa65c4331ba5515e21e94ca9afb1b446be488f911e515c3a355458b8a397a9bcc3f907f6334a997c1f5265e08ca174c89526f20ba2aa1c3ff0e7d15d62028161912a05842ba93eeaa8316c497248898ca62222a9fc23b070154f626d953b88d613e2a9cc2a508021dd28d2c0df23491a0621e823b086a170c7228681072152ae1908423296e52ac1bb5537883a0fd2a9ac23b077a379aa99c215053154c62018347297554be012801f020154b637e85570e5554ae20794e8aa5349dc28c4ddf8daa377aa93c67505ad5496215952386421eb20b9c17307251b1e36384e7066154860a994beaa3f0e74a5b551d8d0e50dc3a354c98872103ca64551b8df605e2a8cd5191ace0e946ad551987560e846c75517865a0e42a8ac23b087a4a52a89c23b087a46c2963c429258d0cbe399832f07e953ce011801501a938e68bc88951c7105961fc94f082c30c84a79400982ca00240b05511899e))) (q (ReplayFast.packedGroup 6 0x59b619295c5020206f405883f4acd704ec0c2566983da1d6ab33c30718cd3dc61f483251ee159962e98841108645e444a87a722fa31a2b30c40b19d904ee00a8327027640c278bc4171e2d588eb1181e2acb323f472589beac471ac4b11563fa06a5002b11d3c9280307ac3ad4feb81aa0874a008eda910b078c7f5888498d357f46349623290e23fcb0bd49f17cd57aea4f8aa0abc316842ce8a8e910b114c0f781ab110a1d6aac4ca83151e58fc54b545986220c2ca4f8cb6a37f527c5654bc383722f0a72ac4071ca93fae0f184531fd61d6c81ac68727913fae22980ff078640f2442c4171e2e05349e486e32c2e014c28d4781a8b209ec13f8f2483c7078c3ac9573110a105406f8453209e46fc0f685b5099a1ac435984cb098a21f4af0944b059e017403d807d05b20fa41f795eb0f0258ac2a586f31e5648842dd8f550ba2567c72588428f03174c3c088411fd640d48bc9588ac57310461993a38ef623fa8dfc1eb03c522c62dd85d086970edc221834a90fb105407b82a9276a0b5402880d483c722143ad86870e2210540f181ef036e04fc2d9874d03a64b2c068887d0ad206ac0c985c527623b7c1ae91951f520fd40fd91f92942110c383962a90fb22140f181ef027e10543ad85b303a60344343874d259606dc388887d035e0d74ad081fb2896133426291952c2a044c8fc487d83c607bc44284150eb616cc343874d25961b6c37086cb036e0e6c1e183b726da110ca31944b24a601fc2eb86b30cb21bcc43e41e3910a1d6c3438711082a06e42e480f501f6079c0f181e1116215a40cf81ab09963f8cb2c80d524c217bc2fb8fdb26764e8c8304fe3882a08748df92cb06b93f6e23385ff0bee1c2c2a748b18e22221420a81b903c2079c07d80ff0eb61a1cb30904f2b9a3f8c0a1929f0bde17dc930933b0d664e8c63584631fb640d479588b0acc31c4444284150372078c8d081e101fe1d6c34383c3076e067478d94630d66132c6359660acc70ff40e4566181fe2b84b3086e108f6403680695fbabf644a424b9138acc33f6c1f484150e9a0d942be8537043a0b2408a900d206a418ca5888b0acbf07fc16a5005892a4012afdc49d0946448aae0c59d0b3636baac7c59d0b3634f298ed58f263a0c54afd531dab822a62946c6270d153ed6a20926c9e3f0f0c10b92d3261657a4314928c910b3ed43ac8885263a07bc0f180fb01fe06e420c873107861acc14f82a1042e59642fb85fd23b63c7c926565983de06e40f191a103c2565c7f181890ad24ec627393b0acaf2a0c1828a84ab9357245b4830d16c55726189830716f54c7620c83c3027e079c2d981d324da45a498e8019002e4c2c3a193229f6b22141e1875b03d61ac4359829f23fe3ea41e1875b053e01f4150821724da024c10c840d03d647fc06f844d03da595c79e8fb52b165264ae494971326159467a55c9aca6572411f9651060e5952b29c56512315266a4c80c3292e15946775499aca60314b2a4fb58eb607ac2e98841108645e444a87a722fa5264a4b8fb51f4223fc5fa4c69973231a2b2bd5732af6595cb2c965d1d462a6ab2ece592cb71e9c42185d2acb33a8c55356579d4629faac5d5732b1559562b28b6aaca715945d756518aca2df2a4cc75b03da113420681eb2ae631a4183965117320c9411d949897332e64a2393ed174152661e1949923f6061caad565196fe511c5c355dd8ba653f44218be11c962cd2442c4c50d66133406f88850eb22ac4aee55c3a8c6095c9ec4ab1883204fc0f385b303a602dc5588da92bc61584ac0959515512ac6ae195811561570e2e988470f2a21048bc810b2c9e5944ae183130b363162b28c8ff2b1d593e18a8311011e338aac4c8ff153156062ce859b1641221606f875b2ae610341e0844d03d607b406c888501fa024cac4957b2b025936aba9221290e562e3d387af1086224cac5558186223cacac091ff2c9716f4b24c5d11c722102abdd57b2aee15844488a911642591e3bb8e58ab1355cc2e98841108645e444a87a722fa588cac4958d290e3ed47d08c5eab1b23fc59a55898b6a3fcc18895eb064a31a47da8fa127da33827daccfd27f633da634c8ff166d221606f8fb5179e3cacaba922124220c1c638888518d148862b28b56979f174c420884322f21e9c79588ff179e2f34183960c930b261454c4fb580fa3ed2908c561157d2ac6ac68ab11d4656221a5c4190e6206dc2d983f506961d328f9c59d0b360c54650505182ee4182275d22109d60fb48f94fb584a617d47da504fa3da11ec908862906c540d6806810920a241348279047206a181c25188569fe73fcc13d827d20153fce7f9827f22153ed603e825328c617a419286e71f6959169f68bd29fd709f47f556438c3a18841af56418b36527ab1fc5bb0add52c6132827f21d540367f4900d200a3ffca58900aac7b0efc3ad563b8b3e166c6dd5639a3861cf2b1bc6fd216158d621b8439239d58ce2d0859d0b362ee2773c0591dcd2e7637d8b9c9883156c2b08c40ac63527c59e562f8b7637dc7aa8433085e2fe2965c415259558b62ce859b14b558ae20a918f072a01f4a255629864e0612b13c96b062625dab12d49f1511588e47f960c9733527c5cc5621883252843a6561f98a2316c9f18bccac37586cb0ed49f156d586e2dd85cf1082210c44a917d2c32) (q (ReplayFast.packedGroup 6 0x1d64226947906a217147dd8bb3022e050c0998ae12af6562ca4c81c52caa0c4418389852ca20a7c77fc23d1dfd2b8608b80d91fe62b848ee8325069a0a84b0e4bb3a8f20364b1981af2762054c0ba817717663e94abd958b2b463ed478f829f005a49148ed4fb5930a09547954985930a55d27d2c0d915c2407caf54bb381b2024cb19836306c20fa41f6945d1f4a085c7da8f2b0e8a5934abd4985a90e48821a8d633130a45ec0a981af022e0d448ee95a52b1652640e28bb2a2f70364b19910515c2174c42187a7203e5832882cc41186610d47e5d1d70ba12616b1980d9130a4414150917b022e0d348ee95a52c56562ca4c81071f8a1c947e551dd81b22b842e995891086392c3d38ad9164e03240e2517b835e0d8404083252c514416b1980d9130a3ed408b8fff2b4a31046198ca92b1610d42e89499108207148bc88950622076c727852716e13ffe7f98ae11ffd3ed60d7836101020fa41929419049d2616795829f19521d165708984815b413c0db841703da04fc388875b035e16ccb1781d30dc21b6ca048fb5015a06142e291f509ae1634907854500a221fc150874505f631aa056c417036e0c94a1c8149053e035c1c580ad269543f632b8602a03f10d4aea500f8b7a523a806c8430ba13ffe55f8a81158a2a649f58ac09fe3105c09f92ba956308045584fd3ab6614627e3c669130b2614b0e4ae19f8e3f4c084901e95630fa4194917a8ce3114c3384673a3ba1512338d66d08a619cc34e86a307a61d6c20c81ef0b6604fc0e98671069519ce1e980990ce61ac435984530eb60f0c20c81ef032216cc09f83b7156258bc0e986cb1bde50245708da9262e4b3c2a595c695c30e6c2e98841108a21348bc87730ef21d14967854b263a2b84b0f95b72ade403c37d8c8095c32b84ac091bf061e54b2570c3152c9e0c446738fff19c611ac672474585f62b82339c6b107a60264359845308c61d6c20c867306ae1d147f883b5053607f432b9323239d3fc61db930d262d32862ce859b194119ce8f5962e85670acc33943d38d560f4a7f7cfef092a3fc27f4d0fd092e44127eacf2b19522b868068ae0995332a464c8553193532a62af855919513b9e773847c98cb180c156921687a702647ea8c650b9206ac1e984d709621ac4a008415206a15a40f380dd1fd64e7a1e9c1eb03561c443ad90350d0e15a4af2874507a531967ea963f18c93cbe20a960498cb07ac04c85c91f763f5420a875b0d0e3cbc63284d70962079c7f48feb05ad52065709383abf640127f4c1fb043a5202632c0991faa1d6c3598f2f0d0e079cb198ed9082a3e3c2e48fbb2a164c3417d8c65091a03740b883e107c606bc16a8fa9043e0d6c30184e51fd21b22632c2fb18d63cac17d8c6522d2587483784470df23242797cfd50eb61a1c04c85c9082a4e0c26b857f2c5e0d5c16a83e31e5d52c69f68d94a00b3ffc802900aa7073f543ad868701321acc0f38f8b2abe58cc20a85c907860edc0c8938307c6108416a83572c5e15f4a5885491fd31bcc6358c658ba63fa442088950b763192a58cc6b22d3174c42088951fd2527ca118c849fd352c480582671fd13f560f591689f933f540828fc8a2d345a4b36c75b2cd31ac49e4560fac1e14727e3c105020e3f1a8b4c6b122d1599620381c6acbf16ec3a9562f88321d32b11d5a9113937ce6f985d0abc716eca1e43d3833e064c1e99382ab87317c1898ac4aa1710fca85531785f640f2632d43d0ea632042158c64a2d307ac8b4516da90e2e628b4d31722d21acc1508217053e57bc35585c9037202643ad87112bc6557cae184d70ad215fc257817122da19549a955e38b923eec71a8441294a48faae1c2a1042e0a7caf785c91f76557ca4084d6aabf473c6ff8882a90310642bf84b10e9a48fc1ad81aea62f07ac3599169262e15a47df903ca62f02640f3963301b240f4863844101ba4c5c6d495e32b494c5e2e98ff31082587444a955f262e16ec629949516a94c5e22383132846316a95dd41d03a545b620c916ca2d3114c1e19168a2db4c5c3a651699f1640f2807c107201d3ed6011801501ad3e3e0fd965e90fb105416a916d05b114262d9874c81331aac04c41e38852483204cc1e301321ac4284887d206a59a2442d49f17a5142604c88850d663b6435881e3206a1054b11944b00fa3cac281875b082a512c06f844d2b8a14242a885d3108245e4b1788ff194f1bec5e94b1b9636305e8f6851a8a13051cad041d980fa570a058d49f182d0266b11888503c6133435886b3099613149e480df0eb6103404c80fd087202c436e81ed01b2024c0ec85510326159c9f9966507da49d41c982490e1107660a380d9012657f405886dd0dca1b2c06f81af02a6076428496652ae2212c14f82a123fe0d3c8f692df07e9212e09d818509c2151443f8f2b2ce22cd2284c147064a4aec1ae90311cde006496f80f104923cac59a8a9917c2464c5e645038b3e167465340b181be3ed478b966e813345a478b93c90eb6103406f844d2cde1b9436e80990aa2064c28185092cca212c1929061290254ba04cc0130dca11fc36e86cb028e4f248b48f172bfa037c0d795a125be054c08080932cda07640589665013255c47d483f509c254bc1a785450caa0a847c792212ce32f348c98a98acdf051c1b1836123da0c9428d85512cc9) (ReplayFast.packedGroup 6 0x12d43f7412b865204aa619c5650ba52f3e2e984c129e12f3621a942297330fe4a774b1b8b72156c2e74ae18806071a559c07d25512ac6219956a87cb16ac1f2437d80ca0df228fc0350a3d12b61fe84ac935f0ef4a3e416787864c2a09ac13502cd26162cf8fac81db00fc076469f81ee49121f7c69f26310f761f7803b0cea0f7416c4941a3ca315a442c5c32911212e21792648e8b054c9cb46cf88b24bfa19ac59f06691aee041946084970ff4125432f83760cba338c433128114ce2dd920b0b9d14a61af851306b913aea4f8ba089bf102439e44c7880e0722256c4072cc111d67208c1486a30d445258553148d110e10e835c87a70874af443518ab2157c534434b83fa4d9218ec56116890946a4f8cd68497492c0e441c582664ec209dc89527d9008e355802282230394ac240cda35a511a058c73f11221fd471840ad9c96264c1f4917481330ca436e86c8810f109c915402f8b7a10d46fb40238046067c0d586b3013200bc76c82a1042e021c0db841703da1d6c38885b303a659a490785690a66171426b4087805e1acc1e9802303560a8410b829f1dde3b64b088193033e02640f7840d0eb2113404386b10ad217149d88fbb1dfe02b49a993d9239d02b6aad86551561021e2a8856711064fa42c286b12c1e174c36e834f1082210c8bc8895010e090ca694087abfa021c1a8825122fa1e9cafe916d2c2e10d46e980ac810f45f43d395fd2cb245b45cc965d11a900be0118193033e0f4c0d586b30aa2026435885d31082210c8bc8895019a10343ac844d03da57f40438567005e499c7f180b11e564184b0e88850b7a0444089c0e52471044663693e318c502c679791ed043e57f42e98841112a45e4421888327d2161428e86dd2596044c32a93d9049e006c06a80b12bd65894b018e4b0862508c59840b1abfa04440588885011e19747e441118ba6210c08880ad01ca10c4aee41118616210c056c0ad1c9635349f18d24815b527c5bc402f89da57f48be87a70aa20ccc09d80ad03fa220c9f485852c1e1b2c37286dd022618bc2fb865527b231a40e282df05fa529412583e9005a00bc0888251ac4a26148df4111abfa45f43d3916d2c2e06d42de80e301c210d4a2f8e4f2baa04443ef866d0d2621bc3cc84ad04a24bbc1f24251a7de2d9a088c45f0d76044429484df135e003a0e2d5fd049e586c0089031063e0714af59625237e580c0da8407054a10cc3ba41c5abfa5162089c70927b2095412893190bad02b6afe8f2b20c258748b6961e810f03340f6844d0eb2103435880230326067c1e981ab0d66154404c856928f216d42e293b11f7602b40898fe31e5e087c0e284d7010e48ea0e2d5e5091a1ccc63240ad8b8a02b42c2854f2ab61954192939c815b12340564113abfa174c421917d0f4e210444a8f2b05f64184b0e8885179e45b40728c4c819b008c2a885d3108222543588193033e0f4c0d586b3013207bc3ad8711082e4f242d9856903a658bc2e295e50dc21b6c7dd85850a9e03347c780d118ca11d432a8086819b1bcc0f785b32c5e1b847f883e107d22ac417e86551e56393c5598bd4815b19a49868f712ab60e4a011c0ad082a0f4c04c86ab0d621acc1a58ed902261d642269267088657f479780cd27d21614afa8023022e061c1a68bb3038a569c6198c412c56174407288432ca2392c2ad8dcc838b174c4208843112a1e9c7f98fff016e0714b0c40239e5e4fa42c295f5043a57f420a8f8f035e054c18e910500450c762e293b10ce1008e7978ed9082a3ffc7118feb0592006c0118f3d030a0c948ac40cd815a0d2c35884431e5e47b410e821f02261d64afe83d30d560264933844d0d663b6420a8f8f08c619a479580cd028e2c6c36e92df035e4b2c6328083063a12341fa82c92ac21d12066c6b306961aac04c80ad0226499c76c86691e56130c26384630d62110c797821d043e1d64afe83d3089a10547c785b5019a045c09984eb1952123c246802d24ae1b3c90b44eb8cd2174c7e387451082210c05b91790f4e0714ac68b4f01ca2cd2066c1af01060334275444383da044e35980ad06961ac435583d3013207bc899811327d21614ada904f03de105409f81d3019e06bc0a98fe31db23e3c3ad87112c5e4b2c76f83f50842110c17d918f010209542fb802d2762577c7f985d3108245e4425856b0b3a076c5ec484bac3a5754ac1906e8887110c0bb838b1fa9044e1e9834b03de04fc0d79133015a130c26386b1082a1d6c3889615206a16cc8fa811328ed0d2e05684150d623e3c35983d308a607bc1e1875b206a16ccb17936d069637bc156884b15c12ece2e2854695c331aca40484b86ae0edc1e184630cd252842468c6b2b96174cacd8841086a45e48b495b70b3a56ac64646cf837a3cf2338c1751f761b3a056c67107a6026405686ab0d621acc9e48147035e054c3ad840d03da1134afe80d915c2171427093b102ea05dc7dd8bb327d2151428c95f50de61b2c36e82a11f4a4a0c4259570976717145d9961105420a7c10b91cf248a00b25d9d30d1e561d1491085bb0ba221044218e5f0f4e2a64ab88eed17992b8657093e90b0a146428b86e508fe004485f45858b0a55a2570c5430106220c14f91fb2cd502b635580ac930b59747258b2686a34c647be40ad8ce21ac435983d3013202b40f79633081a)))) (q (q (ReplayFast.packedGroup 6 0x3c92927c0cb053e032c6fe924f1e3a125c77a825924ca4e3c79652658d4e3cda927c7350e6607ec231924b1e4a1884a72524b8196196c14f5245899639d291dc50d0dcd48e62648e14a457128c950522980c6118c39a873303f6413c301862b245248e43898539245548e63918fb8a4571ccc2c4858f0e161522914d2290e663e647a18f950e2600dc04b85390efe3ddc8e48e8ca4531ccc9148f991e861c4c25085391eed48a639984a509463d4c79f92178a721c4a907c49d09463cea905cf77093a382272dc0cb053e198472d51d78df23482765cf57092e388272dc1fb07da0f9c1c780cb053e188411987350e66413c30185890b1e118c2a783ed07ce0e3c72d8ecb23ae38747b784971ea5475e509836f06ea3aba765cdf91dfa125c77c4a138df2284a72dc5890b1e118c2a783ed07ce0e3c5078a4b0e063cd4788836d1d9508ce39994108197096439983e707da0a1414780cb0466063c1c78e5b264e475c1f683e7071e16242c791f58a8e1c328f5cf2109323c728ebd36123ae14dc1f683e7071e159c38651d7a2f60fb41f3838f23ae12547598ef91e321ccc39887230e161c347a785e90a421b9c94285111d1d475e8bd83ed07ce0e3c39987311e3a3bf475b870d0a424a1474987230e163dac2f48eab8a221b9a72dc23301960a3c72d81a91d5644147ad4e5b850a0a3c0c782330196012c12c81fb035201e42c4858f0a9212442f4862f08c60fc42c983ed0996066c08a802d016a4bec72d849f1ea63acc77c8f191d1e149c94251759e6e1c747e050bf89923dfa755c4991cb742fc7904397872e125424c8f3e872f3d6c24f8f3a8467063c14982851e0a0a3c7928ebd04b208cc7af86430352066c7bb936f1d3508ce14982851e0a032c1478259031e08cc7828f251d7a396c26a8f910c7a06a40cd8f771d364a142908527072e3e6272dcf051e4a3af41b683ed07ce0e3c1f882f709923e440d4819b1d36396c31e92850a420e5a72dcf770b12163c69185490ab23482119c2e51cb5032e1498285051e08cc12c80cb0ffe3c947828eab031e3af2755c06d10520db42ed8f5f0462396e8eb8f908467032c91387ff051e0a1412c83e707da063c1c78eab0c6e39e48ba823300da4efc2ed8e651e5a3c8499f84d51e3908ce39985890b1e3abc72d82331d96132c75b854700e21c4c2ed864d1d8908ce75c836f25f208ca8bace790c6e45d47578e5b23d63b2c1b792bf046708cc75b82e509aa3b128f5d36124a23ada8bac637277e4a7479a936124a23c72755c285031e032c9138eab22ea45ec77e806f090d45d60c782851d560a3c77a83ed07ce0e3c2c4858f22ea194c78881a91e02152429383711b2545d623187350e6607ec301862b22e9407e78e80711de9346e38e871b1e41032e42c8803051e0a141498259203e3c947828d1b1ebe4ae406551dd8e6a1ccc0fd904f0c063d0c3158e891f29032e149828504b20a3c42c901f1e0a200c68d8f5f01960a4c7cc8d1b1ebe0a1478282590e660b947c8929906d246a2827c7350e6607ec230862d0c05346e14982851e0a0a3c39a83f10b260fcc2c483e70b02163c0fd8463209e3d0c68d8f9911124d8431582151eee14547ca84f1255600f4721929105ee39d41718d349a370a4c142828f08c63c9439a873307ce0fb40fd86f30722346c301862b0e323e528ebc2e309aa39d28b6c2e50cce4cba68dcf0506de0fc41f3864f1a35413e2318f051e4a1cd41f885930e660fcc2c483e70b020fb40fd862d1112180c7cc83910c9e0dbc68dc2f91f220b9468d501f8e6a164c1f985890b0207ec80f84630f2218b4444904e8f2345b477a87911e3145b623187350b261ccc1f985890b0207ec8b688890c06193c8eb871d1ea5475e99b91bf8e3a3eca8d6cf9f266e3d1a8b6c6270c5645b431b91758e463c3a8b6c8550e463e8a80fd01f22da45ec8ba8f1d1dea133c9448e64a2f718d431b8efca2eb215495e8f470d463d5a8b6c7350e6607ec230862d0c06193482751699dea1c74788504fa09e4416393871b1e69413e8278f211e6a48b438a8f30a09f1c8c82790bf8e3a3e1a827d22d0e3a3ee280fd01f1e3a3d9c99b87230e4e3cec7b5922d1eb5407e31a901f1e5a21547cf86b11f6d407e31a93370cbe182480f938f1df1407e9c78ef51e1e1c9c9168f009fff3ffc7368e610f1a39ea7ffd2270ffe39e478692e11df93fce7af8f43092e38327f8c60b0c123d3a427c64304b63a9c42785ea9fab01dc02582850141122e037852b091531ae214859f18d53f262b0859b1c610cd62de83349f8f0e94a5b476b806e184423b45df821a00fc09387970ed61ffc3e085df04191eee16082710f753eee1ab94249e3f00dc1408635252e4af22cac25d0b293bfe77f8f1f20113ed61b689ea9f5b015c02681ae9f4b133c8ab4f7da7be09a412e8fe09e5f0cec19e90a49e3f449c25091409dff3bfc8088497225d3bfe249849b20053bbe03882e50bb61f563ea83169dbf190c9274869897200f443493209c470b042f54df7a44e122a6f7d2af2879374e2dd9623287937360cd901a9a4b16ec6f94ca9a226435413a9010991b104c3a34c6b87fe38c4ab58843109a45f43bc8c698aaa1c642244c57864a0edc9ed4c4da452155225ac5610da216a426d85b928a62104421882b22fa13e439e8739079a) (q (ReplayFast.packedGroup 6 0x14e4318866709ee12e40528df11c3a2ee46b98a5700ce1ae408c85e6844717a424884cb0c56189c1118e091c3214e438a8e1c8447118c04a83f10b260f7c0fd8e9f016a0b6401681c504450a46242809505221a46aec8e0c8a7706a47bb448583f618849544291894211a47bb81ab05210d6e1728c628523022404a83f107ce0fb47928291249e020c3ce853b1f324a9432b86bb09963e4478283011cea09a41b782ed18c50a4679280950e6616241f3873107da3af40658f05071e09a41b682911f321c6437c8f95190a18ac95386e685231ccc329921681974c34a638882812b0fc41f383ed01960a441438283012a0d6c32b8883209e1a443c38e0d094212147bb47879106195c1f883e707da128c24f84851c111a46441865707e20f9c1f68e011e86129479f8485a3be1e7429c869086b702541ad8291050e032c7028f5f094a128c7ad84851e7502563c48e3305220a1c1ad80951ebe0a0c78e878704b239947b38879266d39963558f72927b061c7494789812a0d6c14882871ebe0a0c78e80cb0f123b6439987310e46377c7b54789812a0d6c3c381091c760144083926d1cd902563c3829105060a1c0fd8e370c561e2404a47a380c248aa3c4c789020e49123c4c10704361c8c2658e648437132c73e409583f60a4471b821b042a18ac32b8e330f0e0a0c14382590f461e2412c8291050e0a0c3c381fb1c6e18ac71986570f46118c01b8f951d7a018404a877f239247747468e9b033e3dda3c4c93d1d5e01843c4933709923cb249ec723127a4a4c42f933709923eba3d1c79d1d1e00dc7ca8f770f464aaa747d29d1e621c847904e339d1e0d6c1488283050e07ec79d8f191e8638dc3158e329d1f0d6c1488283050e07ec316904f1c6e195478e8f5f0e3a3dba71bc7350e66118c87e4e338e463d3a43cc85f252624f23c3c35b05220a0c14380cb0e6a1ccc0fd8e0d1bfa381423186570c0618ac3918e1886b70a44141828701960d6c7068dfd0f0e1c9c70447878f0e0a4414380cb06b6383431a82831bfa21e440b885f10aa38443588e2090f3032c1ad8879032637c243cc78705220a1c065835b1c1a01bc9a3448585220a0c1ef83ed09091e1e148828701960d6c706828307be0fb424a84991c023824242c7870a6d0d6e241829105060a1c06583df07da0d6c242849b1fe614dc7bb87878a1a143c1b08e94890b0a44143835b00ca121471988190f0e21e401892f51c8538ce242904f0c5e4b72242c291050e0d6c0328f43006e121443cc259012d1216032877d244e12149738f98890b01942a685210909121e98a809686b70a441ad904f0caa121c39187270e3a3e1c94b8fb8890f0a441ad904f0caa0a0c9328f3486b7127431a806505220a0c12c887906b63c647988487042e084495e8789806e217c94980950212041c719926d1cc90d6e1ad849d00ca3c7a243c7330e62377a1adc8791e9e127431a806504b2121c40c88170f0e217c04b90b710aa00cc71b8f471d1e0d6c3c44f118e6619541c6871290f30a4414188790e463c6243cc259093a18d403293568a9b1ccc91a42918196096443c82910a9a37e48f68ef909463c448bd92bd10b647242a68291019637e48f68ef9094621e494492ff1e1d3c469438f0125123c3c98587151e214c2e39992f8a50f118c39a859307e616242c081fb0e363c44444862b250d4bfe7468e891e02069474352878e423c3a7a5c733264d1e2e24a8e888a9b1e2c42c87ff019621e42a6829104b24a2470c87150e4238747048f4b06d20e1c9438df09e971ccc99891a91c0a4ea470a478b819621e42a687310f163804710963d1d291e2e065854d052218dc3c58e190e42382439987151c3a3d2c24a8e0525f3194c9944f4b84b24af23c5d28910f11536148878b1e961274031854c9e971e2c3e69293052221e412c8f4b23da4a24031922b25df3d3c3908f3ea59b182c25192cc9e9747b47a552cf9ed61c547b74f4b90f24a243c587cd2526018c148825924561cc479d8f4f0e2a3d5c7a9933107721d6a3c5c063052209643c584a3093a47b479d85db1e95497e79d8f4b89923d2a74ace631cd301641f883df24bd1e2e43c87330e623a5412c8063052247b43c5885f252648ac0318259052247b442c85db1cf23d2c73484d526fa3cea3c5cff104b21e2a944c7330e623a561ab8dde899f114c3884291a59e21e414880cb1c1a3c1412c800380c6133c7af84c909963e4473a863d0bb6041c3e68e952526000a267d38f2512133c7c852cf90f20a440658e0d1e0a018c12c91ed1e863fcc01b84c91f22176c3e6929309964cac73a525fa5ea497c16c52bb8c5a4aec97d8e42a577413c3278f91056e018c08481b090f3032c43c829e899f133c73a524f8a863fca925c7330e121c2c2908369251521e633088789cb71be47e04d539aa6361c1d08d5e90f307ec31092a92496493c72d87350e66413c3018879141f1acc7b94879a57600dc24b92cf10f20fb41f383910df6283a43ccf110c8621e47e082e50d4e3eca967c7330e1205dc385528ba5163b7a95dc6b31ead492e92580cb255e383295cc53d0e114abe3598e20a5531cd4399846329c94a8639a859307e616242c08f531e76118c444529d8e4e1c8c7c152978c5a1ccc398923aa4cb1cc438a8d1b1e621434ad1524fa49e3c64827924b0cc2) (ReplayFast.packedGroup 6 0x7ec1b0851d1d3608a419f84f70032012c63d86031c1a19541348f0480831bfc1c1822303ea025439983e70e620fb41358f431eee3c947ca8f990c56436474d86e7008213b41488f8d0c2211dc40192270c161c0478282691dbe3834290878a8e031cc431587330f11182e13582230dfe3e54398862b0e660e0c7cc86e705223e346ef809521b23d0c0fa84ed1d3601043088477100e1f64401922707be0fb47cd87110d5611147c8886925c2390c73a92ad056e0c5c16f82e528263c12148c6b11f3509ae135860b0c0e0a42135c70110b621648e492270e1e09ac7a7880503523862402c6351d8509ae913838303ea02540fd862b04d620147a992270e6a1ccc4be86030caa494477c48058c5607d439987310dce13b423b8001268d1c06380870f9f06188631586208e0318d437f81f50e02197c135c09521b218ac31a86ff070607d4399873104d63cd478c8e8b00821b9c27684771006489c402870f0a9a3abc290806f0911201631a848303ea0f9c1f6901f1dea122413685211bfa1e2e3868197071d09ae140826b0f1606a46fc478b8c561ccc39881a91c3a1e2637385670a991c060fa935b1e611bfe1c1822303ea1bfc94487011f2a3ee431a8ff10f0e3c3c3c588590f12197a3c5c7871e1e01c431a87ff244e1224290870d06d24afc3c4c26d035a3862380c3830e02133c7e047018dfe088c0fa87010f12069474d47898f123d0a380c78703ea18d43808ef9034a3a1c27b930904fe06b46fc47878e6619541c2870a8e03133c11692891fe218d40fa81a50f0e3b7c290870d06d2201495f826d103a20e43c591c910b606b43804839835a380240ec1ad1bd91e1e3c38810900b1f1c3c3d1c90f0d1f6e7a18e9b0f133a2440192270f1219549288f048f131ccc384870b0a420e1476f8f048e031e2432f46ff8706120c0fa80950e6616242c78f3f1f0e4a247c186ff1d2e0c6c2f4870924ba1c2a37fc4830e66163c2c4887f1e02201474446d7993e326436b8c7687071bfc0d586ff0de6088c24181f5012a16242c78f770a8a21e470483831d7214ac13f8c9a87073cfc1118f770dfe21e470481f5012a09fc2c484830de6163c2a2863f257a326c42c87030ffe4afc64183831e011bfe11186ff1a363dda37fc22310721bfc3558f9a8dff20e4111809514ae37a470a81971c1a07d47c88f9b0d623e3430886671c2a18fc22d89790dfe1f6c719881119061c0496c46ff8c7e116c37f881d102e3b0a719c1771935385679286f3090616241f383ed0b1e3af42a783930a560dc46424de984462f4a41cca57044620e45e9c1a90f011e3630581f50d561e04796878d1faa3bd241cc63f03ea4af442c922710721c7475781971d8637f252bc2230bce3d0a43cd2130e2a3e0a3f5c1ad1c411f860ca8e208f1338841368f148f0f3ef47ab878b1d490c6e02a831a831b063475e4621812a1ccc39890d925be1b9a111c2230f0e025431086a903ea1cd41f8873307ce07ec359878912fa180c32582f90f97173478a47898d661e2432582651e291e2631080950cc91e1e35486b31f6d17361728c6684474abc24180950b261624354835309ad07d611185cd23da07d43598eca83eb07d450785cc8c5b064c2a745cd8c5a088c0fa809507be0fb47f98e0d1ebe1f8429b849b2416143428785cc8c5b088c0fa809507be0fb411a87e10a6e051c3c3849d094a18b47ad4787828e08d41ef83ed1c0a1264704862d8a1a17360d58360846b483c70284951c01088e0fa80950096088c11a94cd0fc217347af839700ee01d475b8efd00e639b42c9858907ce0fb40d687891e39173604a82350fc2012ca66822300e601d403b81f50b9a3d0c0d483968b9b0f9c1f882f7092a124c73a8f051eee0b8c0d685cc846b088c0398589004207d439a85930e6607ec31682351ebe18843c38602846b088c03a81f51d6e01dc77e80731cda02542c9858907ce0fb43c48f1d035a08d23c4c1e5073609ac1b6838f156e2f4c0728c630d3a135a316c22306660f9c039807500ee02541f883ed0c5a126424a887907360e3c52b826b0f1220a41b687cb156e1fac17b83b1061a318a3c4c3df07da3ae43c48eb294af0f7c1f68f011df21e260d1878890f30f7c1f68235035a068c78c8789a45a0d8211ac1f50b02163c1cb91eb0a6e484c11a46bb8b1250ba316c22300e6162403a807703ea02542c9862d0d761e1e32284d68d770f9c1f882f71cea3c1417181a70b9b3af478283e707da1734792462d8446008439a873303f6413c30186211e8614ee249853a84470254aeb41f583ea088411141f583ea121435d8f43090a07ec3168e371e0a0254737826525751aee0fa84a50d7602547348e6e8d771ccc79f85e725f23d4a2f3c71d0e2a3c649448f4e89231c547d742919e8e1ac47ab422383ea47b470041f583f61ccc39a846303ea180c32785890b02164c1f988891c6e0a44251809507e20f9c1108df91c3a385424684cb060237a417682670df231b2110c0952bb107d6148849f0946046631586270c161164265811900ba020c04280791be237e47048e111c3237a431b84c91c2a199c17681f5261638720fac1f50d720dd42f387cf047104662f484cb0c56189c305845908d20f7c2c0858f09221324111804b00aa01441108e091c2238646f48e151bda14740e98de50f3a))) (q (ReplayFast.packedGroup 6 0x6a400191b509dd000e8be88530f4e264c1c18463004200642308023224e400c24e91310d5244d41618109116e000c33587d321cd13be45f8fa113f112e60fb81f90ee912de1c184b70abe174ca388842896f543423944918f4e45f44c984b910a512164218e3088f310a42244477875e092a239c8e7014e28121c2c7a722fa3c1c6cc438394a20e142d6846308e6174c2e883830b6e16f42dc8a4712a2292c0b8941688e70e14205846110861e9c8be8d992306045c365851b27fa291a1c2c40b0aa229141c288cf10261e9c4218e0714a10fce23084670f4e45f46cc9183022e1b2c28e43858aa229141c285ad0366292c52885cf10861e9c8be8d991326460c42984b70fbe13bc2b38a46870b16ec528438389da167c1c18351108617442db85bd295e05c44a84383a2fa1e9c23091831b321b2c08b84f50a36291a1beca55148e2464a8689f286ab184c3dd431b82060242135c061006a11e2035c0a5020601aa133c4e125d2505a113c6e318ad06c616181b08447145ca14851884430b0413792228437194c41e4001a3da00020fac0a7158506362928ecc82333cdc3938f9a812b3dec3938f288083346c8828f86807b102c8cd8852806f099c13e8ef48007018cab340018082000400180371ebe08847064037890a381435481191ecd000e000804100063d7c0208a0e8007121400081f5012a0fc41f3803708ee000c7824037890a099427b8f0480030104000925f000200dc020803d044248e201bc001006e010401ece651ecd00de000803d03ea025401b928909923ebc398821b1e1a09b4454885b239206343b5421ba61a0e1438a8fb2806f000401b84c90cb607d404a83e707da3cb4140821b0f3a032c1c78ec51e1a320c1b892288437194c8df403788c6000439a873303f600dc31786030c5609ac79087230e1d00de32d80890f0200f430381f52372196c0448781007a181c0fa865f10be4a4c85f81f5006e3a34400822308e64cac10d809503f618ac86c83828447025478c8f211e62200486c8e8a8233012c34680950b26162490d84d68003025411195d9044618c401e860703ea02541f883e70002380413f865f10b21ffc08c84771df1046617285e28003088c01e860703ea0254434822706aa37947dd8e190002472442d933706fa1c543c38e1c800307d404a8e891bda0c6c08c92ab0e2a000470e8857238e37e21aac1f50c0e21a433a809504fe4cdc42d91c90ed613b41f98fbb1576041c10d81f51d120d542658e5686ab07d404a873106aa1b5a1f9c1f5012a0fc41ef82d91d3239347448e2706aa4f92113c1f50cb61e0499b885910da088c318803d0cce0254113869305be0b943348df8844f02540fa803d266e088c55d810710b221b43188667044d0e0e71b8e86844f0fc41f386930996477c17286691cc1088e01e868d0c0e01040fa8f3b10d238ec113933710b6216442f91c925260e0c702876b09da07d43d18eb704463dac744893c870700f430381f5012a378c03980771ffd089e020827d04ce09fc78e8efd1c0a4d7490992ce807b010401e8f630d623dca01ec1f5012a1cd439981fb08c612141138f431f1a2bfc3138e431c6e180c01e8f050c5e193c7c882e50d220994084806327a1089e264809507e20f9c113847706fb0254133827f2bb237e2113c3f30706089c1be8f9e844f07d404a933710b6217c8e4929306fa089c01b803d1c223a7c723422786fa07d404a8491044e17a43158fa325563dec3ce81190f463b02248c1f50096014470890b71c8d0fce02081fb1e8e189c2f392a08707118c0fa87350b260fcc2c4858103f60e0c8d693370c4e38dc44487911f664a24248438390b21ffc0fd83831f3e189c71b8f0d1cf2132c73d438390b21ffc1c184f7812a121e1f883e708ef477c3344383812a0fc41ef83e705f20e0c35882d91e123a7c17285e31c210e0e0fa80950f950df639a87312519088e39987310c561b9a0c6c6d1193d010602085510c42088c020855125de01042a8858f0b021454111818d03ea02541be8383193213c42798e1903423a821c1c223008209ae39087271e61088e0c680410aa2088c0fa80950b02163c7a1826b0a2a3e542788c9884d701042a88620831b088c0c68f43008215440fa85810e62163c31085151f2a372c39284f10e2e35ac7928f9906aa1f6a0c6c18d0082154424187330b12163c390871b0c4238647dc826d10fe3c3a0c6c0410aa218840208551044616042c78515031a3d0c7ca826b0e4a3c92148c19b1d3509ae27886150aa2120c0fa85890e62163c0d08e9b1d5220243cd81950a8e3af4292931b0da637720c6c04103ea18d47f8818d1e9e0a4499f8ec7032a0634135429183ea20448e48ea91d420684135c27d1e61063639080418e6202540fa845b070601040c6863504d60a4437f82230e461e3478c42918c1225e464f8c9d0b3e16ec2e58841108622548be87530e9e0f2439f86670cbe1b3442d426b831a010437f87231e6d06361c182231f323ddc7a186ff0e6606342f487090a4214f475e826b03523832135c06f03ea00dc5e98486831b0e0c1118f990dfe3ddc7a1804103ea025439a873303f609ac0c686550c062f4c4be418d9e4a07d4782818d034638320c6c071006e09a495987ff10520632135cf251e861b2c04a87350e660f7c2c083ed0b1e) (q (ReplayFast.packedGroup 6 0xe1620e86870e8d062e20e940c81b7062c06d847306660e140c583f30eb228ea1f9c4730316036c32f84290ebd0e16a248e6b0d0e555c1c281410d21036e01580210032009c49880db14760ff423988e7274a204c1e7c7a70ff253c21dcc1470ed50e1620f85b30032009c06b819f03a5094ea5d882f09f9062e0c58472845f1e247f48ff48317062c51d8a7d0b9208bc2d48a62845f0eac36983ff236a46cc44983cf1e15062e30980db8316036c0d286cc81b70fcc0c580db13ca0e1450285c90bee00841298a1923b60f143e989890e4208bc84a4253940a17242fb85ef004200641dc89890452094c39087d3212a096c84947d38bde17fc37486ed0f9716bc3e4c7590d0e51921f9c18b01b60f141f9472188c2119c36586d30daa29f43208a6e87e726e44f283031311062e1f98a7d08260e140c587590d0e1d1ca3285af2aad062e4dc80db13ca0a941f98a7d08260e14502840303661d6422a8a63084210dc72c95231431036e0c587210872104c06d94e91311036e2098721070a28140df85c90bde00640138259045246ec53181d71372036c10280c9033a408a3e1c759104d1ef68c394de8f772204397470f88521c3a3d1c41f03a51e461d9938a8c5f1034317478d88320d823c5c68d01be1bcc9a947899fde127425190f88ed7118423386e30c8316bc28e45c98d9a06ac0d48641147617240f38963084e294447380a708e617bc23185ff08c20eac3af865f14fa1ba43698ff721fe125c883475f8b8a29d4387c3f929da53c22e4c4730c821194233893103de048c0dc8a6f000629f42d787310b92165a320c6cd0bde00640d481ab03da07ac32084731262258c53783330ace294453a8701143210dc387822b045254ac390c75903151c3e49888e708e6118c23087211372501c38780c1067640ac7e1849720591c86207919103151c3e49888e708c611844dc9407018240e47e2849720751c0619083a10ed91bfe37d83a7045e4382320c1ed134e11ca11cc64104711b5e28d86910dd11b360548a508d23118423385af0a2d197e39881b70b664652327d199038d18be19283b306c1188619283b3086e0e3a30ac4292ad5184e0f689308c17054c379854a8c13210c8be8e908c0f02a450f44f589e64292248c0011dca3e347cf8ead1c8d11b652a8003123102a60548565015211b42ae8a7488db118c23386151765115e48a800314810ec6453800311d90d661f182d2851f10e49194289887246c20c5c00314f902a6147860b09ea062c14990d501520ec4038828f0c160d6412c8461225e455471182890f7242143ff85db1f490ec614784f50c16062c14690ee851f1acc0c542898582213a0c5c3590152182c12c84f508c2062c1d891292102452c308828f0d56453431d866705ce39dc22b849110de43ac23691c105120a14885822121a50ec60c583590152118424a907b2256182423080a9092a182c27a8635031641ec1ac912b0c0e1884867862f0762439414490fb0f7a184a1d8c60b04b213d42308ea70f8e47041d892228c5f02a424a846109ea182c0c5907b06b244ac31082c1219d188631a8259050a439475387c90c1321c473b912d0d5644ba1d8c03f076112468a5866704b2115c34990eb10de0a14432860925ed062e01084f506b202a43058259004e188435584cd031612548a6914b0c76199c22b90eb050a434c30485eb0f721ef443688670d264c8416f904d24de079ca7c44578c7612420c5c18b08c2118c4ed91950b3213d4054860b04b244a4896912b0c6a199c22b8fd50922439222bc461225209640138457252253e420d82d503ce490a22bc4612256433c16081f30c0e199c22b904705ae082c4dc87b910da1d7c34986f5156118861ac95108c2b063c27a4613a43e0ec60cd909a86b31abc358828fa2a211840548495225d062e2318461072e3dda054c46308c2448c27a860b015243a41469139050a434402182590032009c0c583590f86412c15b80d68317118c27a84612246182c05490e90512440c14290d10f7e1e6c3de88670c32010c8a086ab0d62063c0cd913d227642bc84e82c125ee0cec086846b025902a623184f50152069c88140a9851e182c27a839b08c6434411684612246096414c818b01520c4c8a085eb0d4e063c3dc913d215e1ffc31e93be8153063c0cd90af213a0db4054833b0fd20ec20c5c46308c2448c30c804322821a9c356913d22760b94160818b04410a3e231860b09ea0a4c89c8637051e440c12c85f70bfe063c0cd90af213a4a14290871d0e1244fa305c0190042028427a4609a1a60b048a544f588c2118c27a86090bc5122e31f848a8c131acc77f45e3abf6126c25284a1224913d630486b309ea178a304c46108c63bfa27ac46308c213d42f3c493093240022f1c46308c2401227bc46108ce553227acffd09df127c80344b78b7a10b47e5449180e20b9443b400380060fce53180030b5a0fcc8da847287e7000c44887771f42239a1c2c33308e503360668e5887070edc8284003896e000c52d88db09ea3e82001c019037e009c06a83830b5a17dc2f78461000613d41f988d51dda26ac2b285d3108645f41c28853236a06a433a84ef00464cec332897f011e3f721f9c38309220fca27ac3830f4e0fca001c38300060fce4218c32800716b423087a722fa0e141f985810b06) (ReplayFast.packedGroup 6 0x26c4a70918f13060ebc30943cf8ab655aa1a8c3130031000e06d801906a2000c1fe83cf0ba6210442688950ef2119c3ba85fd2bc653c421f816f07361bcc9ec8a0886a30f3c1a881e70372006463589350e6216bc8ca85c712561c3c1dc890a879f0f3c0f39652879f15440548351037200640df83fd0ab611b439885af09ee1a448ca86e3022e171c4ff83cf22dd119e1a881b90e6216bc34b435181b6119c1a8801903ce119c06d85bb0fb638c4420889509221414495449183ce119c06d87db003238c442187a7108222542dd81b900061244a5d881113fe237c53b9495061a0c5439889b113be260c7179392892316ec00c84f511b61244a4a830d062a26b44ee9513130120460f380db0fb60064402ce310fd3210444a87d38b761412233c0db0032118c23381710b8e151c2a785510de61c862e988410cbf2254af1462d87fa3f1a30bc43f02de0edc9ec45058df250f222bc82d1049006600c845703ce253c06d8461086a14145168ebf146a508c303d2092815141621a80db0b36006427a84630ac253f4aea956b01be054c37986f90c2d115e00c86070032232406d89150b76168422b85d110861e9ca4b89a103de1cc40c985050aa206e406d85a10032118c23385670b8e153c7ed8a2d0de652ec558872113e1141600c845703de06e4398862d0a0a15a2316c0192699185e9a98a3488af006422b4613885213d4420884d112a1de49f6844906260c3418a83f91336270c4f6951312e5182e37986168bfb168471884c1069517be8bc88950baa182ca1e43b38a563f021d8d48d05ce14ca1a5c3fd08f10ad62e289de805710dc1d940278b8a18b2010c561293d006601085f7004e00ac8ed80190fa6197c06d84f50bfa17bc2ff81ed03d6114c30983b10fd254bc43280e529fa3d5438f907505ca419a015c02700321f4c32f80db0bfa17dc2f785ff077607ac0f6952f0c260ec43f4843301ca53f47aa85510d6641c2013c2b5055210e43e9865f01b607ac0f6880480330ad40f587d3081e13d423184670032499c8dd81ed01be0eec0d581910c263d545d98820803307ac3e9865f01b617f42fb85ef0056008400c85ff004e54bc0f68613076210d43f480e529fa3d54185871b0e3e2044844907905160d2a408c7d30fd20ad415b844509ea17f42fb85ef08c617fc0f586132a5e0394847907f1dde41aa3e9c2b5004e07b43438759070a1f4c20783c11fd64e7c22a465f8cbe036a3bad3ed14350ece1d993d88daf1b4426f437da21e097c13c90f2856b036c15a81ed06fa1684af088f7062223f21bec1ed03d6036c1be88ad0b7a229c45b881111a90df61be86d68ebf4ffc42146d781b60ad40f681eb0dae0c4449d437d81b616f42e888430f4e21048bc81ed056a532c1be843922f223fc06f84f50bee008471c82fb07d209541dd90aa8daf24dc807896d290e23da266c28104ee3f82139c89704de09cc12d90de892329a47208a1088e717bc2ff84610dad0ad60f682b486fb22ec4ca948712090ad61be82b508e610ec24880da88e700842fb837d056a10dc8ed843b07ae0f143ac85f70bfa17fc2f7952f09ea118c9f491cb08e61abc05481a9053d0ad6010940701260df41e280db03d60ad422a84130923184c2de83b1099a241418388fc856b009c2fe82b50922036c22883f5063e1d6430981b50b7a133448288fd126a0a94204859f08621dd480643d5836a10d41ea44cd8b42000ca47875e86fb0df43598021078a10e40f694070126124406d84f523760f6c20981eb05fa13348ca8599100b592c309437d878a07b42f7801906fa46ec209840d045620f4150437d878a17bc00c8759100a08ac15085ef0bfe1ba40f6837c900b1d640f68805107b06a4054846c900b008c06d46718b3e3a8a2e4c5bb292912462e480a90e6229544d288050bfa17bc3458671148a19ec24848058b9202a400089a50d661abc77882c11f5517262fe87310bde1a2c3388805107a21640d480010e621e0415085c890b313d42fe87310bde1a2c41e84530d6920f61ef83e70d662182402c4910d663eaa248c4611e8e118c7b184f51f1a125424846718032009c06b464187e2190227ac4f501b517264bf898d0cf625b227ac68d0ce217240f1868d100a20f433885c9144e24542dd920d0ba20f2427a467188c2119c42c81410b62145c2a881e70b761a342e9869d108222543384859900a1a34b1681e710b120f646a883d11912016346880490cb10cc21789ca90b3078c9068435129d19c6a2f86710ea9215e755835c8f2310343c8480583d607b4402484f858240ca41ec59d03c520a68018829201120e606f903e8e2b20e438a91630e32445a38ac7150e46448241cd11f22d61c748b04829892a405a410c6fb1425190600082d48a0b119423084670a0a4fcc320481d846a3fca408d48f1cb1202620382c3039113d677d884289e313c427a480780020fc41ef82d4900b17242dd920d0ba20f2421a8843115a23cc77d89568c5b118c233862d0a892006a4994ba8fd3241400189e88fb716842cd89228fb32084423478987561b4c3798c4c8ed71304224475f91da525c4df46138c2623ca390d18f13a10df623081a9033602a428d837c8d9b383c1c7465f8b3e16745334613800625a22e4c5a10b3a247227ed25508a911ce46789a5060e274a1f9c43f1dd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd4399809700f6180a04bc61d0e2e3ef2048c06d0122192404b8fc0812301b47e08091012f1c6c7cd409180061cd4399809680f71bec0bb8a0c80db0174399930b0ca6150c766807b1f361e1c11987091e2a1484036809101360ef496b409b86d23e2402e80011de23d5c30c86cf033a3a92048c05d0f0e3c540008ef104b6000c03d8f9b26163e2432987350e66024471084a11eae025e30f96088123017403d8f9b26163e2432980011de20f7c2c083ed0b1e0a5496b928f03423d5c28a8fbd1d4a0d9427880ea80f7017403d81a71c4101ee2a18ecd00ba4c2c7c480011de200d413c8061094a025c3be87ff0f0e3d2c78a8369046d017602e8f3700f608cc7e087190e3e3ef42fb8f8880f73cdc000873307be1cc41f68f9b02321c8c8ba8f891f7a1c2c9eb85e90a2101760d18e2100ba3e6c03d81fd01223dcc71b80011de23cdc01a87231f7a18a47ab84a30c463eac44181771d9a01841aa405d80f607f40488f731c6e195c02e8f3700023bc40d18e2104ea00d41f383ed0c3a187c7de8f57001a1f044058e8d1f12480c3ce83928123000c03d81fd03463cdc0008ef10e6a0fc439983df07da02447cd864b0c06187430f861b2c863ef47658fab05aa0cf41608cca8123120c03d8f3700023bc40d18e2104ea00d4399858907ce0fb42c7849d0c1a0244766839304d61dfc8e0887f0a4a0832048c07b071a45d203dc3691e6e000477881a31c4209d401a83e707da3c541c8838f0a863dcc95f87c70f9a4704949800d0a3e3ef47c485250a7a083485e860d1f35017679b80011de2068c7108275006a0f9c1f6805d06d201ec0488f15071e060c0418f73257e1f1c3e691c12526003428f8fbd1f1242f4292812f1f35024602e8f3700023bc40d18e2104ea00d439a87330b120f9c03e8241010a020412682471cfe07947b985d701223e6c24e863518ce4c4c5eb40919e6e000477881a31c4209d41ef83ed0c3a187cb218fbd1d960cf463b407b87ce0fb40b9405d9e6e000477881a31c4209d439a87330b12163c02e808501023dcc766807b1f82153c1b8852b190a364c1228ecb093a175c30f8f9a80f71ccc9bf405d80ba3f0403d8f4b1ee501ee78a8f3700023bc40d18e2104ea190c04887cd277e3b3403d883f1cfd024678a864300ba3f0479b80011de2068c7108275006a1ccc949880b0a3e3e240488fbd001a1ee43ff8e9d277e3b3403d853d1cfe1c4c176864d1f6d024639893d7256a08cc2768f57259a3e6a02ecf1500ba3cdc0008ef10346388413a803506de026c3e387cd2382205c0068fbd0122020c7b984f72531024679b80011de2068c7108275006a3c5402e809b0f8e47040068fbd0f9a205c949836f1d9a09ac04884f71ee6123c24a44f79c424b6c76592b51f1112567668f1500ba0004778803503e60fc42c483e700fe39fc0f284c91f6e0c0417689c917f234840ab80e10ed1068e79b80011de20fc42c483e707da163c13781a300e601dc03c80751cfe0bdc78a8f731d9a0e3c171836d09ee3f042a7852b1a41068e79b8505092a17fc2f780011de209bc1ef85810e620fb42c785f71f7a0d7c3099301051a068c63f851d245d184e39983e707da0e441c78647257117de000873307be1cc41f685f68bff000477887330e620ccc19e94451f7917be24a850500020f7c399873107da17bc2fbc61d10ae51122f7c2331f823cdc38c8fbc892b3cdc28285250929144693c851106b914960008ef10e620ccc19e833b1f7a4f9c75244959f36141429293611ee618d40008ef10c1a3cdc13785ef245a3d5c0218495275608322f7cf9b1e6e1c8c7de4525a2ea3e6a282c5051f1217bc79b45058a0a3c5429283f107ce17dc14691df04ad17de2828f150bee14947c48f9b093e3d5c264898f0d6917de0fe85251c6e3e2408c80011de23cdc13783df0e620fb4146861d2c86327c7de86d318ed149639985890b1e149443f85448a4b3e247b985950a4a3cdc78885ef8e3e3f02292cf731f123cdc0008ef107be16241f6858f1d9a151c292819b1d4a0d7419d8d6c8b2b000c0fe87350e6612642498f9b1eae192c30f86028a0b3e240008ef11e6e09bc0c78ecd0a0a3dcc9c085950f8e4704105450587ce0fb4116838f1e963b341168f8900023bc479b826f0b12163c7e085490a4e43c414c874484170004778849909263e6c7ab927b131e394c1058faa89ef00043998c6328224eb227ac3e707da1bcc1c8922489230004778849104de3cda248c0011de209c40d08e2088e70ff42d0900f039111b600182d905aa02ac8f34467800610f41548325231e47c40de83dd1db600b4ae294d488c712349a9446187d20f6c1ae42b580060c6404940db9b6635dc3878dd681530c94013c13f286900661e584488007036c001801908c611842dd82b5004e154405489510ac217bc52387a51d7e11b4b298473022e45ba013c2b508ce1bcc013446d856a118475f8567028e02a4348846c87730fe45e74351876e4ee215ac0db0006006415a895112ba15943878c6b0152251c4b483b90ad10ad615a835108ce156c06d446781b61c8400c4465913a1fd42e9435181b600642dd943d113a1fd46198a4a856b17dc2ff87090032036c27a846308ca208437c8a4b0aca31ac53b873111be174c420888522f2162c2ea88ff29960d440a980df056a) (q (ReplayFast.packedGroup 6 0x1cd439986290c061954020400d807e196c04b805d00020fc41ef83ed006e03b414e8095006a026c00681731bea382470c849f1c0218a428986b125f60d746f68e111bca0b6c051417380020fc42c983df0b1216041f6858f094a128c76e8f831e7e18a428986b125f60d7474b8f7b05b6380c051c33b058a313a04dcf21094a37f201acdf9094a3c02006c00107da0f7c365835f0cb60a7401b83e7001a37d4704833d0932028c7028543071e37c41b68c72801b00041f683df0d960d7c01b84a5093a3b747ad80350156003404d87b90a861ffc97e8eb8812b00fc04b800101da1cc402e83df07da01047478095025f144c1ae9276812b000409787271dba3c0479f863700de1ac404a412f80023c847698dfd1dea3c6431b8063101e01bc79686a3012904663bc951e81db025c01f818f07ce0fb41c780410b12163c7a591f481d71ccc2c087310b1e1ba437586290a2d02ae790833d1f05026e1f683e707223c84780809b1f0d028e70e80011bea37f41f383ed1bf20e4404dc25d040500fe01f86b300b9020e00080831da63bac19f8e82810748c419e83411d15019661b8b4118165434618403f812e017400083df07da3c94032809b2a020a6403b80eb01da0d7400180011dc23a6c01f826f07e20f7c1f6858f031e06a404f8ebd022a3ddc086802d0106390c16982bf1d62332c3df879b025a157c669408381463ddc74d80011dc207cc0558e7500ce4e6c0418f4281db066c03240eb80ca000477081191e49026e03280011dc23c94137809b1e8603ac076811918ed03b60768064813700047708f2504de0f7c1f6812f0a52026a097c0011dc20cf419d8f950a263a6a075c0eb1ebe14ec03240eb80ca00047708f2501da03ac08cc33b052103b600083df07da4f0a075c0011dc23c94137873307ce0fb424381191e0a3c941f383ed1f320e44101406580023b84792826f07be0fb470682a1006a01941af8f95067a003463b87b90ffe03ac04d84871039026e0008ee100e2313c16082bf013503ae70680011dc23c941378f0500c6176c3558f9080cb04bc0008ee11c1a0a84792826f1ebe060c032897b01d603b47a182f51d3605cc7cc81871c2905ce00180011dc200d439a87330caa180c31183551f1903ae0008ee11e4a09bc1f883e71e0a13d47cc924b0c9a03ac7c8412f80020a841f383ed02e6121c097839082e700041508f25261a04bc7828f9906de05ca0c1ce0d1ebe207424d80911eed05ce00082a11dc23c9413783f107ce08b43558f9105f20d6a097c73307ce0fb408cc5430ca60e3c38540ed80021ccc1ef873107da144c314835d0dd1026e721935f1f19025e267805c81231ccc39886292475020e2c0858f26d101ee2c985890b02163c17194ce80db000403d806d1dc901ee16082bf1c8d01c600083f107be0b4c9af864080df184402182c129ad01b61618e2c80bb0004778806d1ee6020c7cd809109223a940378f570c3201ec7c484931d52200c913805d1e2a01c476f92b70a42026c7e0405d80ba01b47b980831f36024403d8f8909223a940008ef100de3d5c30c84931d52200c91380ed1c4213cc2c785810a2e481404b935d1d9a0ecc6e440ed80023bc412f92db1e2a1e1c7e0406f812209640418f9b00ba0004778806f25aa192c78a825f0fd501be001806d1ee6020c7cd809104b2017430f93711f8218fc2488ea500023bc439a87330b12163c7c485450a4603b40378a49102a180c1b3864b1e2a097c0388e21032a3b341ba92f081db3e24048806d1ee60004778859504b63c52048c09101063e6c0368f7300ba16242c78119025e191c3c3823301363c541c386430a8e03b40c6412f823202440418f9b00da3dcc02e85890b1e3f0431f812f012e15142a78f1501da060c03892d5032e19147108fb70d5e49ec7d58e53021206c2076c06d1ee601c404880831f3601740008ef1052a388476580350c3e4b0497d8ea51ca60afc0768df70f7103b60008ef10e661cc407682091f7a0ccc374412f9f82046404880831f3601b47b9805d025e3b340b98f8903320a2c14a8f151c424c7c0d28ea4833301740368f7301063e6c04881191f8204bc0b98f8907ce0fb437d8c850732192c0c6d2d5030706b476541739d9a3f041f383ed093616547108f1507320a541ba8c84825f02440418f9b00da3dcc02e92051e2a1bec95f87c7238204bc7c4849b04163882097c19900b904660418f9b0a42396c04dc7330c8e1c22048c0910a42026c78a854d1cb5026e0418f9b0122026c7db86450a421ccc3848e5a81d70be42e6409b80da4e3c7b9409181063e6c0368f7300ba024404d8fb70c7601bc40c87cf012e4ea478a40978b12163c04b406f9dbe122478a806f240a3b3204dc0830d523e6a04bd2050f0e153a048c0831f3601b47b9805d19360a2c78a80711dbe20643e785db0d523eda041c07b1f12020c38d8fc0810701740008ef10106098413c8f1526ba3882041c06d1ee601ec7c4849900ba1e1c78a80830e1a0da41c3818d2515020e0368f7300f63e2424c86350a423b7c0008ef1102e217c9ca406d80da3e2403dc1ab00b901b60368fc10b120f9c1f6858f0aa202447ab807b1d9a152429388831e2a0e641ba8d93093e12847cd93631c4101ee0488f5700ba01ec25087e080f7000c041806d1f821c6c7cd90f10c92) (ReplayFast.packedGroup 6 0x1b4c4de42dd83fa07fca8086a105f10a5e18881fd03fe0c54185899f132210e488c421d813e084c14b40cb8dc645fa042c23b23f501fe37d8b06809f0b7c22282b7010a0f74006843923e20aa420683eb1db603b422a804f06c20d7410886a70196266403f81fb08ce49c417a87c526ee49c434681b70b1616440dc821d24e206e416e8ca685eb1f1401d8e1b1f2e3db4799849d0c6a215442e831685bb1a342c5859123c653240a9854f05ea1e1416e8c8885eb32c416ec6db0135087659a8b5323c64f8c0a9854f16b902160068439055210348d0918b010a0b7410e808508720034154840d23e2115435180ed13b2008a16ed173043e0144001421d810a02dc21c82a9081a3cf400691a123e211543ac8ed70136029c93380ed01a2510443e8b33152a1b2c33a8740810b00348c7843923160aa4206919705a6087404281a101ee5062144d30d05110b360538b1c810b103415482d3087200349da86271e7a468404d926700fa0a22027c2a9001a103421c804f21160f741fa407f80fe021417b404f88720aa40279173081a00341a683f5037a07347f5404f801a19d401d918f08720734154804f0bd24a7c17b82cd0036095216dc5e71ff90b36027861b03363b62027c439001a19d401d918b081a46840278002858f0bf48f280f88037006c00880d4858b155c8f742958ede076a148c325076e0d82145c5ab0186092a13cc4bb0aee13ea13bc3e91c7109ae2d9813103a509862b1825388d6168c280424d8ac2456a122c5b903e505ee273817b0a9108de8b8834a846b168471842338b7a044a110c5bb0437166c3b88e90841f0aa406780f728b908361fe864f0695082e1cd834a8413169c091825281570b2c16683f480bf02ac33786d90d1500c602f80310635080e087836b06461e840b141f38b36173a0f4c887112245e43bb81dd03c33664107899283630fb439883df00020d74377412b80a63c9c24086290e99000e001812a835b000c79c41a5800631920d1c0032c4106860018e168333000cacb41978006549a0cac00322890636001923e8313000c814418380061a520b9c0030311051600191f88273000c83140f9800603e2078c00301e104be001901881db000c4a040cb80060c62058c0030be502ae00186328147000ca1f409b80063b4204bc00310f5025600181448107000ca51407b80065282038c003027101b6001925680bb000c90c404180061d2a01fc0030c0500b6001802c806f103427e403585ba4d22006c3ed07ce025c006803500ba01b4020803f006e196c0008299035201c411a406d8a860e3c998405d801a025c01f804100ba06a4036871d1bfa12742658f1c80db00fc00681a90082387424e84cb1edd017601a800d007e196c04b805d00020fc41f3829905ee01ec041806d1cc20b9c3558f0c81071bcc04b803f006a00dc006855100020f7c39883ed18e2020c097835f18c21b4c04a4083812e00fc01a80370e6231c43798041001a15440418723012b31bc048c59f0b7655ac2e783c92c71020e78c84a3035237f203dc3f107ce0bdc000865b053200dc2a8873107da0e448b4806d18de31c4631859f293d01b6355807a808300d4006803f0cb6025c000804103520a72020c097007e00d401b8c9d012e00fc01a80370e62327c006855107ce0fb42cf80410de60e44021d49f1905010604b803f006a00dc2dd800d0aa21cc464f859f0b9e210444a804107e20f9c558874f29d6319a020c097007e00d401b865b0002010414e8731193e00342a883f107be010c1698c5500da102433a8c9d00df167c05840438086025c01f8035006e196c0008041053a1cc464f800d0aa207340378c9d16ae19ac2cf848480df013c1634043807e196c01a80970002010414e803700ba0fc439983df07ce1cc41f6835d18ee020c374862305aa315435582f92cce2aea01ac03f0cb6025c00080410542010c0a980910f021cc464f800d0aa200d406f8c9d0b3e522c0f08bd6806b00fc32d809700020104150806f00864594328800d006a1aea021c03f0cb6025c0008041054201bc02e800d006a164c2c483e707da010c03e86ab09ad02460208097007e003401a865b00021e04150881d00e301c40068551012e00041ef873107da02441af819f010631fc6278c7d0b7615bc63c406f80ba025c01f800d006a154432d800107e20f7c1f383ed00821e04150809b103a1aac358809100e21c4417e835f01be02543988c4f00de01b40f480d88137017404b803f001a196c000804105421e042a883f107ce1cc464f8711193a167c2dd85cf108238e40f58bd6812b067c041406f98fe2f443388c7c808306a400640358cb600041f383ed0cae1e7406581a90541003601f80970e6a00340fe803500823a3c10d80948087095c1c9824e806b00d400681fd007e025c000806f1dba3c8479f8277012a38dc021885b266e42fa021c0011dba010c79082770c1a47042f5820d0156188c1608f7a812b1ccc2c4858f10fe0102037c03f012e000403787271da501be01a803f012e017404a8f190d563cb431886b100de3ca204ac727007d00d604b803f001a00d43658e8e806b07f401a8f2123d63cc424f8e370c523c6201ac72703fa000476e8f830c1a00d41cb8f3f1c6e132402184cb0c463dfc7388f7b0c62199c9c2886f2382088201ac00303fa))) (q (ReplayFast.packedGroup 6 0x48c1d5820c8417100c40941f1849a007c0f4d627062a0c444cf415182a62eca014c9ef140e0b04014835b13d6108c1614029858228040fe8201005210fc0f4816f077a0e644b886f303e2054432f87f683e307f40fd89fd0ab606ac0d38fde83d300a40fe82011bcd00a6160802909da280450381e90b4207c450082c1005213b450381e9069a109c16141f18e321c9430a41e98b4222841fe81f1239a56e44438891112645e43fa877916363f1c4fe89eb02a2250c21385bd03ba1754033810d03d105460fe8201087e0604105838e805300a45008a0713f6158463540298052005c0a882c1057e0f7c53c42bf857e17c430086ef07560fac1d583fd14e210a416243eb8246158484b81ab213d0f7ea868a6a85eb169c10642c38b5a0ff40fd8449058a00f412587f9058619ac17a435b87560e944f54085876a0212049c20103f6024a19ac7f722f2225412d431787fe3c4c39e42c1862e243419a86fb05810cd618b85f90c021c2a160c3df062e24341d28933084608040fd90cb066a0d6c0a3835d082a23e449682c11d9d0d6e49985f10c022484373835a866b17c430086e912120cd488e43df92660c5c496859f07d6243410081fb078623d41ef86cb0da224840a38365082a0c3c47c43df87fe0f7cadc43eb862e243449983ff121246d41efc89307231de47e3431792660e444778317124e05dc1ef8909076624b21efc1fd040207ec1db906107ae024a1d9c59f074f0ffc1d587bd23690e460fe82011bce0ef447a831511450c5e49981fd04020c5c4778de702de10fc1db892d073224242cf855b0f110c5e18b83b70e1e24221c3d1c316350c5e290831702a61704213893307fe0e1c48483ab05290e1e49985f10c0207ec1c389210dce169426d89d50da2155c1b1888d022e510a1c3c20103f6051c1ae83d7082a23e4182838d12010d6e368911c858b4e9c22442b982b60b1212dc8ff1fce517a012c25b07860ae412d83870be2005c3008025033a0d6a1c3c24d003e231c15c86cb04b60e6c0fe81fb11460ef40d388c30536196c46688e30aca1eec31642b987220e1c126825b07360ae40f388b51146230c2118e5511a50e1e1c8824d04b60e6c0fe81fb077a0f0c0d3829b074e0e1c1d98e6b083e16cc356874c8767007c0f74387870e11243fc88bd11c623ac8be946a874f109c2118948872f167c2e74391849a007c463438787f20fec4cb436b8b761d52126c25b07860ae400f824d06d6267c5058911146e525c09d87a486d7093412d82b907360dac4968387062626721c3c4230516297a1b5c24d05720c4c4ce88f9058e18b2126c25b0572007c1cd824d133e26744cb89b508460fe422482c782761fda126c31304b60ae400f81e7033a06ac2f880170c0200944f78a0b146e252c3808a31058e09341adc6e9083e0d6a126c67d1cd649fc1268a28858f007c12d819d002e009416383d70eb60d6e2d980d703a50b1e00f838d06d50ae61de825b84025404af7818f0572096c722960684b7063c0d4865b03fa0b1c46188b5119a108c1d283fb11c6159486e90ad06ea096a163c1a90626268c4ce83a5136a15943599112857357bc2fc81fb0336540400f86010402267c1ad8a0b070e0b1c4a581b5071a0f5c1ae870b13de170c15c438d83fa07fc88c42c7802e07fc01484410d520b1a1c3c8c706d70c1c4e7435b918e57bc0c781fd0402379c1ca8e4512961bcc9e689ce860716cc3d1425b88922204396401f86b60f0400f8601086e17e4385836b087207f41c3825b06061bfc4b5425b83fa07ec4b786fb074e438412d90ca86070c0c18388ae870f57bc1ad81fb003e0f5c10093c286d70d6c00f843707ae08040fd899d06d625d41df835d033657ba1b5c43708720c0c4e3435b803e10ec1ad8439127e24e44a182a5080210dc4a48421064222ac0f6895f11de06cc3d6949686b7007c2e181b5086e10842fc860103f60d6c385844b06d60e1c1c694cb057222d21c6c3210f661edca9c889d27da26d21c3c99d060e230a1b5c997060e22f21adc01f087226444e084370872271c2fc860103f61c2c37d83a106b608144b783c505710d6e22590ca86ab0b9c172906a85731bec20083a110960ae4865434d8da6250a14bc565293d034e36989f4803f003400f409386ba051ca3c401f83fe080400f84130699007e06981ff003e0804227809281a70d54069840d137a17c430086e905ea10344cb841111f207ec22891cd223e436c08b8f2e81a70a5c1aa409387ea06dc0698092852f1144208829701a607ec161884e81a7005c01280d286ab07fc100834d86aa0fd215fc2bf140e1b5453842bf8da61b444fd42978076468414b82be866b1b4c49942bf882210342f8860108a21ba445188eb03f622d41a68741057e436a14bc03b23420cd41b5829706b50dae0fe81fb0fad0d6e0fe81ff12d60c1c88c896e866b0cd400b801f01410cd62088017004a034c20683f703fa08040fd836b089e063c0cd86cd03d60cd481790372082409c1ad9024866b07f40fd8335057e030486190c921520db44864335937a26d419a893886d71abc1e2950086b70cec7da4355802e007c01281b701a6024a1a6c8eb0da622f21a0c40f002e07fc0fd80251a6d0cf60fe8201248d0c6e1ce866b29710c664b2844113cd0c5e2fc81fd0c021c241ca42f5932e) (q (ReplayFast.packedGroup 6 0xa22c0c45f08ba06d42de938887a324bc2ca83d1122624bc2dd845f08ba4e240da85a487a324bc2dd83d111e22294189830d11f64e64481445b88b6160448985890b4b07ac478458988b6169449785b9036a16249c645a588b624bc2cac59d1235160622d85210b01164e1d58a028b23167c2d48a6089e313c453685a314c113c62cd859d14b1116e0f6845b03ce13c44a6458b879a210c38c95f287a3117c22e81b527110f3622f845d0b9e0f4442083cd0fdd0e1e2cf838723690f4622f845d00520f449c44513861a278a095c41f0b6604ac18180570a26120431284508b13117c22e85bf0fdd13ee08b862e88af12ec22b84fa8b03116c49445798b861fba2bac1b508be11742d485790a9915be3fb81648a6316fca1188370a61116e214845a84131b54104445b88be116c2df86f9275e508a298c45f08b61be4298454d87fe537a2a1c1b508be11743f787df110e22642aa87171c9d14b637e842d02b620d2278c5c1036a117c22d86f90a5a20cc27a84f1106e2f3229ec3ff084e31a2280c5c7282d13fe27f856d0a010b2610a8663054109be164826e8a771b2c26f4529814e2c4a293cf17029a105c82182c906b914960538b328a3f4f243718f8084d3445c80b826921e5147615483d906560b548cf8051003d144621e823b05f20cd41f4839b0d01127624e9131092e450a24ec4a3093a449a21dc43b167510468bc889508211426192878c8a0b11b48e2820a89fb08449d644f78b5222c227ac45d08be1f7a279c43d28e513c62b6856b0df214b2269c6d10daa3572267c59f28064fb224fc42907fe31ac2cf84490e3e1c949fc95e288db167445842cd8d0e008ca244231859a35ba0f4d0ef06ea42ca0d2c3e12345068e381861480d30b8c0348230802f005c2364003802e000a0ccc0170349065e00b81a2832b005c0cc418d802e065a0c1c017032905ce00b818c828b005c0c14139802e05ca07cc0170289028e00b81388137005c07c4095802e028a041c017013501ee00b809480e3005c041405d802e01ea020c01700e100fe00b805c805b005c0204025802e00fa00fc02d002f005c24f8025003e267c18888c6802f00941878016804b07a424f802483d3133c24f81e8899f007c24fc2b7002d07a60f488ae84bf3df487190cd04be3fea1bec37d221e431413690d6892b22548bc85c3092a076a24dd3f9179912660a992ea892b50c472744939cde015428d4491847a03f417d44899682464c61b438ba61a19ca1c4c38b07120fd2243c10d00ce1d72242c067014a1d92233c32b28cd114620f850886af0d5c9dd444f821a0dc40b144478cba023c2b1900a88772d2c7488b4487ef0eac014433d87f20cf20c4c43d031106c639981b08157000405540cb8ace032a15cc42d05710fc60dc9392871b126c2f3417b8b8e05ea1bfc40f2375089e20c822686b7187493c412f87c604ba1a4c43d06fd0d062e284d2867b0e74a55431b882e50720c4d1e503110c660a18fe285ef57b477341a58306069216ec3e11ee10b4630d8f4c858310748c8426f80020d22100c3c325a504be1f8812e83ff0cb436441fb8a0616842ce81ad19422d646518ebf0cfa050431492fb060506b6a0580d3a4122f32049d35f060500a63b585ce802f113c1378017089e07fc0fd80931f1e0b5c8b9841d083602dc01481ad147e034c48841ad805202dc0d6830d084a0b0447585ad03fb0eac12541ad8582279c069c5ad13261ebc44991b48127005c22780d3035a0f5c21086750d0e07f44f389d707fe16a439f88930ef211241cd83ab012627020fec30d11d6234c1ff85a90e7e224c3bc844907360eac04988bc83e31cc4a9b41ad8cea1a1c0d689d7061a234a0d6c03b0bf217c40fe81ff0c0208040fd800d07ea06b420d8029058207c41868425061223ac01e88af05ba0e6c36688c283e3279c45c80c31115034e00b844f01a61a1c16880b7139e19d451f888b1222288c2d488c7067a0c2c443897703e20e6c1de83c3141615d44f741f192ee1abca8040d3889e07fc0fd82d3089e19d4511831b118d005e22780d3063207f400b81ff03f607c47c782d707ae106c92d82f683e3231c0f88a3f03fa07fc0fd8675144616a418d82d31ff20cf44439179112a096c8ec894a867b08040fd873f0e7210143658f7913dd0c6e0f88a3f0b520fdc20d873f2a0e244218cc44f04df07b41a040d3889e034c13742dd87fa0c6a137c1fb03fe3fe416983d70719034e13781fb0836034c1ff83f903ae262c50383c30125034e0fd841b1f1e09bc0eb80d3071a10f416e839b01260d6a16ec1fd0669034e33a81ff01a610a416e84490ad61fe48be954323b2259216ec2df03fa07fc21484490fee1fe444a917d0eaa1a3417c84410632254c2d4954281a719d416f839b088e10ec19e889922fa034c4c5831905b910ee2dd895f03fe476219ec39b03fa07fc3aa943d0d1a1bcc17c833d08820e944a440d3840207ec39d95430d9616a41af80d284df07fc0fd831503ae23ac1ff826f23b222aa137c1fd03f610ec19a83d70736098c1378f8f04e61ab4862444f803e00940f488b4866b0cd4a6f443b83fa07fc17c82f70d1a20e2208ce5111fd0ba637d82e887d70c843b643df8b56092a0ebc41d03ad07c60f8841d0d0e3e3a1a6c0e52b290b0e01180a6857f0674adf424d8b4e) (ReplayFast.packedGroup 6 0x2b042bc8b05073a0cd411685938df60cf22bcc23b04530eac19a413b874607f457b841f0b661a1c0eb87c9165e11448cf80510c5608a458881652a2a1fdc09d8b04874715e456a81fd083e170c2c88b11061e0fec560856f07462c122bcc73103fa06dc8c78b05206a2cbc5949581004111de598847715aa15e457b840903fa170c0f68b11061e2b041d583df066a08ec582457983fa170c0f68b11061e2b041ef8b050adf0c941da868088ef2cc423b8af7080a07f420d82a90b862c8c2d4856f162215e45828fa7073a3a4439f92c7066a2ca433a868d02960b54740875b0d6915e61548435087a545471c8ac10fee0ea4224456f8b262cba23bc1fd083606dc2e1804f16220f7c15e8b0487bf0ffc1d1d3ef22e23f1a15ec2a9087a463c94a8f3d100e092404a41fd8b8610d42d38b1107462bdc0fe8ad5061e2b042b79179112a096c3a9823b0df62c120fec3a315ee0af459885a716222a4c21a841d0d0e467c59780b70b4207f21d1ca930b4e2c441d18ad5164610d472a8e5901920f7c1cd87a528ae2c121d1c2bd166210642d38b11152610d42bc8ac10d0e467c59780b70b4211da15eca930b4e2c441fe85c3086a0af456a82a907462bdca8287550d1a17848d587b507ae0d2c71c87f68bc310d43d987f911fe112406f839d05fa10f458242bd9526169c58883fd086a06d418785db158245e444a825b04762c147d38fcd10a60af43f643a387fa170c21a84150af246ac56088990f661fe43a993dd08921bcc0a9839b07464ee458245a79526169c59885e10eb22a4c57b8403087250ac58284130d89178654985a7166217762098590823f4f7408f88fe8bb716b43d288871012214a2d3d4c915aa033459145938b3e10e41548e39295916463ac83c12375013e1e0804e8af30aa4a8a9197160a02dc59183df16220efc02743df8b5610d41ef8e3d2cc502c620d82111daa0aa47149197027e0f0c1b1835d07c20c9c1948623252a02c4076411f81261b4c033919d239a2244086811f0eee058c4c991810f4115d63d988991c9e4f7437981530055117e3ac879088bb21343bc862c83e71c742534093812607cc2d0845f08ba16eca53900c8a871c5c8c145138e3e112227ac6cb18ad0636209818c846f1384aa241f383e628e411b85c30b7e25845398fbf0a26239211bc1f31472024c2148237073613d41a587f7112a15e4a1e94230b4e1bcc37d8a7314da530450b44f5846e0e6c0f98a390a86024a11bc1f31472024c11b8987075e13d42a1c5430fee0d2a2a1c96103e628e421480930366117c22e88950fde50f4a1185a70de61bec5398a6d29b2285a27ac1f3147208dc4c383af01260ff421482950696054c3fb88950af250f4a1185a70de629cca5f8a6c846f08dc4f188e503e613d211bc237142e07cc51c809307fa10f411d88e5014e280c2a183ab12c24b1ca9a868d21e9150e11d81f31472024c1fe8681066a0c942c9423783e628e404983a50df608dca1e41f391ca024c0f985ab14c107ce22e845f012606cc0f987ef0f4a029c501820b14c107ce2e181f28a630c841d0955289eb0c3451c41f383d625820a6c7170e79024e0f9809309ea2582049c1f3029a170c0498a7b0bb628e42c88542812707cc298892f029a5124527855d0ac629cc5368ebf0282024a298c1f30a62179c53945318bc207cc2ba8961086a177453d892f0a62056c0f68a171472089c3878a028bcf07cc2f085dd14f624bc0a6855109c205043788ebf0606179636f92fa8bc307cc0a68a6d0ac6293a2eec7370eb6176e0f981ed125d15e60da845f08ba15e22e6c0b7022e0c0a2bac1f309eb079c49744f1813e26bc04e801e83e707cc0a68565122d07ce0f984f1029a07cc2dd81e70aea06d427a858b908622c2135c41f060609ac09e801e8b03061c181445b8c3a186c2284459891e2eca0f9c1f3029a11642b28a5288b305342b28141060602dc52185bb08b211742ce84bb0fb217421e8c5bd0b3e17420f9c1e7029a156c0f9895b07a207b451943d1836a116c46e41f3829a15440f681e703e60f442c085611455160622d81b50aeb15844ac445b87fe10a42dd859f08be17842ee85e508ba1fbc3ef8841110e226418684f70e7e1d54189869310c64bda1e8c56111b107ce33e86cb09c207cc4a685c507a107ce2cf81f30aa90f462dd859f08be11740da84350fbe22643d98e5c83e716ec2cf845f08ba221c44887ef0fea06d427b8954829b0f442ba814d0b3e16ec2e7884d0ef2127c0f943cd8d9618ba0a6c14d0aea0f440f9c1ed03ce25342c0859d144905362ba83d108b6079c0f9814d12b616042ce8a5c829b17342b3814d12ce16042ce8a64829b17342dd814d0b160f342ce89550b760f342ce84e113ee0fe4a6f95450fed17364ac84f10b01162e2c585810b3a13c40a683ab13ed162e4ac814d075625120f9c5bb08b2117c2cd81f30b1618522bac3d108b615d22d2c48f26a515d653985750b4a0eac0f68a388b4b280c05388e48aeb079c4b085c303da28e42d28a7b0aea29822d2c1ed147216940f389610b9a1fdc2e18895287a1bec50b85d78de653020a6c4e10b621b8c9e4814d27823c5a2e6d4df02ca0fec5019035136d169647281ed1472029c50183f903ce25842e181b508be1174a6f87f709e21fba2cac3030b664f5422845898846)))) (q (q (ReplayFast.packedGroup 6 0x30a447f93dd2996517c72780df02a634b434686f306a2538415494368bc3034400f427781f20bf20bcc16306ce003a08cc5a10b3a2eea04dc13b04ee026c08c8d051bc207b45e485a1292e07ac8078c48823309dc04d813b02320aa421c8de10b7607b40f58bc918921684b2441199bc235340f58c49046645e44208640816305e4316409b84ee04ec6df83131a0a0c346a682a9062a32c40588da3135e0ef46f5823b2a2a087404d8c48816309dc6df8de10b7604ec18a8cb1061a35341898d0501622f242d083fd0ba2210c3d388131bb102c60f38c491bb202c42368d83109a0fe408c45dba73207ba2bcc6fb1b1914462f5864e87a30f44648830d18d90f4618a830b1a590af65d4830d170509de09d82bd07a209dc68181ed178e029ca5a8d8084ef04ec15e83d10a2207b413b45118a22340c1838d4a8a2307b42ed81eb0a2215e22edcb71060e2e0a1e8c2bd02760f442ed8bc70bc217a46a545e183d6311ca6580a70f6636048be919c8bb70f4415e840f0bb6013c0f585bb0c05176e1e882bd027607ac2f885e10c660c2c2ed46338a222d722f0c5e1180117c61e281eb081e17c42888b830c6603947aa82110de62e7421b8325264a4f622f8cb470c8a30ea2edcb830a2316f42cf900f132604149d144f78c320c2c37d8c8487a307b415ec64d03de193409d83d1057a1a7427b83ff06260c545f88d0318b616f428883df19b913de16f8dbd145e33a461485bb0bdd0af61e8864d02760af418a84f7195e311c34e95131b42170c1ef44f782760af41e8864d05520c5427b85bb0852167c34e95130eb617c42ed85d10b3e106c420884322f245f40ee95b92a86037c31c867505f6052c76a8e810d69176e20d82a9027e3b5c1e182111c52465c001835c89ef10a41ff8bdd194613dc420884d1c721de421e8449277a321215ec3d1027636f415e8db087a304ec2f5864f0c9a04ec1e8830d062a352c6008c6d0b3e16f42e88843109a45f43bc95b90a9a1b2c1cd91490bb50f46326813b1b7a34b4614823322f221046de83d11851193609d81e70c9a4e6432f831316e2340c3228cf88cbf33a45d480cd1b61193e660830d19d11936326830d1706352c3228d3e8c9b36f45d48db10c8b3e848e284f68c87100c0e4464188da376231fd51317b918e636986d11af513c633184f1296517c61ef8c1c80130d9c00445e983d62f1ca648c4684ef167c21c82df03d616ec2e8884110861e9c8be85e9081a0f042f88eed1c9609dc5f845f1968e2dc449285ee8bd3167c2f48eed0be1180e2cf85e90bce17422f4c59f168e579c2f442bd857a33a431a80cd0b7a180a15ec59f273230a42de85d11082210c44a87a722fa3e848da8ba91aca06dc20d93ef057918d62cf85d12386511a319c59f17062d1c3198b908a8710cc2cf80e50a8608ca319c7b1046502b63d380ac8c631bec66e461f82264b24a4b428185024c1a2a1cf550f6653f48be85428c37102417046198df6475a309d2b11f41183e30780c501862dc2307ccf901822eea306c5bd0ef608ca301cc2903ce2ea2300c73323f917fe1089172890f045400f40938126121a242c0930909078604981e08bf3024c8b6400f8126003a2fbc0930fe117ce0498760857b0af46c644fb89f636622f8d1b519a117be0498409086a167c2e8920d1082210c44a917d1c9e137c39f86b90c72183c33b885088e711cc08295948bd70c4cad845e9a36a2e422f3d1ab108517861858bdc8bb746d468945a78df630722bccbf1060e300228ec89526e511de04a851c874716cc3e443439cb2048c1908205073e0d0a09dc13b0b762cba09dc13b165d078e3b891b48277078c09d81e715550b869fe91c328a5078e17081e315261d6458883a32bc217421d1c42907fa04ec5558841109a22543bc93ed287a11240b28b050de60e6c1f98af685c3078c1d1875a83c711dc0f18b31083a04ec55581b90d0e0e141708ae7055211040eb919f03e218ac028925b0d820cfe04182fc86731e9c421945285c310cc0f18b3108ee062c2d78b290d0e578454985d11082210c44a87a70ea652ec57b86fb160a117c5889663061202dc99d8ac083c72a4c23b95e107462c442e881e31086213457387a722fa1de48d58d9923060d2c20a833f15ed078e2148a93081606ccaf081e30ba20c24170884110862b043f687a722fa19ac1088d9923060ce457b447787462c4456a95e1152610a45918e551cb21e943d38895108650f438f85ce874704ec0f58aaa872f1fdc420888708920e5c39295b883fb0f040fe439d886a06d48bc88951f9a1fb20fec40d064a392c2ba413b82762b9c20887a503fa2b541828b11164639641ce41fd83fa2bdc09d8ae708221fdc1d1816516210e8e0fe8af702762b9c20887a507462cc434387590f9251242d78a9329762ca21d1c1fd15ee04ec5738411110e46741ce41fd82762b9c20888410b8607f456a8305162211dc59887c3074511de2ed839c83fb04ec57384111082170c0fe903507472cbca298b2883fb07f4598439d83da2a4a0fec13b15ce104444387f7086a07f45498b230b5207b458883ff06121124aa1855515820e6c91e41fd882a04ec5738411110e1e944c98d9910a6460c05b81170cea1b2c16c933b07d22b041b0830907822c4209dc47707462bdc09d8ad5080207f40f68b11061e) (q (ReplayFast.packedGroup 6 0xd3421a85bb1b52173ca7e95d52ad614cc42080df01ca054c379868d22f2225429e93ed26a6346419283b7092a009c334453d838a121c2d2434d83ce309445888431056207c420889503ce309c09f841b036e18c49f68c1502ee0c941db829126ee009c36581b1231e2fec55886f30b8a1a2c1ca857d0cd2153a0f9c34d044217c4327875b116204fc20d88411086211c426857722f222548be881b0ef2074c2ea823311fe393c2be857b02a6037c379853d0cbe397c2a78d491a8606a40d584831a764cf423581f28c9f0d34110813f060622c42bbc0cf038a034400f85e90aee21022f8c34d044222c40e28487108245e444a85d511fe393ca2f815301be1bcc34685a586a24d4c986825a8aef45e444a88ff1c9e517c06f86f30d1a16921a6c34d0441121e1548486869b079c2bb884d0ef217c41a6849f061a30121a6c841112a578c37981c50552180c1a68487a32e121c714866a8c0705dc1a845f183ce15dc42088952bc61bcc166c1c5027e0c0c06780d10bd2007c247854b03520b322bbc46d2ada38c2243c3c304220274a3d434d9082225418a96448443052c1a682210b3a166c6b9957302ca0c343fb8d3d112a1a04a58434d829617c411084870c060d342b08577291a1b2c072864d18d6345a1a6c34d1a2115de21485bb0ac2514ca4686150a665754421884701be0394379868d02a6207c415881b1a1e4d4c24185771a19121e2f882210552180c24384290b76193c1ff83df072e0b8471c843d1aad193e6bf88b10ac22104a4f8e39087a3572301c4290b760fe41d5816500521ff42b085650fea11b46e14487841e106c0eb867300a207342f4830301a2083c34e868703ae19dc22893bb09ca1b0424884868be308840f3864f0c0617c2327c603181e1584327949f0d02301a301c4290b760fe41d5816500521ff42b087f50c0519c61fc951e8bd305d42f442218442052e75f814b0c7f50a433e4221ab821a4421a85bb1b52173ca7e956b0a66575442380df01ca1bcc346815310364d4c24182211ac635843208d0b1abe54542358c750cba129a110c5bb0d2236a42e7884322fa10d4a7e80e52ad6088469586fb236a362c3408dba84431a4421a8da92ad653f407285bb0b9e210caea81530de614cc34680df26a6123c2418847103620ac40f82210c7e1a54107826b039a034433846959a4e34a436a857788d612a427c81030aed18fe31f85eb1b6a36b4a8a846b0952023c64a45e1819e1782348c1e7083606dc34885671d7e16c40a0867d08d230940e980eb0b3a22c405b8843103e12ec25592e48d23079c60485bb0836309c318859b28a61b54110949f108630b460a881f105616cc0bb868117f62ac43798c250d17166c0f3868b033e308c0e9846b016e330a2bbc57709751a2e2e2854909b254ec6114681883606dc154843d0c0219de34381d708a218ac37646738d0e467a338c01f09ce04541f091d28cbf17142a88e5f0cbd19be19581f08cd7033c00f46678b8a2ecc2c688850cbf210445845ebaae634c468585eb1a55193e63583b91825193634384508c83358cb208d508c7f55cc31cd49f1b2118ce15482d28c63158461346198b36167461c460388da30e22f8c30d17ed17ae74891c31161133e54f84cf154117a60b5801e8bb71b542d3d3ed0df60e849fb40278836009a1f7c5a7013602a42098687070a17c427b83ef233e46ec7dd81d689ef10dc36243ef8bb6026c05487c90b5e0efc08c813b0bd60fbc09d85a70136176c2f883bf01521f242d7811908260f0422a842109ee17a4ab545f18bb6026c05487c90b5e169c34383bf0232104c09d94e72a560f8c21c82d5042217ac1f7c3ef1b2e35d42988dd087df0fbc45845eb968e2e0c5ce93cc8bd331042de85d1108245e411985611a89176e0f580a88b4f026c3ac80a88a2310c407283f18ac253f21f7c841108622543d3820b0bd10f46230941b06c50efe0f680a8857b112c1df915e81530af40f780a9027636f41868d4b27320f4215ec0a91b7a04ec04d81e7188e0af41e8c3131a050af62d9841f014e3604343874d02ca0c343fb8d4b112a075c8cf8e4f00a24eec37d95151b4102a61f8813b01520af408c860f07a211b442183130f4e598c5b842bd8276079c28882bd0b3a0f461898cf8857b1a74189831519f22fc462d846d2b2a210406f8895290a18c4af140a987e202a409d85db061a0af469f82299e8a471423640a9813604ec05481e701361a1c228813b07de08a418a869d01361074343919f019e11440eb862b00a20aa40f385bb0ba221048bc88952bc60f4471c85d504b60f840a985a72776124411f801f033204c435f81148bd34fb46ac45a783ae3f5416643d18c7e169a114c41d0d0e467c0eb80510b3a17a461d9035007e4eec6ba823f07f208a2054c41d061a0f4469f846d1082213444a87792bc6059430c8d13076e02a22f4c59b0b3a37421f8cdb10bd22ea404d8731027616ec2368505292221044218d6519d245e444a87a70832204c1f283c9022e4fb46c683b7064a0a449bb835d0db6066410881d91852532c24a82491a59076619283b707e2542c0b7843f03b2379a2f4c09b027636c42f48ce908da21048bc889503ce30a418388ff28be393c69680df0d1a1bec6c69485062232422f4c41f0d0e1144236884122f222549f68d8d03ce) (ReplayFast.packedGroup 6 0x66c0d3848b07a213f4aec83530b0a151a17bc47b0c520bda245c68702e24a0435d854b09ca58bc24686e103310bb60f982ed03dd02662e284e10a8a123404c819885db002417684838886138420a81470ace05c494085010ca61c2c9a28329182e0d92176c1f305da07ba239c57128a50bb69cc82ed001211cc24184439bfe0654221448387fa0c342d084831026471445844839f8e3472221c415064a10fc0c0946702720edc221447385da16843fe83e58fea22c2176c1f305da07ba1eccb3d04662de2176c1f31f7e58cc1768841112a00245d8830d293e578c5bc86f3064a10fc0c0915285db07cc5d885d283d315945db410b8ac200a2047c5a108e5022e2cf85a1175902262d0859b174d00260f981ef0012022427085c50ace05c494094170de6174c42084cb112a0374210965e811306e400680090b8a154404485af02e256ba044c55100124e6427081f32bfa4a0437985650d9d00260f9800903dd005e028925a8013002420e8687002e07ccad3817101122c3c5778a8b2cb652ea044d5a72c6638c4426877902ca38c4426877910861e9c30a86f3150e18b42fe966309520e6c05b843f289a0e4a00bc0092732107434381f32c6617140458da90ba6210442188950f4e20ac0448171002e0bb45d38b7b17462e949f686d5156211ac5cb84f90de610fc26c81ab0352153c1c98395091a19a419686a0802f05c46d485d3108e1e54b198d5f0c8235846858b8b087e37fc0618ab10356037c07d810b0de60e4c04783e90656005c63a40899b52174c4238795108620ac3d39633011207a4176c20b15c2048c6d741e99b5258cc5d38b7b17462e9436a8ab108d613e437984d9250102266d48d5f0c8235845c58dff0302030c1f280df0216045c044808f035e0ef463a408ba73207cc04585d310861e9c1dc81e91e8a0c3468741e9861a2dda045d6330aca16ec2e888430f4e0c34699965104163432004c1f303de07ccb1980090c0a1fe442185bb0d4e1b142e74009a7321d6c0dc86eb03e616d4b198521001a00241668da90e3a456c2f5819f0352428c558817109fe429480d914721720dc404592f12536122a004c00d27321d6c0dc86eb03e616d4b1985c505da174c421884d22fa1de4004817103d210fc6ff81ab01f6131437f85970a6a0e4c1ca83d907d21c5455986af002d07a6214848313aa2e642aa400985da075429081e906d210fc6ff818109a642cc004881489a742cca7d84cb22ae450431d8f7485db58cc2b2918d0d9e46dc348851283d31bacb1982ed0aca456c39685d30de6210c426817122fa1de42a58483239e07a4269473398723034a868c3e8e5b58cc2e98843108a21348be87730ef2120c4ea94150aab2e543168d5c8907120c5e2862d1b3d0bb66a9918d230a11243fc87a722fa1c7ca07855481df10cc38e920d0abe55ac379854b091e132c84280ef05da43ba391c723153d1c9653f8723846e4782390cdaf1b7619145d3471f9b8e2edc1058d708e3b369c5d186451b591a462dd95f10a3356a43fe44af8b5e12bc258803f00f61462302c7a722fa18143488a97165a52ec57d47178daa2a1a389ca8d163252ec5784709951652ec57746ff83764c42378c5bb0ba2210472f86ef9682302c2828c2e8d9f16ec8db8df28d9b29fc54f8aa92a1a2aba364c19f06051a8e2138b988d2349042aa46818836007c2f0813d03a519763598f2a8b0316f4424416b82ea05ac2f085808907120c2aa44ffa23e06ac8ad4483a36a0ffc3688fc71aad0b3693f8d690da2358a0f9c14b03e6569c16643678ac22c0a166c1f32b02120c1b38e31109a1de40f382cd09fe12a434086912b0238c44268779108205942088a9e89ff1bec30a42cd890607ccac086150de60b341b344a982ca2bb2241c1f30906129e2b28b0a890707cc24181e7154610d4586859d293e55ac2eb8afc890707cc0f38aa3086a1a8c5778b0f161a167446285bb06ce19343658561293e514ca7e95d50a6655ac57e8843108e037c03381530d1a1bcc340882b10362b7c9a980e709062c2c23584ff094e12a409280930cba4cb2351c1f303ce2a8c21a8b0f161a16741b3864d0db61b842b094fd2baa55ac29980df02a61bcc346846303311a8616481988d2f10a44209249109918fe5548e91153d18165878b151d222bba1b3c14b06cd113e31f8ebe86cf1a8c3ad81f32bf206fc29095a703ce16ec35085cf1082210c4269179112a45f43bc86971c9e517c9ee86f30d1a054c03386b90d924904375915b033e06a40d590a52036447c0868033089e1e841b387990f06049c1d686048d930edc1a88325072a009c33493528d8b158424f8b0e8d7715f49db46b9a93e2bf424f8b088d4f3f2459646a381be07ccafc814b2b4e079c350c5bb0b9e2104421917922fa23fc34bcaa9154627545574695886a18545514399864a0e62348c16515b51a2e2cf859b16590a0614082688cef4564aad84e50a9d19aeae0949f1a31197ea4f8c628c9f13948d4449d893a20a2243c2a9090d17c602483028b4b139436445778de6185229ec0d104260b5a243c41b272108862c28bb283e7088409f841b03e616640e9853d090e570229ec13f09c2159c7e9448783e616742cd8487061a34f2243c22103e6071424391f283e7088409f81f3069b13842b385b11fa63c5a0f9c22103e6))) (q (ReplayFast.packedGroup 6 0x21cc8ed85f50d0e1ba438a4097801207b40f5801d2a560f8c2078073059e38aa03cd0110212414a039c00903da0074a9583e707c60f841e285c5081e13dc03e8073031e066c0d4809d013e519c11084a9003e1234a2e80ef03324bec2728549268a0e1428d850080e700240f6801d2a56103c27b807d020a006c03c8fb100e501e62e2963524d6135c04b8193260901ce00483c503da007408282c90b8a07aca95842107ce103c27b93d3053e087432d866101aa066425884e50b2e166403c83850f9611dc36588b11082210c42291790f4e1dcc03985490aa21ca439780bb0c1a57541b883d91a3e52ec68440bb820a02dc05d864306aa2fda039c19300e6120a03cc0b7001207b40f5801d2a560f9c20784f70a02159c03c437d8de63492137c26904de0df223bc38503fe538a233c48d0cc90fd6266901680fb1aa4004840f003a13dc2e2807d0992063c0d4854b0c9e151a03ec3f5049e00240f5801d081e132423284551e56108403e868d241911960d581910a96193c5d943f58b8a007400483c50d3212f410a814509ca0fd40c781a90992151a1fac69903da0b4c8ed801b0d4a0fd2225c807081e3c6c22a426f889609ba1fac40f05b20f8ca954395886e18021b6d1cb0e8e16bca4d42d3878a0a7a161c24705860ad41fa401d801200740f682d306631ac400b42d380124ecc00e40b3849202ca00bc2a9081e005a161c32d049211da0ffc7310b5e4b9208ac3e9022a01b203ec59d03f62f6200ec0090eb207fc004801d0202103c22982c30d6207aca2581f300fa1972111c5ed235d07fe00e81ff0352063c35886ab04423a7caec82d683e716ec28181f283ff171400e800908a61d6416186ab04461974334824f0b0a37fc2c785510ba621044219179112a45f40bb854f0de607fc72785fc8447140c0f585bb03e71744421917d03e651ac638860d17c107ce630860d17a104060f593f081771bec1ec4097a4d6476c328935280d30b8c1b687d500d101e6afe851300e71594378401d89f20024207844d012e01e403981eb031e06a400e924324de003405d919705a60a142aa82f7044502ce383839480f3025c004844d09f2103c05984e103da07ac2b382c9058601e40bb862680f30074009856709c20034167847f0176088c0c393cb00f2146a059c0970012113427c840f03da07ac16780bb059202cc0bb833109aa0a7c90e944b0486119a059c009081e13e4226809703da07ac16780bb0eb20b0c37585b505921714009800d098a07cc2a880b309aa1ab433082d903320fa42d286f308ca58cc4588513108645f42f540b38b8a040490e80b2898b17a49e580b381661312233c60101290cc6356866109860b620f9c2c9003a0b0c11181f305ee198426a921c844717142a4845906623d2204bc605012e002427c863b0ace103c0c784e1089a07b404f819b08ce15ec1114467813e4a9c3828707012a119c14292608c77181404b84f90ace099e270809f013a063c0cd84a901de11fc28b851b04ce1aec329934480f303ac8af407580ea01e4a0b4605812e13e430282c902ee13842b386278b8a2ecc2a4848d0e0a0662302c09709f21acc355829f239e159c2c745fd980a51ac5fb41ff846656f455840978012113427c840f012e07b40bb81ff013e1ac493082850aa9130e1f482ad07261c1401241ff8eb21acc16482c30dd60a7c121819909ca07fa04bc009089a13e420781ed0bfa02740c781a9001a12a43ac86b30d5603bc43582990b6a025c11085c5091a130c0f985968bfb00240f6963303d613e43ac86b30d560b0c458829f1082210c8e7858f112a45f42a881930a264d4c37985eb9c9e10ec06187328b1f171426b8585260a49a42a345138ba6210442191790f4e144a1e8c21107a115de2bb87a70e3d15de8be87a713262e32289c513293e190c1ec4555872a1c1c233c0ef071e0cb40cc417d82fa119a0ffc70503fd14d60f694f88a27527c5c489931ab914062da80d524b24ce200bd1bd002e0b52140d4d105b109b61678013284109a613482811ff609b487144fd8cd23caa26ac07d00e60a7a144c4d5051113e6229800889a72d5c64b8645193d131617b85968953473c935854a86ab10cc1aa424fa39e518ca13824f28da4b421aac355241904160828fd902124082241d011020e4212082c107020a3f3a221d01104ca43ba1c4c2631fd90d4e16c862705a50bde2c786c707e90bb62cf859d1a8507ce27286c724a600920c5c17d00da0e22077c6632a6502e62d0855f100100260f981ef0012120c0f981ef05da02e4587856103e657840048443293e2bf205cc1f3017207cc0f7835303e6002422196330b8a0bb40b882f701de0e140c584c50db615f4379870b0c8e1b3c2468bb303521272077c2f71b5200340b881c5037258cc2da871d0cd610cc5588721241a1bcc34680ef035206ac851849d26a61abc18c80a281df551c077435383e602e400481f3004607bc0d4844306a5032e2d780ca876b105410883b525c5122e0d4802285db07cc0f782ed09060022176c1f303de05c42e382ed2bc2002424585510352110c01184292ad61bcc25484c585e60e140c586db0afa55540cc44a98ba621343bc95e10d71122e0f982ed2bc2569c2e9884d0ef215dc0f9800903de110caf0848b0d710d4e0b885c7082a1acc35580230eb6) (q (ReplayFast.packedGroup 6 0x99c1c291bb0b06005c22594f3286e0d2415e4483aa36059223bc5ab2cc5119e9ee88ff1c9e043407486fb02f102c637d80b088cb10743a693c9286d114e9659436889b0aa421e866e85b74e0c2f182da83c304340f044438da60eac12e4411a2fa14ea1f7cb01018233621f3ccfd290e2c9a1eec2af003d0e0611f838087b70f24409427184e243521ecc6cb1dc50e5e15782b287131b2cadc437f87d20f6c1b0437d959a39645454371a88e2c221acd447152d0d5e6608e5917050d5672093e117f10d4e7208b3c86631be4558414d87fe10a42dd8c6b093e0e5c3fc889522fa0534af1432f96020c4c66c42f787f60fe466642c7858e3f1a08fd19d110e45e408f42e98ebe174a168d1c327f90b3e26c87ee859318943148c8c858b1a6c709429d84760a72161c89522f24f7412d81531c490ace21e924c853f08ec9878dea80eb000403a42958b3a478209bc13727d902762ce809c851f0314b054289854247b424e4041830205f409c403f8e6209bc25885af036e0354246848f007e0102140c89522f2171444293dd1c9e163424c42738832147a137c1b72a81009e1e18026848b154c122426d87d2149a10fc33b043d099e20e867284cb00241f74085887a0212131c42b05d109761fe82c4849f109c14a422b8c7a17e202fc62300bd00d62508034843f09742ef41f3a06a2e3a0c5c41d0d0e1d320c1c3fb005104060048ad081df167c1ff8028817716841fe80288173106402e8748815b16842ce8b7e808301042ca400f8f36003a04ec635288e19ec2b984be813312cc159409783060c0a02ac22b00aa0144181403b808e17c2009c5c503fe5012006cfa900b90026004840f001a10e401d8455009e537427b81ab032210e4154840f00260bdc21c82a908b22ecc144941880eb0aa41614049812a005c9d9403b8012003434e926703da0cc201bc0971551004e01d93cf07b900360098009001a07b4af08567081e012403a83c1028e115401b8421043e0df404c40758012103c02484f7015901262e28009001a159c04e80b90782008c03a8049014102e604e8013001207ac2dd800d03da57842b384e1081e02b421b83bb02ee530422c862717661c9439182570d0a0e3c1f4828105b20b5405b95d90c863cac3d28237153102b6009800903d616ec00687cb03da57842b391e1046e133c557409d8012003404e83c50ace13840bb86270d0a085405d82c8813b00342b384e1013a17148e781011765027600483c5001a159c13386b305a501f68be80ac801b0024207800d00fa0f0422a81ed07c602e4343838505e621f42ff86db028a027205cc009081e003403e83c108aa10841f181ed002607ac27b82652b4e57ac299956b2baa53f434686f302a6037c05c81f326a6093c247821d13b2028205cc009081e003403e83c108aa0f8c0c586af0bfd01f60098009081e003427b807d0f920e14a7180ef07c602e4a8e40ef88aa06ac0c886ba8173103c27b83a30d0e0db42dd8265078a54ac16083e32b4e084c16c85cf24b6006c42191db0f4e0d543898ae515b602e4542407d802600240f585bb081e003427b82652b4e173c4208843112a45f41378e4f0df603ba034c26300d10036359826d0336063c004840f08a600340c5844d0eb2171403e8383064a19a433b407d8012004c3ac868b03d6569c136818f035207b42078453001a062c0f9807d04e657acaec86668507102c170426d804600320c5ced9042221ac0cd835d064a01f2006c6b3002600243ac868b03da07ac36684350506569cab586f324821bac229826d0352003427e81f2801b0024009875903d607b436695a70dd6114c920868b086a55ac379826d03520034a8482c9053e00243ac81ed03d6004c366844d08a6103c141848f239e195c4d4818b098618040cc4283886a002400987590d16569caea85332ad653f40a9878a8093012c024426f8c7e2aba136ce73229d0126024846113b109960f695e0843b087487182651ff5087613d838883e72b1455f8a991502102c2de82e0815b507c0564101a39e584a077c41115b9035639a90548177103c16a82d7055614d204bca9f297629fa03ec0770352063c254407384fe09c486b401d9c3e0aa4141823d0c663b542f0832f0129004e039801300fa00249e9801d06fe10e4154840f009e13dc0d5819105ee0a245d9407d803a004c004837f081e499c147807309ee4c3423240738012004c00e840f29b9004e00481eb00e607b400e807d059e004c04b840f0d0e0e1416c82d707c60d5c22a409780fa00240f5801d00e6171408081ed059e132c20784f7049e025c05d83c108aa09a41f18e2a817700240f695fd00e617140f5807d0202103c00e84f7049e09b41f193cb08aa06ac22194170ac215943338c30812f07b40f584d303e615941e0807908aa064c0cf856707c219da03ec07d0b8a00240f5840f003a13dc039824f013a025c0c781a9034e088422a95d91d3e0d6204ec7c9070a17649f4861d08cd025e08280b703da103c27b93d3012e02741e0826f08aa0b441f086652c0219248bb409dabfa144c2b285770b15025eafe84d306aa159432f4073801207b40f5801d2a5610841f1840f00e60b3c16c8097031e06a434395fd09960df42a540978012103c0f681eb003a54ac1f18073059e0d4c16c9197078a13dc04b829f09aa) (ReplayFast.packedGroup 6 0x1f418981ed1a1504862d084270b7a210442191790f4e17540ee916f0242598a03ec139048205a403e859f050e0c8e13282ed81a62c6a143c139048205a403e81ed050e2d8c176856519750bb62058ac70b7a167c2e788430f4e204c65e428780fa16f414380cd29222b8a143c1ed00fa16f431a8b7e80fb0f04206859f00fa07b459c80cd17f901f65f182651636210c0f6807d167105a6120859f029a05a42b28d2682d3273409c8241050e16f42cf85cf10861e9c8be816916f6102c8c193fb0d9634ac176841518ae346421695d503c253f2176ccb9019a34a20b4c2870b7a1cdc2cf85cf108645f4420889522f205a417686cb09be134c65c42ed882e19f462b95bb013505a639b81691a56099425a8d28850f167c0a68bfa83c3019c0f081c6848304e4120828705da118c21a8aeb0b7a07b45c385a1292a0ed41328cc485db16f40f682ed0f86156c2b0826517022b94a488cbe85db07b43e183230b7a173c42187a710822254176835709a72f341324357979a0d5a176c3230b7a173c42187a7108245e42908009086a527cab588ff27ba1bcc033815300562de468f89c5068e32da143cc05050e0bb460085b903da2ce42d083c116362104421889510621e9c1da835508420f2411381c717fe045c297862f02a61b6c015923520c10bb60f68b39153a00242e48be28483090417684638aca34ea176c4fd019615942b08d34850f30142ad85611802032c5ff42418272090414384631a62353421382ed0769003e01c800e88c7118c2ce856d015214b4ac782271a39118e23184270a250d5e1ab8d3e88c734b415d88411636167469442bb912a2f32143cbfb180210a41da859d17f9090609c8545048234c400484d28483032c14382410646002423182ba864716842cd8b808577109c2de81b50b9e5234aea88411086213403388950f4e0c8c26c808f07fa598c56382bb0fe5136626c8a848483109c0658419038a04fc2d983030012118c2a48325076e0a4476d92ad0db602642cd8ae5062632fa04cc5bd0b9e14cc420868d092a0904121801f00e202640cb4549996e0c4c56e4463ab1e527a143c0cb0b7a34ac2cd9453086a527cab5853329fa57544208d190de61a340a983b7092a0a1c2318b7a868f101c26380bd038e00e41a3446380122b7ca4a8cb8850f0edc9ec832501be106409f83031d7600249c386db0636118c006828700e21ad22a2cbfb153a0024abf43db87fe0b820b4cbfb0b7a34ac698955d05c104e609c816903d616ec56f8d290b3a151400480a90ab6172c4208843112a1e9c0f3942307b62dea2a2c5bb15be32e4a4891d482731524004813902d207ac6b2843303ce15122a4c13902d215240f58aee8a9307ac09c8169060e33222a2c3cf171514ee5ca949519a90f464138147082a0f0c1e8451f9086091227cc2192bfd0fce37c8578827305a40f5813909f216841f94513876a02a21f9c433094e55aca4f86f30c2e2bf209cc4f9086604e41e78264876b156c1da4139886613e409c80a9079f1be42d083ce827313e421985a1038a05c481e83c30a3e10fca8583f302720654379809f0a2655aa29ac5a1293d149e66b85612929147e2dd85a12922349437d8cd68a3b154ca4a44f983d6079c54585bb174a1674ae4800909f22ea2289c5512b9914062dd82e089f3156ca4e93e08663156c1984137874a04da0d1c55b0ac22f020b4c169034608a656d8313196a09942ad86f90c2a167468741a382d208a40d1844503ce578427c8319015113e60f38a852bc216ec21480cb02e22b942b086150176527c379839b0a162b720d1c22902d2068c575422982d208a413281e7015a0c62114c1e7088a57241898229197905a6186816903ce57841828ac904ca0c662ad880483b3167c2d08b948347167c0a64169861a05a42808445001213e439881e70d0e076405485b92bc2106421281a307fa0c24014839b0632498410895648347079caf08445151213e40d1450183ce57842228305207a0f0c27c8615293e1bcc1f98aca89f313e427ec55b015113e606595a6876b1be4ab541d9876a076226dc31316dd05a60f3830d02d257840a64169884a2a5ca6282650b72156c05d839b02d113661898b6289ab39045b344d395d60c4c6624169abc2099421281692ad6156458f41698de61c0c1f98b08802b05a4a7b4011802a00440c242bf833a06aca9482be899f35f488f44c98d121b7c228438f87c60fa41de838e898b16bc36c818a88cb16bc232401981060062191c10f086a170c5e6875302c61bd419187a0897f159c11b429f886a45e444a88ff27ba037c0a9948526820a7a25ecc7d0642321a1bcc6f30c050486086812109090d1e08d8178825b0eac096429f887a0a7a02ac41f0b66514402a42ff85fe0aac09942c38df24fdc9f04203836a22543f68e4f0dea080a0e5c51d0585050e20181cb0daa0d1a099c1330286007a18fc31f06f1003620c83e107c60d843a1800c89670de41e5824e8953136c2ab8208825b0ebc63e400f801e04b20fcc1f703f21fb224fc4cb0a89126e1d0954a89331b4c202849a88cf11ac824444b895612ea167c5c3036a0b3c72f40198b86109c37d83a51eaa50f406f889b113e0bec3f38779045a00641bb4349a7c2119a173c3af2b310af61738756802f0aa421c840f0e620e8c3ac87c90d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c341f0875b034205b40398031069e03da0d0d1df093905ce003819f01fe05cc8b386650bea568c34d864b22b20dfc1f082f882e71d6c00380ff033e1a7435a85fb044a0b748ac416d8b76320c64f83df1915059e21e832506a20dec93a824905224e1c9bb86bd000204de15a80f081ff105c8fb406b8a1a0f7202dc5091629001e0f390c7000d00c67fd827f222d001e0188e3501b21a7c0b981672666063c02d86290786085c23086cb03263efc07f825906d607ac22081d505be001c36e833e80630dacafe80d903d638d47df93331f161a7c0c9818f015205cc2dc803106c6124c1c085270ba100c60f58fbf015216e43868e3502da3e2c99980ff06d61d6c06c844105be1b2c0358511026e1184180930d04aa192c1c08ca90ab200c209bc1eb1f7e1b2c0358511015216e471a816d1f1603fc1b5875b026e4c348788269070104de2c293e92bed01ae05484fd026e149c2e94031995201ac26691630a46450a003c0a90b721d6c27e81a1210a4044081800700610686af885cf10861e9c0d082ea8703140c1ce85d086d71cc420c8381064a05bc1db837b178649d4157824902660daa1c0c5790786106499991d907020fa41b5457983d63efc054855b1f7e07ac05485d3073a149cb3488268a4f210c3d38841112a16e42c78e410af20c54293458f90861e9c42088950fa60df22bccd9517363d146c545278a4e2e5a1cec84d0ef2210c3d38841112a0e742bc858e826f02a42ad813686fb0df4586458f98a631443168b4c8b1b1d24358874c8b170c4418a85838ac2339a09bc5d310861e9c4208895026e15e49f68ab6826f314c09b8c508af3525c1898b5487df030c1f7450f8a6655aca7e91a52ba9077e20586fb03be4a0c7aa87a503c113e65848ce1062232221ccc249073113be0a9860a89c72cf40428b3484fb4fb460d84e317cd09ee32a854a81ef09f413d90130e32405204bc0f701fa025a1eece6f0a1e0d8a1c6d3a110850b6e9c182db0bc60e34277406b9ff641e4884806b2089001e3c7800680e701cc705406b80d6446a138c27120210bf61ee94188343210c0d08358832f1ac4355819705620bf2097c3e909f204ba2bbd3c30541150e20385a1038d144637286dd0105068642187a7108222542d09487132639046704097812e068418d439d9c822ada1b5c4410372232c02e836086b345f427584df293e2d9a175c4fb052b264c2638ad88233056cb1b4113a7c6367a080c59b066102661328101013205a409c81ed027604642dd860d17e252445a341018132044c08041db8a8a527c670402196ce00845b74113827205a4089851103da002421885bd0b3a18341ac8ad91506102c14a9179112a07740ed8e4f06d60bac0a986f3073a150a1acc0090b3a171430684310b7a0d648bc889503b6393c0a986f3254e0ce21acc7a5110e39641ac433989f6033472c8339165915d65968021161114460048113078207b43ac87c301b210c42ce860d07ce1444abb95d51562527c0a986f30a8700ac56545118b7a032472c90450f4a1e9c9de88430aea514c58143e788622a442b095d51562527c0a986f300562a22114d4931cb1044e114800903da044c2dd83b1153619145fa43b1819a5244557422983da1d643e1800901b20ec42368841108622543d3960d1cb20a3c2dd84330ea6144c37986fb20a608a45f343b181b2167453f831d051e2ac4a4f90530de62cf4114c1930055044e53f8307166d04060b483b108620264004810103da57f411484ed0a22044c59388d1050e159458b41138b7a044c3d987a70a860f9a288c60d151d08a608081ed2bfa16f4288860d164e102c2a44101886216f40f687c32c661444306810111a22c842b0945329fa5754a4f884301d208a2288d633151e14445dc45578ac22cb227dca9709f62a422a7c56519e113ee30d8a8280df102403743b1813204e41d842d1966e2d142dd840905a248521d8c009154e2fb42dd81ed29222d0a1a6c40909be0b843658b4509f6306a087c50115510266054810f013205a409c854f03de04fc132834d0b3a18341d883052aed153e04c854f02d115562b085651b85153e18683050201152659382e11641026604c80cb2b5a043c0b484d90a9218342a74553846e21022a7c00915162c540668acc8a9315245d2428788160a1a2a4c5bd00122c3430f8ce489b3051c1a6409982d2043c04c95c109b209942de860d161e0ce41be4099ab82026430682650b7a1426566861b161d0266ae080991b7615840888b148133071400480990ac22c3c1838ce6813304fc18185b3082e10c4088949f15fa0c941db850906363b6c36d809889b357046d7856102222c32087c13909b101be15284310b7a06d42e795d5293e55ac299806f10821bdc37a868f0cf21fb42fb810f0ecd0ec621883b08a8b1584680452f8b3e16845a545138ac22fba26cc0092ab1134e2d0859b168912d62cf859b1889118e2b08ba6850f16f4aea94fd0b9e0a1c421435780a6035c057826e850f1e9c0f041218b7a0484a2940bb884e16842de856128a6523405d95d51086019c1d282298f4e0d1a0b4c07d02722fdc56d8169196a09941148d0b03da2ddc2d082ec845301f411442418b3a0ed20b4c07d02722fdc2de816916ee1684a4b87a50f4e22544218b1b1a264fb472794531a121bcca608d1082d3) (q (ReplayFast.packedGroup 6 0x13aa0d0cb750a6a33820afc5bd028e0f042cf85cf108645f40af818589be1b2c0d490c082bf16f42cf85cf1086051c20683c126d60c941f4843902be10b4a7e80df1ed1057e3d38b6707de264a07cc0070a5e001402181470022012c20683c126d60c9407c85bb02335254b1840f9800e14bc0028043028e0044025840d07824dac045c3252c2d012e045931d0b7a05cc0258635292a2e92025c5bd0b9e210c3d38b691f423392021c011000a04640af81ed2c7618e402185bd0b3e173c421917d108222548bc80050232057c008818509be1b2c0d081c5034e057c09f841726d651fc1bf83e1009603e47b441a1877e3bcc0174185a85a335a0afc13f082e0c941db936a8233010c2de80112be2173c420815f02e60f0421c8185292a0464af884ea830b004402185bd02be05cc00283c1081a4dd40af95f1064a076a0c1c08126d505ce5d6949519d9057e02185bd2be2173c421917d0022001407b815f078210349ba95f1085a53f406f836908720fa47b4415f88720f0420685bd2be2173c421917d1082057ca4a84df0d96059c192862f06be000404041678da22e6a0afc11302330c94855411399b64fec5b340f780e6525426f86d1174d01ce67393fb16d1010e0088007008603dc2dd807281ef07b46164073800e07b4613861b17d1010e00280110086026c003931d081a0f0421c81a9031e066c9b583e9064a0ca44cc8f6901ee0be48d4927c8087001c25a85b90b9e210442188950f4e45f40218c45169638fc5fa40438b72001c25a8043081a0f040c7819b1c82059c1a68be68087309c9fd8b3e80230014039813f002215440238043002255dc187921080073c5c0d481a70636430437280028087010c008855100e604fc0028047834e43043728f170636000e02380028087010c2de83150626317c1ed8c588023010c039813f082e001400881fb0352069c22283af0eb6444a008c011291a0e6c06f936b07c20fa41928f6880e71114030c00703dd010e222807280470a3cae88bec802316f42e7884d0ef2057c2a695c2800b00441e080050086032c0118da90046001402180cb00c205cc065831500c3158462c8313157d008e00883c1076e06ac00280430232032c03080232b82527a011cd8b15fa166c21a94fd0046044a030c011076e06ac00280430232032c1cd842900c2060c18a830f2c822b4a0c1c5bd03f6173c0e5884080c301842de81fb0306314208cc011078201ce003931c808700441e08007000a06440d583b7073602a438681850ab64c740218073023200be6c5859b07e600ba0c2c023104d03be216815b0a5a15b4aea407380c2109c2dc815b2baa093c2cd83fb062a2b4a030c315061e2b2a021c04319020ae464740438b7207ec21395d50052056c021400580220f0400381ef033a06ac0778f170b6200142ad809b09c23f4a002c33300220f0400381ef01de13b43ad8073037e06740c881ab076e0b7c80890a12166018400287970ffe4c740c28ebf1cde09c20c2c70d013645740ad852b22824c3411c90ee81df00441e0807301de36a42c58173861e55da093c6312b26144a077c00700220e6c19983c1076e03bc290875b03de06fc0ce81910356404485090b3021a00cc09387970f3e53d4ab9949e8227041c80840ef8136156c077931d0b3e166c089416d8ac2362a0afc5bd084e558c01440ff82b6093a077c5b9263a173c420884322f245f477980ef1b16364436b8cd681df109c07784f880e700441e0800703de06740c881ab076e0e6c0b9807301fe3c5c2ad809b029b3afc029844e81ff16ec0b680ff0626140c0a6854480e716ec0b68503037e0ccc80890a12166173c030810d00662104426812722f21de43cb80730f3e057ca7a842d020e53f20b9c01107821d6a07fc561191d01ce0398c811de62f52039d31d29be3bcc021c3fb18a10046021800701fe37ec0f7813f000e03fc0218dfb03de0044181831b0652008c7359449069e01c40d0825e806315845ed40118086001c07f8011027e37ec0f740118086001c07f8031035e054c03980110196008c8dd81ef025632841818e6b06361b8436d83e107d2020c17c930d1dfe320c25b8bd680230044039c73101fe0c941bd806b08be4ab413581ee8087010c03940f7a61a09ec12a40738062001c0f7813f035e1d6c07b807302ea05cc34e821d030a09520d0c64b03420fd47fd41a18342462486641a184ea133486b41738062001c0f7813f035e01cc89981731e2e410c2d88ebf07da014c2f480af25c905ce07b80070b7605b401881ef00e61d6c07f869d02e60fa416e83e10d3a0be40c2c64b044a1ad20b9c5c5027e3aec18d955b22b2041435f849e82db2adc55c83df158901ce018800703de04fc0d780f7002303fc008903107c20c9c03940f781ee010e00380ff008503de192837b087a001c07f8031226607bc09f8ebb0636410c0d7937703621b9c0e9955b02ee0acca8b85fb05e247fc3ad86b521e24fa2040c32506f601ac09940738022061481895a101024c0a035c1bd072d00c600380ff0062010e01191ba8063001c0f780310d920c6c19483e907c2070c0c9819f01fe059c2a8812b00465124341807115fe020c8f482f90c9601cc24e8ca1008500c600381ef0326067c07f816702e6410c136856700d60f84194803122ce199404193c48063) (ReplayFast.packedGroup 6 0x1401080310b7a000c2e7948d01be0034421917d0626001400883fb012e0dc4197400d878604fc0064031804200140188011000601840f680390126000a01cc5bd05be173c421917d0c72511c2de8a210bdd00c6001800503da0204ae081ed078604fc01c816d086a00c201cc1ed1b5210b41e1813f006353f406f800d858a02242d9869d001a065a010c021000a00e401880050006019c1df4031804200140188039807216f402585cf0ade210c0ed917d07fe1a5cabe4031800607b4010858300610086010859b0b3a33da010c003000a012c010948d01be0b14044848b010d02262d994490cfe02e2043c003027e012c01084272baa054c2de85cf108200141e18417035e22548bc83c3018e096c1f08285051a15da033c1ed27c615bc66b406183da58ea01cc59f0b363402018d63b086a09441bc956a8043000c00281ed19ce15bc2cd8250800700c40108007000617745f4842909a6144ca4f83b517ce02045f840218062012c0188003004216f42d085cf109a1de442187a7108245e419985dd011202cc21383fd291a17548b79663010e1174033810d007202941da806081670bb467440898b7a16842e7884d0ef2210c3d3884122f20ccc2ee85210102094421383fd291a17548b79663010e1174033810d00720294030402180622dbc2cd84352ad60ed401086f30c062dc2030c1630f4217cc0fb82028063000c003803109a6018418e80070bba2cfc1fd8615058e0c3c37984e280c3001c01884d30006018404480072b260182044c007011202042dd85cf10861e9c72c8429076a30ea040c419076e1cc404082910db60c949bb938706f610f40bb80b3026d0226203823510861e9c72c82c7183101862ee86310bba16eca4a8aa2808f527c60a40318062011c1fd8061058e2e6c2b7830f16b50186018804706260182023c0030bba022405d4031808e000c07b85dd011e0b7c002856f006103de05880478006011c2ee85a11b5210d4ab595d5293e1bcc0a983511b15011e0018561086a16842ee85bd0b9e55acaea88410de6054c44a835107e614849f68046818f22548bc8e3904b60abc158823f047a0174099837e8177118c21a956b293e57543798b9702a60d42030c59b000a15bc2b09624808f16f42d085cf10861e9c20381b529fa575403384b9068d004621e80c68007001c02380031536000c0238a830022000c023840b0b7a0b8456940118006011c56c4003808e001c0018a7f002257c405d80611c6102ee0018047000e2aba001c5bd008e13ec00895f10b7a173c421917d0f4e101c00188090e7d025e1c8884c800757c40088047165a16f42e7884d0ef221044188003012e2c549b38574812f0f0c47480bb0c5a016c5844061908645f4204873f0f4e2022008c011008e001cac84011802216f402384fa8023011c2ab80472be2158403083330872004446b81df26ce0d9a039c1e127b9011e023804b176201cc2de949080e7001c00280471882567c289831d292e1e943d788951126049c21c80c704f9011e002804700e6025c2de94952be2173c4208895108610e45e6809b018e13ac1ac942d02cd031e11d8382812f57c403985bd0b9e210c8be80050ade527c08981da810b16f42e78843036a102c17084b9050d01ce0038073010a2d2c5a284090a01021600385c900e72fbc59b8bf508161402023d5f1008e16f42e7884322fa01cc18980f702e501ceaf885bd0b9e210c8be80732bb6023c5ba82e116dd01ce0398172808f001c2dd95f10b9e210c3d3917d008e0214a4a8b4b07b62cfa042cb3727f62fd202dc325010a13bc7224047988a2d147768bee80632bf458188c10241001600280110e6210640188047027e0c0c0d392ad07c20fa47b4803b012d011e0088419000e16440f74031864a0edc0c140118022000c018804703da129a023c0310006011c2b28b1e808f011c0a38011000600c407c809b094e0f042a890c10d96001c063805b2bc2137c11b888680b72abc02d8a7e81f3156c00140c78062000c2b28ace808f00c4ad380028063000c2a880050062051c0238031028e000c2a880c701f216f403083c121821b2c087949103d1043e2cf91d109bd03e60638031028e000c2a8800703de0f0486086cb0aca1222063c003018e15940668cef19ea2dac8078fa0819b167c2d08b74818f000c00380bd8aca2faa018c003002200c4049c1ed1b5100c60018031009616f4a488bb0809715842a740318006001c28983110061000e0088005000e000c025813f03da2c545518acd0086167c2de85cf0352069c42184112181012e0018011000a001c19995e1009613b40a380cd0b7a173c42187a701f210341e0936b064a043c4748ad9152e2c2414a8543085a02f406395d529fa0554049934e821f0ccc0a3840d07824dac19295e10b7a173c421917d09da0614af08a83159622cc216828681f357842de85cf10861e9c1be40cd955e29fc54d805b819a2a9a025c0032bc20044002800705be010c20683c1009616f427d85cf10861e9c14a805b11d22b645968543018e046c08b936b064a2c2421695d5090a53f202dc5bd09f645f4205805b0672152202dd3fb15a5012e0038003155e29fc205810e8087016c2de8aa28007001402181470006010c0a38011000a001c025840d07824dac19280f90b7a057c0d094952bfa))) (q (ReplayFast.packedGroup 6 0xeac085405b80b605a2023c04702ea116202dc70f170500861fc85bb08520fda002c1eb004200140dc80a90b8e05c42b381e709c2151c953865308b23efc02381392bfa1bcc2dd85d11ba63494421843322fa51ac698404789c2159c25781fe8043079c01040238f4e210c58d402183d600840118003008e01ac3878060808f168418c8cc880430084011c1eb0b72019c0f58003008e016c0118313174a16742ad86f91562431c5bd4067a92216840d9800300de1744421884d0f4e1de41be854300ce131a037d4910b422bcc57780c9291e11da023c047150d00860018b650e1e0082011c70f0c0e008a035c70f1599019e2008429066e11e2030c00319ca1414664405b950e1c3c545404786262e2a002c1e7000900aea5d87a7108615842398208804307ac5b440118c122dd2002c011004207ac01580050b76016ca488ce6800b00ac0f5801115ca0014569402b9f7e0084008802b008e07ac67385bb1b6e5252023c02b002207ac587402b80221114054802b008e016e189830d197d011e015801115ca0c14569402b8022000c0158313199e003c8638cda805700440018af5001e431c5814021802200840f58ba68043004426d8a908023166c00880210b7600aca4794ba805700ac7df8138805716ec0f5800301522bbc28e8cc880430044010824d0271008600890c7088a008400182451082210c44a87a7297639045768313198d0046008802b03d65724545402b80221114ae49656802307ac00880219f7e02a2008c1eb00060914420884d112a1de486384d500420044011ce41172d00867208b88802319c41898a88801f39048b88670801b527c6c34007955e52545a54005860a2c3a001c333000604e400780070666000c09c8005001e14bc0064005801e0ccc0018139000e00142ce85a1001e0ccc00181391685001e0f69558800b0ccc00180990ab6001c1998227001e000c04c85b9027200142e7400f8666000c04c855b00420044199800300fa003c2cf8023060a0c1c58a402395b20c34676400f80420044199800300fa10c400380990b7204442e795d51086056c8be800f082e008c1828b1515fa13d426f402395962b3456c838918ad003e1998003013216e42e788430f4e01f421895d502ae2104a7e80e901ce0084008800709da008c182800f175a243c037400f895a01acb3284c7147a003a011c4310666008c5ba8c6b16d1008e256806b038e07244dd800e80430ccc00180990ab60ccc0f68011000601f401080cd060e5782010c3330006026403e84312baa054c206800703da004427685210042315c01593350c41008621895d502b60444584802111820a1a008c00700220ccc001809900fa008c1828061044e0c1c57e4023800e0044199822700060264290807d00ce0184113830d159500463e180078022001c199800302725562008c3330006026409c8007002201f40f681011689001e0118333000601f4003859b008e0c141838b0e809703947ac4047800e166c0118333000601f4569830d19cd001e19980030132001c03e402383da58cc199800300fa026400881ed0a42068c08883e6804310c4aea811102b62a22008c5a10666000c006c099066201f2003c43107690016420889506a9000e00684450006051c0038005002200c40f740118022003422280230152012c02d80070042167c1898aae8043156c2dc80210b9d00460068445004602a42dc80110096001402d8003028e001c5fa8b370b3e0ffc018855b2af216245f34023804613640014023800e07040064011801a11140039200801b016c0018147000e001400680110102012c04d8023167e30b4018855b0b3e011a011c5b900b6000c0a3800703da14bc5a58a7f0ab61be408c83cd0121004600680050786016c00385a10096026c2dc80110ab652542e78aaf1546210c2068e4b064a1684a4a95ea80230034025809b0b4200141e1805b000e2fd45f4855b16361034421808b1c95003600880070006016c04080cb004607b461685bb0019008e5a58a7f1686008c04e4081966e07b45f440118102001400880030196016c00385bb07622a9c60c949726f64fba040c0030196016c0038bf5153619145f6406ba2f206d40ee81f903c1019e66b806119d1016e02d806b077e019ca05406b8006136402dc04b2bfa561c42080050786000c0a3800703de10e4206889522f238e412d823f00b5019e0258841112a019c5e6809a80cf000c2b385528063105c1e1803100024e1a030c55b01dd016e09786dd06fd012e00186e3028e00141e1814f1c924d541bf83e106520c9c10c808304ed00be6108e4118910086420889506263904550400d8c6a3092001c00d000e1864001802f077e0c6401040318786105c19289af00d60dec0a4801e805f0014010800d000e0044017803117ce0c4c5504031a93e144cab6803100731304236403187f63f1a017c0050022008400680070b362fbc60d83fb058d00860068003000e07b40028631184e0f0c2cd802118522c6c420883100b6011a010c59b0022011a006c003001a0efc00280210b3a166c2ad80ef0ade3652010c00d00060efc0f680210b7a13f43f485ce8043000c00281ed001a0efc2de8db70b9e21048bc8ef31b6e15bc017400d804200c4002800d0b3600441fd8313058e2c0a006c00d004200c418995a6801b) (q (ReplayFast.packedGroup 6 0x15940018005001a07b403c802b0a5e16ec003808da36a0234448402b801a07b4002800308261d6444780d92ba640cc1028b3500562a62048caaf00562d2a046c00d03da001429783e480f32cec0158a9e80731dcc022402b8b765242008c039000a00445f78ad30b7a000c667800d19ee16742e888430f4e07b41058b6e802300e40068079012207b42de8003011a514c0158010812300340f6800d00f2166c01c80d90ac202e4015809100d62a0a05cc00d00062b24035811102d1029609d8b710a0a33e2048c5bd0b36173c42187a729762a0c0888b62811b16f466a828316c901e600681ed000a00e40018be500562cda022c3ad2b3900e600681ed008a0034002800300f2023404885bd292257c448f8039178902462de94912c661d6420984351a4a1bec27b8b9a811b000c002804500f22a4459095a7004101e65548c0f168a141461c406b8eb2104c6fd81ab034e01e2032c1ab1502223c0484045801a07b402240618de6520a022c561000a000c022806b00c2516c03285bd292a0b845db406180d601142cd800d05d202342de81110b962104052821b170e01841dd9456814b000c30d853a811b00141688b4a80d70114002800300d6101c04685bd01960b8457d408d80562a7a035c00514fe16f427d40458b3600340028003008a01ac06c82e901031d642098b41175e02740628dfb0356414a035c59b151a2a94578840700d5011600684130b3600143ac80d9019a029417480c70b3616f42e588431056210444a9179108e06d4174800d000602e420080d30a4210d447f93dd097203840718081293e058c3d085f3040e0494237808d0089034e06c856920a62f3430740c7aba2119c5a140b9a93e13dc5c440a5800a000c05c8401014a032c06340cd8eb20b2423d40cb8b3601ae091806a818f000c002800d01721d6420987170b4e2a241dd94e71502223c05fc205075a4332052ca7f2b9e2a9c09180a4808b02fc02240b980fa2a1a059c2a507a902763068b7c81272e54543890700722cea048c20521a902261a98b4680fb2a7c0108af280df0b4cb1a849c80d716f41c685ce80c32f142ed8ba0808738e49c640218b7a1674114400d800a000c0358021001a33945f48cc90b3a16f403085d11086207c8be946b19da010c0a08303016e16740db807c80c30084002800d17d216f4672859d0006332467385830daa2b343069453197221143b98251086a143c11d8c53075a56746714043804200340028be919ca1674059400d80d6000c00681410086154403085bd00de167404880c50ba2210c40f855b011202a2048c021094e010a037c043004215946d340618086008400285651845010e035800d0282000c030859d00de03142e98843103e010c2b380898cfa3afc0758469097612ac1374043808602242e9407d9d7e11a422581fe8087018403780c5013a01ac006814100420014616830300860014010800d00c201bc03580c5013a30b420f85d30b6202442c6406f80c216740068021000a2a8c2de85cf108222545e684bf01510186035800d028200840028003184a02e418181ad008702a433e85e51d7d00360108da90042570400280030126003402182cd018a02742e98dbb10863bdc2358dac801b024c001800500d60084ae080610a4216ec2e78843108245e4063800d184e18341888d2b191e527c14f8d8a801b031441580cb00de1b540408ef708e211ac50e800d06d24f7447f80e101c605e2037c60d00fa05a40378311086a14cc06f8c750d1a5212065cc0918461b542358ef6818f20ac5778b0f16161b5405ec46b04c2173477b40818daa137408e8ec880c3008400280930006570403085cf108620ac420889501522f346048c230102309a049c02100d600140018c25161a02e405e85bd1b5e514c42091792b8204442d98731036e10d49068d2511fe1bdc07085c50502024c85182ce817b16f46d794530113022442040b9ab5a30946b08db50b7a078a04bd1371cc6436a040c6d52a7901862dc85bd185100fe0ce8302807316f430685ee8043000c01c802100c200fc0404061804216f42ce80b90b3a008421385bd0072000c564860d0ba205a44208895062a313c9f68cc7077a08ec24a403f804216f401c806b00060bdc66680610756093c0a9870f0152159c270803f1765020666683b319f9018600182f7199a33dc2cd8060804300e40028bed0b3a02f4001802117c900e601c85bd012e16740018081017314643514081862616742de8519084e0fec1828fc7061e05a45768ab504762bc42b2850e8073025c0028003010200e40b240a58b3a11ac2af80a51086172c2b9857108ad029640f882b04f1025e04b806b000a000c06380b90b7a029433e8ebf24ee032c18983b315e5032e1fd8d79075654841274061884e16f403040c7812e01ac39880a502823afc1ab8302814b000c0528555077102ee06b80af002502e61898aa6814b0c4c57940978626000c054809701a602643878af28133167458d4097800a2a9c2ce8318812719b434987d110e90246420889527da3054422877300063024365855b0df24f84395872917f60e6c1d6865b17aa08ec931408b877a0a72044c2bb0151021e3048244805316ec014408186262a7a014c429005101f66af82971aa101be6b1843507e101ae00281ee80cf2e847488b9a80c3) (ReplayFast.packedGroup 6 0x10e40218e39005d00de04e8387013a003c7038841112a3904426877902ca3642007c09d0b72016c00282a900fa003c21c80370b3e173c42088951c7239040f58b3c806f001402d843903d600da007c09d00fa0e1c5d6800f1741010e02d8265081e179c70340398126016c21e8029000a0274154840f03d600e470388432356010c5578505187d00e602d800503d6027421e8387006f016c154807d169638e4420846d177d00a601480e90072016c002809d00ca168401b4065800a107404e807d0d0e1c3c03285a7172d00e601c800500521f2c04e870f013a01f402d8ba508da210444a90c7179a2cfa01cc05b000a168404e80379c0e210c3d38643016e099a015c07d03dd00a603e805b015a58cc015809b0b72173c4208843112a45f47208005006e0fe421480290a660ea434680392a2601e40334039807202fc0388cac807301f45ad808716c100de02d802b00fa58cc056809b0b72173c42187a7000a0aa442088951c8245f401c8439006e103c0338e39235600be0f5802e807302b404d807d014a03b405f8087175900de056809b0f4e45f403e805b000a0eec207945703d600dc21d91ab0a0a02fc6ea402b813a1c3c03e96330b76173c420889510861e9c04e8e41011201f4b1985bb0b9e02744208895000a016c21e82a90072099c0eb80510056208a044c0b900b60014154807d2c6616ec2e78841087238e444a8e41015a07ac04495eb0a0a306205cc0b90149024e03e92a300b501f603e8092813306dc04c4093812610a404e81e7019656f41da40cb800a079c06580cd0b3a186481a8c0c819b024c21483b50139032e049870f0139026609f83b7270e0004159409383ce027404c81ed184a11d4904846c80fb027400280cd0b3a166c2cf93e300fa36546cd81ed1b1240d43878d5480fb01f404980cd000a016ca8a831503f5024e02d800503da0334ad695c10992024a04cc00500b601d620d81b7041e1a74154843d0c0246c41248075012a0b52049c20f0b660aa420d81b7087a00e430081f10d02020c12380fd034901f603e81ed013a079cafc855b0df21a541da407d812607b439881b7000a02740f3807d1082032c81a809915e5032e2ad95811c6101f602d9179112a01f48c78bcd153d024e065833300b602b4002869d083e16cc343818b098a1324154808d033250dc38682c50cc208fc04940cb813a07b419980d3048a21048bc889500b61a7420f85b3000a079c03e808d8d0e062c1549513286d01f63e980ca80b7027407080d701c601f409c80eb011a038c290805a81d714143878d2881af01f407180d70271038e070808d01d6038a076cdaf0a0a2e9a075c30d000a099421983cf04822e92071c08d0866038c00240bf817e52ea070c1eb00f902360f3807d81c201f40468c0502d200141c38264811b0014070807d153a05a4132870f17f60e8c3e58b390a0a023203ec00504ca03ac07080ed0662168429787cb206a01f459d40ed8866134c1da40e381c60992075c43301d60384002826501da001407781ed01ee0994219903501f2090460640f9866216743878c2481df03bc00240f7861a30b2077c43304ca18641da40eb81c210cc075800481db167c1da40eb84ca0ed42ce8aa681d31f2c00240e3abc20ed2070c005035a099206bc70f15bd034e57a870f161d0336191800481973e7455140c795f6023c5ca40bf8f4e147a05ccb9704163622056c009000902963848b0e813b0994002409389961962048c5b12aa102362548d3c810b17a4a34801e810310041a1407d8e1e2cfa02dc05b16f501e6421884d00e21e9c3bc94bb0ce2367a038c4031086540c42640438b761684021406f82461b54129406b8b3a57f40f9963280cb1b2c36a874d0b5e2e9a02fc3e908a500c609f8030808310fc0204045882637ea01cc1bb089900760b48d1480231074a8e400d88360072003c3e309850016003800d002207b400280450b7a00e400185d1108212fc0d680a519a101160018be5166e2fb42828a9a807316842ce8b6c804352a408f4007800e16f400880450072524458b80211cb215442ad87a5046e04ea01cc007008a00e42de85a100be16842b284350109017e2b28771233900e600385bd008a524401c805f00c900e600385bd008a524401c80658aca00845934039800e16f402294910b42003400880050006104c3ac85af0e921b2c2b2802100fa173c55e803910890116022859f0e6e001c2de800d03da001400185d1108645f48da8092808b001c00681ed000a01145468bb708261d6406c8baf0b3a027404094dd06224882022c007001a07b4022805f152e07a42e9884122f222541198b8727da4d9c5d0405f801a0f14003801103da000c20987590b5e37ec22a874928ca108436c80710cc2498c32b805f051206a40cd898f0a2e161406f85812bc20c1c0564045801a07b4022806f152d011600681ed00060194022831116a1011603280110b5e003420987590e921b2c0f680d9000e15942e9806b108221148bc8773046601145a74065801a1d640018413111e07b45438a810aca019405f406f86222d82015c68d01d9001e00681ed000a000c00386ef1549001e0018005001a07b403c8565000e00ac297808d012100ae00683c5002207b400284130eb216bc22a80d92ba61d24a3290530a1a06a4357806e800f)))) (q (q (ReplayFast.packedGroup 6 0x141df81b70542021481e808f045d025ea24867f1cd6188c20f85b3000a0efc0db81af005b0504a4d8013805a161c009408b889e021e37684e50d7a4d4203bc6b3001a022c01d818f03360c0c03b926d00060234a8c94db00bd01de045803b000a0efc03b844f025501de045803b001a01540f38005077e3afc02f809701424c740328077010e0cd204bc00300be0a64116823b00fa02446b38db9185636ac6c786d5005f158c21a85c3005d0246001831319a6164c66f407d800601f2045c003001a015420f806103ce00141df808b028213840488ebf035e014c0a981770bd2546405796150b6e0a8498e8065010e093a045c12b00c2003402a82a1010a0b6c2d98731000a0efc0db808b011e06bc09e81310d56132c17d81892619023e0bb85410a7e0e2c34e859709a20bea045c2a12079021e001937880cb000c6758f85162501860068005077e159c0d581a900c2019404392070006159c6be86eb01165464033808d226e406c24b91470d5214e4279805e8117000c2b38d7d0dd6154427f408780ca0184357944880cb000c030819f035206ac00283bf0ace154400680870dd635f404784691cc6019488f951901160232032c0031afa1bac00684ff214a025c19d80650039023e27f8067226e4584251901a810f06a40d58005077e159c00681b70e6216cc02a812b0542021a030c6b300c21d6a044cdab19e60c4c58e406180c206a40d58005077e159c00681b70b6604ac044408d800604b46b383ad192502263888087810a428c001822f025a4b140384085800636ac679830f193901f657c8b13160e01fc19e405f80061eac02f4061835206ac006806128e901d618683ab0039017e001805e8057000c6d5802b163901c60018af907562c4a033c0031b560eac6b7406180aa1d6a02fcb1315ae0c14574400d83da0032021c0030df6321a015c30d1a71003600180430eb600ac1548005077e083c03a869d2a32052c6be86eb223e0f1c2438491010a0f8400682f880b7000c6b38dc11b6630ac6c785a9289d010e0158005077e0aa420d820f0c9a1a1c0eb869d286e14f43158491089e1bb43608084805f1bec9fa402b808600ac0f3805b005e000c0f380430056016c02f801d1a82019c6a7405f83ce010c015830d00b7000c6978d671b8236cc61584050da616a493994ca8057000c02d804303ce017c015830d000600742418d2280bf000c6978c2b1ec2363a02dc005077e052c001804300b60ef4791405b80061934a4d804300b600141df816b03ce018402f802a80c31a1c00283bf02d6106c030862b000e0b62030c68705ad017e0e680d1019e05f400f848f00be000c18a86a3003a31f407280611ea9017e14087f680b7000c02181e7000a0efc6978db31856039432686cb29963d543d986f3105653046dc85a31b56158c05e40438006079c57c8b13155a010c59983a70b522c92021c00303ce2ab4592800316262be41d58ae9084a0fe44708005077e193422486cb0fee1fe48bc8895097e20ac47f8b1d1656039c1308125069100160f681e70006017c053800300be010c0048071000a2c4c556805b084e0c9401883b720862b0c1738b2a80e3000c021805f082e001415481e701320224004405b8006021c589404380be04fc19980050e6e1cc40f3830300b6010c038832500620edc18d40718006017c39b81e700f21cc40218ad707f601f2021c05f00f20ccc00281b7231e010c03840678b520e9a02fc05f00ce079c0f680031ab630440ad85c10dfa359ca8c84b280cf000c02f81ed1ace000c02f8af900ce3c0a02fc1ed00bd003e0078ad680bf1c3c02f406780ea001202fc00300be36cc00185a9093248da02fc1e7011a017c387806680bf1c3c001805f000a2c4c61586f900061a7467580031eaa037ca428f8480bf000c2df852100be5464014808f07f2024e2148dee811f000c6c783eb18550236001870f1b81017e20d81b7000a10f415486010b6607c4326868703ae023402f82150105019e0018d8f0e0230aa025c80d0e7900260018524800b000c0028009003a029c574400983ce001402581ed00860022025c00503da000c02d804b064a01e41828ad70612009c561404b80062be40258c108013000c0048067011301ac053808780060ffc03ecaad160e17041d280fe801307b4001805b007201e4038800880f3000c0534071800604fc5568b33160e2cac1e88303074a1bf418f827280d7000c2944067800601966b38039800600e202dc0031626029c6b340438086013e00180a7155a0ae458340438006356c15c8c1080730c3457c400583ce001201bc3a102c100be001802b861a300a014c003054d008e0018f93162500163878004801f0c3c5614009860a2b5a002c1ed000630ac589804b1a5d000e02d800500064e64002800300b6013c015400580b6001404e800f0b42008c00b81eb0012156c021400980120bb46094023801e001401180290c8a002402d8d61011e4e646064023800a002403e805b004635a406393991825008e00785a1013a008c02d800504ce02dc00785a1013a07241e483b48053003c2d0809d00120c64577400f80b6001404e800900fa003c00b81eb03b20bb459d400f80fa00245c58429013a001403583b4801300242ad809c801300a401c805b000a027400482a9001e381c4208895006e) (q (ReplayFast.packedGroup 6 0x3cca858101091a03741eb8053009a06e403c8103008e1d6c082410382961d6c0ad86eb2122406c0819058829757b423d862904461aec3a640f382e2171c07984cb020104d6069809d023214c40864101a82e152c111847a81e702f47df81eb077a01d205ac0bd02e202d405184e717661234079819d008103ce0bd92f3020102d605e81710b8e542c06e819d07c20f8ca3380f3091e007c25880b5026a415a079d41701e6152a05ec1711f5a171c05e950b08fa04d6953822308fd04060bd813501e7088c24040bd82e23eb42e38763014502360f58074808f1384023408381a60274086950d01d501d60a5812500e304dc18480888077049403c80d3030237fc0dc834101d2043410581230f5220b401d826101cd01761db8f5080631be4049400187da00041ae4023a96a02f2003c00f03dd000e0038003029a0e9403c81388007001c011800f00e2000c1cd81ef010601d2011c007064a01e41d780890046009c018805e804701e400383af01120c941cd8095226607bc21f8de705de090c09b8305019e10541088eb524a64e1c365805d022e473403e4007824a001c03c808c800f049400380790299001e1cd80070046020e21e823b02de54d4a6d838f065a03cca2a84f10105008e03581ee800f0494035807901a60274037802302ce05bc21f843301a60e6c08080070cc2198c0cc4101865a0e4c3828101005a12a4262810c82cf01bc04e8403024a03bca6587b30f4e204c074406b80d6003a0b1c70d0eb600a485d4073913222747aa87a722fa1edc9fd807282c316b424c412d887a1c1c1cc4003800604b20afc0030979056e0018d7c82af000c1184155800607d203fc00300fd036e00180da82a7000ca1d414f8006553a0a6c0032a31052e0018f228293000c7a04147800628520a0c003136504f600188e08273000c583413780062ba2099c003180504c60018d4e825f000c4f0412b8006376a093c003179504960018b128243000c592411f8006348a08ec003173d046e0018d5a8233000c6c7411580063692089c003165504460018c42821f000c6ce410d800636e2085c0031a8d04260018d028203000c6de40ff800630d207ec003169103e60018c3c81ef000c60f40f580063042077c003185503b60018aac81d7000c6e040e9800636ca073c0031b55038e0018cd281c3000c6bb40df80062be206bc0031b01034e0018d6681a3000c6c240cf80062b5a066c00319bd032e0018d06818f000c5f940bf800633ea05ec00319d502ee0018cfe8173000c63e40af800631ba056c00318b902ae0018bde814f000c64340a5800632ca050c00316e502760018baa8137000c5da409980062ef204bc003172502560018a948123000c655408f80062d7a045c003194902260018ac2810f000c64e407d80062cca03dc0031a8101de0018b8480df000c697406d8006312a030c0031b9d01560018a4c807f000c6e2402f80062c72012c0031a7100560018cf2800f542c0f3839b2a12496c1cd950b01f603d4a84801f0656379c21f80150caa05bc0dc800703e20094142819b05ae13a404a4025887e06e415080ab0eb65442003c39b005e10fc0b781eb07d20aac1c7839302fe090c012807b007e084c10a82cb050a3a0400392c329fe1d6c0c585370af6067c0f284cb05b6019a012c16f071e090c1cd83e902fe10fc1c982ad00aa0b5c109821500da13a40124055871e090c1cd80950d8604543579508807f0b5c0b7838f04860e6c1f4817f087e0e4c155802f03d601ec001839b0d0e1a1400392c300e21d6c6be905902123732017c211082a465c17f9386805b000c8d38dc0802720bc037400f8006003400283bf00c200b40d3800f007e004c02a867d1afa406c8ad802f0942481c89b4055800a0efc0168191007e004c375835b297d00fe001800f005a069c030800d002601543758d7d007d0156009802d0322018400283bf0b62138415f9350807f458480d915b094a00ba009c02d000a0efc01f814d001e39aca248623005a107c2d9819100c200141df81b72936141c009400f801e1d6a017c0030111003e0168005077e00fc0a6802d0322018400283bf001e116c356808708a1003e20f85b30b1a00b40068055034e0e6c03081e70d96003c1de802f053608b4048807c805f000c6dc8c2b1b5600bc6c7400f80ee003c042c0031ec9003e001800e80ef000c5898db91b56111c649403b8006359c36a8db8805b01840068005077e06fc0168077031e066c01d8085011a027c22780030dd635f4852915b21721c9c8b08e67051a436c10f90f6810b00ec03b802d000a0efc042867d1d7e18a43ee40858006022a03bc003005a018400283bf00ee54640388177035e07340a086eb1afa00ec82c8109203501de001802d000a0efc01d8077000600ec0168061000a0efc0428ffb0dd60d6c30e81411d7e44840d7817700fe042497d9044810b023c3758ebf24ee444c0429116811f000c03b408b8dd6133a042c71b224101de33e84ce80771d6c016c00300c200141df80771cd6512431180852a3205dc01681af0076022a016c00300ee5124042867f000a0efca8c81771cd6188c20f85b300c206dc0164085810a066c181803b00ee39aca248623001a16cc00283bf036e02ea042c0772892018404b81870d5e5124181935f012e003402a85b30e62) (ReplayFast.packedGroup 6 0x28c1db800982de026406f809503d604941fe800300721c3c02b8092800f0024027800700f2007c20e8687001a006c3ac87cb002e323400886cb07c611541cd804d00a20c2c05c815f2a620242028c11f011a0072026c08f061601da00dc04f0012001c03c801f001a1a1c20e815300ea099c0eb82a9016e006ca79805108ca50dc92d82fd031610842cc813504960c5404740438086034c1fe809680870fe4201809c803f019402193d300f207b400f804d019a038c05f839f01c607b40508403019a0c843ac81eb018e050c409870101761e9408485af01aa45e42b384e1031a12340a893dc809b0c44021c079017202b40af808b0802031402681ed008607ac02280ab016602ba021c08f08261d64053815f01720e6c0f5814301560244409842d0b5e1e94a32874922f21f9402186830db20ddca6588ff028a08b474280ae80c707b4007400b8df60472003c06b00160f0c1e28006806b031c18381328017013c004806b010607b4005801f01b201e40228759208a018c18380cd0742038a005c04f001201ac041807908261d6422a83e3008a07b439882b70f961f2434382c1070a0b642be857b0afe0db410a94e30dda006c93794f303a21adc8ed853700f2111412c808900d20b4c031808120d60b9405a8035001502d61b7903f01ed020608380e505c63f9407c811108d603fa031c11f0742007201ad07d20ba41a47eb861100c600d484186a90ad2064c8468521221a4192034c1a9031e0a4c0408029016a01a48418727210d01a603490ec816b42c439390b48113096404480b503520a4c0408029213244048709111222a18dc41d40b5820e3fea044c25920da41dc839905b20ce1844014808105a63f443548063006a135c83a906f25da08ac1ba905e810306a43c9406b809e07ac00980a9000a01e403580810e1e025a040c1eb002610a403c80030516036a035c04f03d6004c0548005023203a404e806b039e1e92004c04f0102022400480d0811303ac08a808900da03ac190842300060c4c18680cb0262110415486710d3a1fdc17c87e5045a1bec1bb408989060452040c11503d601b4216804f0df6170c3a9889d0f6e0204a658130810310e403c81ed01a25524093404f80fa006609c8019008e0e8c3e58095022602f43ac87cb02260e1434387c9074607ac20983c105e61b6c027845502760f8c0cc814510fa12349f44047824204e406780470bba07b409b809503d610ac15281b3080e03b42e18e590f4a45e444a87ed11fe4f741b982bc808f033c09084130eb204e406f81ed0802025405a8089040a020408985af0e921b2c0238344816b06cc200812108261d64a6e8137054a549472c401982720494001807f003202541fe80b48033000c0928423001e079c07685c31c9e3d54049889b07960fec3f38377019e0b8c32681370dc21b6c00c40bd8a62037a05ac0b101da028e092807f012602662df8098813f034c18980e2810b046418980cc80cb0214032401f803e010405f4099802604ea041c079000d01ae03c820b01a50176075806b013a049402e80e880f701e4041405d881601e440994c301a50166a6480e3288e038202bc0a90de652f2029c0130151013618982b700c9011eb2387e28083010409080c90129010606280c1013100ee214843300dd00ae00e830d01a5007e06180c50141004e0f58fbf003e15442b3800303ce06ac0cf801300f2049409b8113012a1094acc83fd00fa106401587f70ff61dcc01d813904c60f647ae403b8026007c03c81eb024a3efc09b84250006159c089959900fa10640cf843f1bfe185c1928383008203ec10082568057049421280030891004e00f81e703d6159c2a88fbf0056004c01cc1250226015c04a812301bd004e01c809d01d2043406984030026204a01cc059000610a4145830d00f5007e01d81eb003e003c0018fbf2a16037421080470072025c03b811d07f2014a01cc047003e3efc02680390039013602380dd0842542c7df81eb009a017408f808d8a62042a02ec3fd0006112402e87f92a1e043a02ec3fd00a70174224404d808e542c0f58003009a05c42e384e1254e505c24693450a36145408b85990419011ea8581eb003e003c7df81710b8e06e403780d3013a04d408c9417091a03a402385ab093603aa01dc1eb003e003c0b885c700a6034c04e809f026a0434a5d87af1126467401d80ea80a7007c7df81710b8e0234029801d02ca027c3fc950f0215014e21283fd003e07ac0018171037211243fc87a722fa0c3406f919d2976014a04fc4cb282d02360f5801f001e3efc02c809480bb00dc3fb4059861a01da02bc003012a0bd4089401f83d6016403c8125003e37fc0ca805c803f3efc0a4805902e201fc00f819500ae06ba00fc1eb00b20714001804d02e203740f383e3012a0d2c1fe87f7012622542b5875104961a3405b822128ba04842478e55003e0f4c067405983d6000c02c950b01ba079c0d3819b07c20f5c210807906c2049404a807f0d9609741a5807d0ff639243b981130e56158c0174059838a3efc051809f0119015e03c83c3026e0c240aa405380fa0d04089404d817a0e6c7df817103d6171c05a805900ae079c079950b01ba04041f083d7091a01340928137012a04e41fe94b70fee00dc06f83650c524d14953847a809b171c0f58171016a))) (q (q (ReplayFast.packedGroup 5 0x1601c80050275007e0f680a0802b018c004400f802a003c0734015805e007c04d8015080e00843d987a7102600fa010c0290042021c0f580ff005e532c0128439278d00a60f580ff02ae015400f809b0eb2005c0304021805e0c4400ac00b0029007e00f800f888a00bc03c800f013600bc03c84450852019c145803e803f07b407340118022007c099812f002e01da00fc01103d601dc037803b088500461998062801707b400580110552007c0f681eb086e0084004840f00524a5412493d3072a0122014c7590051004600f81ed001207ac01087590052004400e8077025e005c098402981ea03f403680f92986082a008d4cb0f661e9c8be8011012e00a4093401180220344105812a802326148da8010801b07b40064029930a46d2010c1ed00f2002200fc1ed081e13dc006401b83da0022008c0f50c260382005c00b0012004408e81eb00f2046c08c84290886001a008c00b001201e4006800700221b4c06983df0b7e004c06b4011801a002400387370eb601e402180030016004400f84ed003602a43868029224206440ce81a703560f1c0b190a7203a457412c815d02b200cc2ae93430efe1e6409485ad0095006e2e381710035007e39b807b07be15ac18b401ba54e138411182bf24f2447a008c7370b320c5c02e400d83d6002e0048079001a03f408e8097001610d424183210742393c7aa809d113603943f3807706ee10e4a15822d08024a54050400d829e002403c800d01ea03dc003842f08064674221888701de1bec21783a1064222543f280370fda1d441bb8133054651ba006c00900f200340a3811b002e001a006d4330012001c0728079001a4d64443400d8e6e467400e80b100b2016a004c13d012a002407680110272006c199801f0b5a102c03f800c803f0044003401b802204e400d8009012a037c2988113003e00843e5807c80430254004801101da04e4a5480de803f04e406f80ed008e52a403e401180360024076813d002200e404a8521003e037c010807d007b104c27b40398036004400480ed012a04ec01e80df02c201f420980ed09ee00e201ec79100734f8c09c401f80361e44008c011003700240f74011801203b404a801101be04f43ac807d002f05840104011802204e400480ed012a1d640fe807c80230024076809506d204f400385ad081601fca27800d80e650b2004c011001a02540f5812507fa000c04c80930de61be405481810a160024008c09503d6049409c862d0ff21e9c0038993002201040674011812a07ac09281390c5a1fe43d38007132602dc2118003007a19d422180df276a4cec038400d812a07ac09283fd0006) (ReplayFast.packedGroup 3 0x1e0418003800e07ac0f380050006010c007806f0022014a007c00703d6001401581e700be0c3404e8013015212a40868003007600b42d7818b0d96003c161400980120072003c00500c607ac00a953f000e4e64042809f00320c4c211844301410066011809c802b07ac9cc8064802316fc018400f8aba003a004c0110261001603c8001801206dc00a841700320c9400283b7027e3aec0bb800126ee008403e86db003610f409680f08037002400a8019064a006c0928137060a033c013807480430064002802100360494214800307fe566404985d70225006600d8021003201f409c83df024900862e1809901d9)) (q (ReplayFast.packedGroup 2 0x4d9c0038005002607b40078003001600540088311017252d40524011800a050400880e2802b0284188808e80070014003800b0006031c09980f5062202ac1e2804503da01b4a5a80fc8027001c005800305be00d418394cb0f66007c18380070016001407184030f4e204c05f4011802e032a007c7590079) (ReplayFast.packedGroup 0 0x2001c006801300060014003800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41895 : (runProg 6 (evenMask 217) (s41895,get4 s41895 0) p41895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h60 h63 h64 h76 h80 h103 h104 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s41895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z6842,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4450 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5229,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z5992,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3864,Z7152,(R u65 Z128 65)⟩,⟨Z1009,(R Z4752 u72 72),Z1009,Z1009⟩,⟨(R Z1762 u100 100),Z5352,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2764 120),Z6178,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4134,Z7695,(R Z347 u72 72)⟩,⟨Z1200,(R (R Z4840 u72 72) u102 102),Z1200,Z1200⟩,⟨Z2162,Z5492,Z2162,Z2162⟩,⟨(R u63 Z3012 63),Z6424,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z557,Z4288,Z557,Z557⟩,⟨Z1391,Z5108,Z1391,Z1391⟩,⟨(R u109 Z2316 109),(R Z5638 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z6642,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,(R Z6900 u64 64),(R u65 Z27 65)⟩,⟨Z929,(R Z4517 u102 102),Z929,Z929⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R Z6028 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3923,(R Z7277 u64 64),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1041 u88 88),(R Z4772 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,(R Z5383 u102 102),Z1833,Z1833⟩,⟨(R u120 Z2867 120),Z6224,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z477,Z4162,(R Z7732 u64 64),Z477⟩,⟨(R u29 Z1255 29),(R (R Z4869 u72 72) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5526,Z2189,Z2189⟩,⟨(R u60 Z3066 60),Z6508,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4328,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u60 Z1417 60),Z5136,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2333 45),(R Z5693 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3424,Z6678,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z6987,(R u1 Z44 1)⟩,⟨Z970,Z4548,Z970,Z970⟩,⟨(R u93 Z1593 93),Z5292,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),Z6078,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,(R Z4001 u72 72),Z7495,Z261⟩,⟨(R u24 Z1108 24),(R Z4793 u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1950 u40 40),Z5425,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2928 113),Z6276,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4200,(R Z7781 u64 64),(R u76 Z498 76)⟩,⟨Z1327,(R Z5063 u100 100),Z1327,Z1327⟩,⟨Z2233,(R (R Z5554 u102 102) u112 112),Z2233,Z2233⟩,⟨(R Z3183 u61 61),Z6546,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z688,Z4370,Z688,Z688⟩,⟨(R u76 Z1451 76),Z5172,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2395 45),(R Z5745 u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,(R Z6712 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7059,(R u1 Z90 1)⟩,⟨Z993,(R (R Z4603 u102 102) u112 112),Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5327,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2661 120),Z6120,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z302,(R (R Z4029 u72 72) u112 112),Z7586,Z302⟩,⟨(R u24 Z1152 24),(R (R Z4816 u72 72) u100 100),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2110 109),Z5452,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,Z6380,Z2990,Z2990⟩⟩,⟨⟨(R Z535 u12 12),(R Z4235 u112 112),(R Z7841 u64 64),(R Z535 u12 12)⟩,⟨Z1356,Z5086,Z1356,Z1356⟩,⟨(R u60 Z2254 60),(R Z5599 u102 102),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,Z6582,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z755 80),(R Z4401 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1489 93),Z5206,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R Z5855 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3566,(R Z6805 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z6855 u64 64),(R u1 Z9 1)⟩,⟨Z904,Z4464,Z904,Z904⟩,⟨(R u29 Z1509 29),Z5236,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),Z6004,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z141,Z3874,(R Z7162 u64 64),Z141⟩,⟨Z1023,(R Z4756 u72 72),Z1023,Z1023⟩,⟨Z1789,Z5361,Z1789,Z1789⟩,⟨Z2778,Z6190,Z2778,Z2778⟩⟩,⟨⟨(R u24 Z365 24),Z4138,(R Z7704 u64 64),(R u24 Z365 24)⟩,⟨(R u24 Z1206 24),(R Z4847 u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2174,Z5509,Z2174,Z2174⟩,⟨(R (R Z3046 u124 124) u127 127),Z6432,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4296 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1400,Z5115,Z1400,Z1400⟩,⟨(R u109 Z2320 109),(R Z5654 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,(R Z6652 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z6948,(R u65 Z31 65)⟩,⟨Z933,Z4526,Z933,Z933⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5262,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2556 113),Z6038,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3981 u72 72),Z7315,(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),(R Z4777 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u40 40),Z5397,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6242,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4167,Z7748,(R Z481 u12 12)⟩,⟨(R u93 Z1287 93),(R Z4883 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z5533 u102 102),Z2205,Z2205⟩,⟨(R (R u60 Z3073 60) u64 64),Z6516,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4334 u102 102),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1424,Z5142,Z1424,Z1424⟩,⟨(R u45 Z2337 45),(R Z5710 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3454,Z6684,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7000 u64 64),(R u65 Z63 65)⟩,⟨Z980,(R Z4566 u100 100),Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z5301,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6086,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,(R Z4008 u72 72),Z7517,Z267⟩,⟨Z1127,(R Z4800 u72 72),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5432,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2942,Z6286,Z2942,Z2942⟩⟩,⟨⟨Z502,Z4206,(R Z7796 u64 64),Z502⟩,⟨Z1335,(R Z5068 u112 112),Z1335,Z1335⟩,⟨Z2238,Z5570,Z2238,Z2238⟩,⟨Z3207,Z6554,Z3207,Z3207⟩⟩,⟨⟨(R Z695 u16 16),Z4375,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5181,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5768 u100 100),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3501,Z6725,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,Z7105,(R u1 Z100 1)⟩,⟨Z997,Z4652,Z997,Z997⟩,⟨Z1712,(R Z5331 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2687 49),Z6132,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z317,(R Z4041 u72 72),Z7598,Z317⟩,⟨Z1161,(R (R Z4821 u72 72) u112 112),Z1161,Z1161⟩,⟨(R u109 Z2128 109),Z5458,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),Z6390,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4248,(R Z7848 u64 64),(R u76 Z541 76)⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z5606,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3325,Z6590,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z806 80),Z4416,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1493 93),Z5211,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z5960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,Z6811,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z6868 u64 64),(R u65 Z19 65)⟩,⟨Z920,Z4488,Z920,Z920⟩,⟨(R u93 Z1529 93),(R Z5242 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),Z6012,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3878,(R Z7171 u64 64),(R Z162 u12 12)⟩,⟨Z1030,(R Z4761 u72 72),Z1030,Z1030⟩,⟨(R Z1815 u100 100),Z5367,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2805 63),Z6198,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4146,Z7716,(R u1 Z421 1)⟩,⟨(R u24 Z1213 24),(R Z4853 u72 72),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2178,Z5514,Z2178,Z2178⟩,⟨(R (R Z3050 u124 124) u127 127),Z6444,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4314,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1408,Z5121,Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z5661,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,Z6660,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z6957,(R u1 Z36 1)⟩,⟨Z957,Z4530,Z957,Z957⟩,⟨(R u29 Z1567 29),(R Z5270 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6058,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3988 u72 72),Z7381,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z4784 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5406,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6254,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4172 u112 112),(R Z7758 u64 64),(R u76 Z486 76)⟩,⟨Z1304,(R Z4892 u72 72),Z1304,Z1304⟩,⟨Z2215,Z5540,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6524,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,Z4348,Z618,Z618⟩,⟨(R Z1434 u12 12),(R Z5150 u100 100),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2362 109),(R Z5719 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,Z6694,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7018,(R u65 Z67 65)⟩,⟨Z984,(R (R Z4572 u100 100) u112 112),Z984,Z984⟩,⟨(R u80 Z1648 80),Z5315,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2614 113),(R Z6098 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,(R (R Z4013 u72 72) u102 102),Z7532,Z290⟩,⟨Z1141,(R (R Z4804 u72 72) u102 102),Z1141,Z1141⟩,⟨(R u103 Z2016 103),Z5437,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2958 60),Z6358,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z510,(R Z4216 u100 100),(R Z7822 u64 64),Z510⟩,⟨Z1343,Z5075,Z1343,Z1343⟩,⟨Z2242,Z5587,Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6562,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z715,Z4380,Z715,Z715⟩,⟨(R u29 Z1475 29),Z5195,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5796 u102 102),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3525,Z6737,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,Z7122,(R u1 Z104 1)⟩,⟨(R u24 Z1001 24),Z4666,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1730,Z5338,Z1730,Z1730⟩,⟨(R u113 Z2720 113),Z6144,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4123,Z7621,(R Z325 u39 39)⟩,⟨Z1187,(R (R Z4828 u72 72) u100 100),Z1187,Z1187⟩,⟨Z2150,(R Z5466 u100 100),Z2150,Z2150⟩,⟨(R Z2998 u124 124),(R Z6400 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4262,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1370,Z5096,Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R Z5615 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R Z6598 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z830,Z4428,Z830,Z830⟩,⟨(R u93 Z1497 93),Z5216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z5968,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,Z6830,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z6876,(R u65 Z23 65)⟩,⟨Z924,(R Z4496 u112 112),Z924,Z924⟩,⟨(R u93 Z1533 93),(R Z5249 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z6020,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3882,Z7246,(R Z166 u12 12)⟩,⟨(R Z1037 u88 88),(R Z4768 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1826,(R Z5375 u100 100),Z1826,Z1826⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6210,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z465,(R Z4152 u100 100),Z7725,Z465⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z4861 u72 72) u100 100),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2185,Z5521,Z2185,Z2185⟩,⟨(R u60 Z3056 60),Z6496,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4319,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1412,(R Z5129 u102 102),Z1412,Z1412⟩,⟨Z2329,(R (R Z5675 u102 102) u112 112),Z2329,Z2329⟩,⟨Z3413,Z6668,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z6982,(R u1 Z40 1)⟩,⟨Z962,(R Z4535 u112 112),Z962,Z962⟩,⟨(R u93 Z1581 93),(R Z5278 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z6066,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z249,(R Z3994 u72 72),(R Z7396 u64 64),Z249⟩,⟨(R u24 Z1096 24),(R Z4788 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z5420,Z1943,Z1943⟩,⟨(R u49 Z2895 49),Z6268,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z492,Z4194,Z7776,Z492⟩,⟨Z1317,Z5059,Z1317,Z1317⟩,⟨Z2223,(R (R Z5546 u100 100) u112 112),Z2223,Z2223⟩,⟨(R (R Z3179 u61 61) u64 64),Z6534,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4352 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1444,(R Z5158 u102 102),Z1444,Z1444⟩,⟨(R u45 Z2383 45),(R Z5733 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,Z6704,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R Z7035 u64 64),(R u65 Z71 65)⟩,⟨Z989,(R Z4595 u102 102),Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5320,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,Z6106,Z2626,Z2626⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4023 u72 72),Z7559,(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1145 u88 88),(R Z4811 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,(R Z5445 u102 102),Z2083,Z2083⟩,⟨Z2978,Z6368,Z2978,Z2978⟩⟩,⟨⟨Z528,Z4227,Z7830,Z528⟩,⟨Z1349,(R Z5079 u102 102),Z1349,Z1349⟩,⟨Z2247,Z5592,Z2247,Z2247⟩,⟨(R u120 Z3305 120),Z6574,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4387 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5199 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2491 49),(R Z5805 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3547,(R Z6747 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R Z7127 u64 64),(R u65 Z118 65)⟩,⟨Z1005,(R Z4702 u112 112),Z1005,Z1005⟩,⟨Z1737,(R Z5343 u102 102),Z1737,Z1737⟩,⟨Z2752,Z6154,Z2752,Z2752⟩⟩,⟨⟨Z343,Z4130,Z7688,Z343⟩,⟨(R Z1196 u88 88),(R (R Z4833 u72 72) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,(R Z5475 u102 102),Z2157,Z2157⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6412,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z550,(R Z4273 u100 100),Z550,Z550⟩,⟨Z1383,Z5103,Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5623 u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,Z6634,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4436 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z5980,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,Z6837,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z6847 u64 64),(R u1 Z4 1)⟩,⟨Z883,(R Z4451 u112 112),Z883,Z883⟩,⟨(R u29 Z1506 29),(R Z5230 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),Z5994,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3866,Z7156,(R u65 Z129 65)⟩,⟨Z1017,(R Z4753 u72 72),Z1017,Z1017⟩,⟨Z1765,(R Z5353 u100 100),Z1765,Z1765⟩,⟨(R u120 Z2771 120),Z6180,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z354,Z4135,Z7698,Z354⟩,⟨(R u24 Z1202 24),(R Z4842 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2165,(R Z5494 u112 112),Z2165,Z2165⟩,⟨(R u63 Z3018 63),Z6426,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z558,Z4292,Z558,Z558⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z5641,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,Z6644,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,Z6903,(R u65 Z28 65)⟩,⟨Z930,(R Z4518 u102 102),Z930,Z930⟩,⟨(R u29 Z1554 29),(R Z5258 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z6030,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,(R Z3978 u72 72),Z7285,Z194⟩,⟨Z1042,(R Z4773 u72 72),Z1042,Z1042⟩,⟨Z1834,(R Z5384 u102 102),Z1834,Z1834⟩,⟨(R u120 Z2868 120),Z6226,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z478,Z4164,Z7734,Z478⟩,⟨Z1278,(R (R Z4870 u72 72) u102 102),Z1278,Z1278⟩,⟨Z2197,(R Z5527 u112 112),Z2197,Z2197⟩,⟨(R u60 Z3067 60),Z6510,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4330 u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1418,(R Z5138 u100 100),Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z5696,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,Z6680,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z6990,(R u1 Z45 1)⟩,⟨Z971,(R (R Z4555 u100 100) u102 102),Z971,Z971⟩,⟨(R Z1604 u127 127),(R Z5293 u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2591 49),Z6080,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,(R Z4002 u72 72),Z7496,Z262⟩,⟨(R u24 Z1111 24),(R (R Z4794 u72 72) u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5426 u112 112),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2933 113),Z6278,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4202,(R Z7786 u64 64),(R u76 Z499 76)⟩,⟨Z1328,(R Z5064 u102 102),Z1328,Z1328⟩,⟨Z2235,(R Z5557 u102 102),Z2235,Z2235⟩,⟨Z3195,Z6548,Z3195,Z3195⟩⟩,⟨⟨Z689,Z4372,Z689,Z689⟩,⟨(R u76 Z1453 76),(R Z5173 u112 112),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5754 u100 100) u102 102),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3496,Z6717,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,Z7061,(R u1 Z91 1)⟩,⟨(R u24 Z994 24),(R (R Z4604 u102 102) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5328,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2667 120),Z6126,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z305,(R (R Z4030 u72 72) u112 112),(R Z7587 u64 64),Z305⟩,⟨(R u24 Z1154 24),(R (R Z4817 u72 72) u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2116 109),(R Z5454 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6382,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),(R Z4236 u112 112),(R Z7842 u64 64),(R Z536 u12 12)⟩,⟨Z1357,Z5088,Z1357,Z1357⟩,⟨(R u60 Z2256 60),Z5601,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3320,Z6584,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z758 80),(R Z4403 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2498 49),Z5954,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3569,Z6807,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,Z6863,(R u1 Z12 1)⟩,⟨Z906,Z4470,Z906,Z906⟩,⟨(R u29 Z1510 29),(R Z5237 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2525 49),Z6006,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z148,Z3875,Z7165,Z148⟩,⟨Z1024,(R Z4757 u72 72),Z1024,Z1024⟩,⟨(R Z1791 u39 39),(R Z5363 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2785 u102 102),Z6192,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4140,Z7712,(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1207 24),(R (R Z4849 u72 72) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2175,Z5510,Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),Z6434,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4306,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1403,Z5116,Z1403,Z1403⟩,⟨(R u109 Z2321 109),Z5656,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,Z6654,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z6949,(R u65 Z32 65)⟩,⟨Z934,Z4527,Z934,Z934⟩,⟨(R u29 Z1564 29),(R Z5263 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),Z6046,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3982 u72 72),Z7323,(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R Z4778 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5398 u112 112),Z1871,Z1871⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6244,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z482 u12 12),Z4168,Z7749,(R Z482 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4884 u72 72) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z5535,Z2209,Z2209⟩,⟨(R (R u60 Z3075 60) u64 64),Z6518,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4336 u102 102),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u60 Z1426 60),(R Z5143 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2338 45),(R (R Z5712 u100 100) u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,(R Z6688 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7002,(R u65 Z64 65)⟩,⟨Z981,(R Z4568 u100 100),Z981,Z981⟩,⟨(R u80 Z1638 80),(R Z5305 u112 112),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2605 113),Z6090,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z268,(R (R Z4009 u72 72) u100 100),Z7520,Z268⟩,⟨Z1128,(R Z4801 u72 72),Z1128,Z1128⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5433 u100 100),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2946,Z6288,Z2946,Z2946⟩⟩,⟨⟨Z503,Z4210,Z7818,Z503⟩,⟨Z1337,Z5071,Z1337,Z1337⟩,⟨Z2239,(R Z5572 u112 112),Z2239,Z2239⟩,⟨Z3208,Z6556,Z3208,Z3208⟩⟩,⟨⟨Z696,Z4376,Z696,Z696⟩,⟨(R u29 Z1469 29),(R Z5185 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5772 u100 100),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3503,Z6728,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R Z7106 u64 64),(R u1 Z101 1)⟩,⟨Z998,(R Z4654 u112 112),Z998,Z998⟩,⟨Z1723,Z5333,Z1723,Z1723⟩,⟨(R u49 Z2688 49),Z6134,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z321,(R Z4042 u72 72),Z7612,Z321⟩,⟨Z1164,(R Z4824 u72 72),Z1164,Z1164⟩,⟨Z2133,(R Z5459 u112 112),Z2133,Z2133⟩,⟨(R Z2995 u124 124),Z6392,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4254,(R Z7852 u64 64),(R u76 Z542 76)⟩,⟨Z1363,(R Z5092 u100 100),Z1363,Z1363⟩,⟨(R u45 Z2297 45),(R Z5610 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,Z6592,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4422,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5212 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z5962,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,Z6812,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z6871,(R u65 Z20 65)⟩,⟨Z921,Z4492,Z921,Z921⟩,⟨(R u93 Z1530 93),Z5245,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),Z6014,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3879,Z7212,(R Z163 u12 12)⟩,⟨Z1031,(R Z4762 u72 72),Z1031,Z1031⟩,⟨Z1820,(R Z5368 u112 112),Z1820,Z1820⟩,⟨(R (R Z2810 u39 39) u56 56),Z6200,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4147,(R Z7717 u64 64),(R u65 Z447 65)⟩,⟨(R u24 Z1215 24),(R (R Z4854 u72 72) u112 112),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2182,Z5515,Z2182,Z2182⟩,⟨(R Z3051 u127 127),(R Z6446 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4315,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1409,(R Z5122 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R Z5666 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,Z6662,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z6958 u64 64),(R u1 Z37 1)⟩,⟨Z958,Z4531,Z958,Z958⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5271 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2577 49),Z6060,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3989 u72 72),(R Z7382 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),(R Z4785 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),(R Z5410 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6256,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4182,Z7761,(R u76 Z488 76)⟩,⟨Z1307,(R (R Z4896 u72 72) u112 112),Z1307,Z1307⟩,⟨Z2217,(R (R Z5542 u100 100) u102 102),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6526,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4349 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R Z5151 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2365 109),(R (R Z5720 u102 102) u112 112),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3462,Z6696,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R Z7021 u64 64),(R u65 Z68 65)⟩,⟨Z985,(R Z4583 u100 100),Z985,Z985⟩,⟨(R u80 Z1651 80),Z5316,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2615 113),(R Z6100 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4014 u72 72) u102 102),Z7546,(R Z294 u72 72)⟩,⟨(R Z1142 u88 88),(R Z4806 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5438 u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2959 60),Z6360,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,(R Z4218 u102 102),Z7825,Z512⟩,⟨Z1344,Z5076,Z1344,Z1344⟩,⟨Z2243,(R Z5588 u100 100),Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6564,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z722,(R Z4384 u100 100),Z722,Z722⟩,⟨(R u29 Z1477 29),Z5196,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5797 u102 102) u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3528,Z6741,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7123,(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),(R Z4675 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1734,Z5340,Z1734,Z1734⟩,⟨Z2731,Z6146,Z2731,Z2731⟩⟩,⟨⟨Z340,Z4124,(R Z7622 u64 64),Z340⟩,⟨Z1192,(R (R Z4829 u72 72) u102 102),Z1192,Z1192⟩,⟨Z2151,(R (R Z5468 u100 100) u112 112),Z2151,Z2151⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z546 76),Z4264,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1376,(R Z5097 u112 112),Z1376,Z1376⟩,⟨(R u45 Z2303 45),(R Z5618 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R Z6600 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4432 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5217 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z5974,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,Z6832,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R Z6882 u64 64),(R u65 Z24 65)⟩,⟨Z925,Z4508,Z925,Z925⟩,⟨(R u93 Z1534 93),Z5251,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),Z6022,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3883,Z7250,(R Z167 u12 12)⟩,⟨(R Z1038 u88 88),(R Z4769 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1827,(R Z5376 u100 100),Z1827,Z1827⟩,⟨(R u120 Z2820 120),Z6212,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z466,(R Z4155 u102 102),(R Z7729 u64 64),Z466⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z4862 u72 72) u100 100),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2186,(R Z5522 u100 100),Z2186,Z2186⟩,⟨(R u60 Z3060 60),Z6498,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4320,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1413,Z5131,Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z5678 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,(R Z6672 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z6983,(R u1 Z41 1)⟩,⟨Z967,(R Z4536 u112 112),Z967,Z967⟩,⟨(R u93 Z1582 93),(R Z5279 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),Z6068,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z250,(R Z3996 u72 72),(R Z7397 u64 64),Z250⟩,⟨(R u24 Z1098 24),(R (R Z4789 u72 72) u100 100),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1946 u40 40),(R Z5421 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2907 49),Z6270,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z495,Z4196,Z7777,Z495⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨Z2224,(R Z5549 u100 100),Z2224,Z2224⟩,⟨(R (R Z3180 u61 61) u64 64),Z6536,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4361,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1445 76),(R Z5159 u102 102),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5736,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3489,(R Z6706 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z7042,Z87⟩,⟨(R u24 Z990 24),(R Z4596 u102 102),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5321,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,Z6108,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u102 102),(R Z4024 u72 72),(R Z7565 u64 64),(R Z298 u102 102)⟩,⟨Z1146,(R Z4813 u72 72),Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z5447,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z6374,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4231,(R Z7831 u64 64),Z531⟩,⟨Z1353,Z5081,Z1353,Z1353⟩,⟨(R u60 Z2248 60),(R Z5593 u112 112),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),Z6576,(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4388 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5201,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),(R (R Z5809 u102 102) u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3550,Z6766,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,Z7130,(R u65 Z125 65)⟩,⟨(R u24 Z1006 24),(R Z4703 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5345,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2754,Z6156,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),Z4131,Z7690,(R u103 Z344 103)⟩,⟨(R Z1197 u88 88),(R Z4836 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,(R (R Z5476 u102 102) u112 112),Z2158,Z2158⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6414,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z551,(R Z4274 u100 100),Z551,Z551⟩,⟨Z1384,Z5104,Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z5632,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z6636,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4442,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),Z5986,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z6838 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z6849,(R u1 Z5 1)⟩,⟨Z894,(R Z4452 u112 112),Z894,Z894⟩,⟨(R u29 Z1507 29),Z5233,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z5996,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z130 65),Z3868,(R Z7157 u64 64),(R u65 Z130 65)⟩,⟨Z1018,(R Z4754 u72 72),Z1018,Z1018⟩,⟨(R Z1787 u39 39),Z5357,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2773 120),Z6182,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4136,Z7699,(R u24 Z356 24)⟩,⟨(R u24 Z1203 24),(R Z4843 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2166,Z5497,Z2166,Z2166⟩,⟨Z3041,Z6428,Z3041,Z3041⟩⟩,⟨⟨Z564,(R Z4294 u112 112),Z564,Z564⟩,⟨Z1395,(R Z5110 u112 112),Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R Z5645 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z6646,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,Z6912,(R u65 Z29 65)⟩,⟨Z931,(R Z4519 u102 102),Z931,Z931⟩,⟨(R u29 Z1555 29),(R Z5259 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3979 u72 72),(R Z7291 u64 64),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R (R Z4774 u72 72) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R (R Z5385 u102 102) u112 112),Z1838,Z1838⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6232 u64 64),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z479,Z4165,Z7735,Z479⟩,⟨(R u93 Z1281 93),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z5530,Z2198,Z2198⟩,⟨(R u60 Z3068 60),Z6512,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4332 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u60 Z1420 60),(R Z5139 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),(R Z5700 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3451,Z6681,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z61,Z3760,(R Z6991 u64 64),Z61⟩,⟨Z972,(R (R Z4556 u100 100) u102 102),Z972,Z972⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z6082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,(R Z4005 u72 72),(R Z7500 u64 64),Z263⟩,⟨Z1114,(R Z4797 u72 72),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5429,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2934 113),Z6280,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4203,Z7789,(R u76 Z500 76)⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨Z2236,Z5566,Z2236,Z2236⟩,⟨Z3196,Z6550,Z3196,Z3196⟩⟩,⟨⟨(R Z693 u16 16),Z4373,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u76 Z1456 76),Z5176,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3498,Z6720,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,Z7066,(R u1 Z92 1)⟩,⟨(R u24 Z995 24),(R Z4615 u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5329,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6128,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z308,(R (R Z4031 u72 72) u112 112),Z7590,Z308⟩,⟨(R u24 Z1155 24),(R Z4819 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),(R Z5455 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z6384,Z2992,Z2992⟩⟩,⟨⟨(R Z537 u12 12),Z4246,Z7844,(R Z537 u12 12)⟩,⟨Z1358,Z5089,Z1358,Z1358⟩,⟨(R u60 Z2259 60),Z5602,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3321,Z6586,Z3321,Z3321⟩⟩,⟨⟨Z776,(R Z4404 u112 112),Z776,Z776⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2500 49),Z5956,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3572,Z6808,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z6865,(R u1 Z13 1)⟩,⟨Z907,(R Z4474 u100 100),Z907,Z907⟩,⟨(R u93 Z1527 93),(R Z5238 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z6008,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z154,Z3876,Z7168,Z154⟩,⟨Z1025,(R (R Z4758 u72 72) u100 100),Z1025,Z1025⟩,⟨(R u103 Z1808 103),(R Z5364 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2787,Z6194,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4142,Z7714,(R u1 Z408 1)⟩,⟨(R u24 Z1209 24),(R (R Z4850 u72 72) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2176,(R Z5511 u100 100),Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),Z6436,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4308,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1406,(R Z5117 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z5657,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,Z6656,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z6950,(R u65 Z34 65)⟩,⟨Z936,Z4528,Z936,Z936⟩,⟨(R u29 Z1565 29),Z5266,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),Z6048,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3984 u72 72),Z7346,(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R (R Z4779 u72 72) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z5401,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2877 120),Z6250,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4170 u112 112),Z7750,(R Z483 u12 12)⟩,⟨(R u93 Z1293 93),(R Z4887 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,Z5536,Z2210,Z2210⟩,⟨(R (R u60 Z3077 60) u64 64),Z6520,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),Z4344,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u60 Z1428 60),Z5146,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2339 45),(R Z5715 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3456,Z6690,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7016,(R u65 Z65 65)⟩,⟨Z982,(R (R Z4569 u100 100) u112 112),Z982,Z982⟩,⟨(R u80 Z1642 80),Z5313,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2612 113),Z6092,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,(R (R Z4010 u72 72) u100 100),(R Z7521 u64 64),Z270⟩,⟨Z1139,(R Z4802 u72 72),Z1139,Z1139⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5434 u102 102),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u60 Z2947 60),(R Z6292 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z504,Z4211,Z7819,Z504⟩,⟨Z1341,Z5073,Z1341,Z1341⟩,⟨Z2240,Z5575,Z2240,Z2240⟩,⟨Z3209,Z6558,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z708 80),Z4377,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1471 29),Z5193,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5777 u100 100),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3505,Z6729,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,Z7118,(R u1 Z102 1)⟩,⟨Z999,(R Z4655 u112 112),Z999,Z999⟩,⟨Z1725,Z5334,Z1725,Z1725⟩,⟨(R u49 Z2693 49),Z6136,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4044 u72 72),Z7616,(R Z323 u39 39)⟩,⟨Z1167,(R Z4826 u72 72),Z1167,Z1167⟩,⟨Z2136,Z5462,Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z6394,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4256,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1368,(R Z5093 u102 102),Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R Z5611 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,Z6594,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4424,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1495 93),(R Z5213 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z5964,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R Z6817 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z6872,(R u65 Z21 65)⟩,⟨Z922,(R Z4493 u112 112),Z922,Z922⟩,⟨(R u93 Z1531 93),Z5247,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z6016,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z3880,Z7224,Z164⟩,⟨Z1035,(R (R Z4763 u72 72) u112 112),Z1035,Z1035⟩,⟨Z1821,Z5371,Z1821,Z1821⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6206,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z455,Z4148,Z7721,Z455⟩,⟨(R u24 Z1218 24),(R Z4857 u72 72),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2183,(R Z5516 u112 112),Z2183,Z2183⟩,⟨(R u60 Z3054 60),(R Z6448 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4316,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1410,Z5125,Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R Z5673 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z6664,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z6964,(R u1 Z38 1)⟩,⟨Z959,Z4532,Z959,Z959⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5272 u100 100) u112 112),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2578 49),Z6062,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,(R Z3990 u72 72),Z7386,Z244⟩,⟨Z1091,(R Z4786 u72 72),Z1091,Z1091⟩,⟨Z1930,Z5418,Z1930,Z1930⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6258,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4184,(R Z7765 u64 64),(R u76 Z489 76)⟩,⟨Z1309,Z5057,Z1309,Z1309⟩,⟨Z2218,(R Z5544 u100 100),Z2218,Z2218⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4350 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,(R (R Z5152 u100 100) u112 112),Z1441,Z1441⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5723 u102 102),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3463,(R Z6698 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7025,(R u65 Z69 65)⟩,⟨Z986,(R Z4584 u100 100),Z986,Z986⟩,⟨(R Z1654 u88 88),(R Z5317 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2616 113),Z6102,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4016 u72 72) u102 102),(R Z7551 u64 64),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1143 u88 88),(R Z4807 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),Z5441,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2962 60),Z6362,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z524,(R Z4219 u102 102),(R Z7826 u64 64),Z524⟩,⟨Z1347,Z5077,Z1347,Z1347⟩,⟨Z2244,(R Z5589 u102 102),Z2244,Z2244⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6566 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4385 u102 102),Z724,Z724⟩,⟨(R (R u29 Z1483 29) u61 61),Z5197,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5800 u102 102),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3545,Z6742,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,Z7124,(R u65 Z116 65)⟩,⟨Z1003,(R Z4676 u112 112),Z1003,Z1003⟩,⟨Z1735,Z5341,Z1735,Z1735⟩,⟨Z2734,Z6148,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z4126,Z7625,(R u103 Z341 103)⟩,⟨Z1193,(R Z4831 u72 72),Z1193,Z1193⟩,⟨Z2152,(R Z5471 u100 100),Z2152,Z2152⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6408,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z547 76),Z4266,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1380,Z5100,Z1380,Z1380⟩,⟨(R u45 Z2305 45),(R Z5619 u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3334,Z6630,Z3334,Z3334⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4434 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),Z5220,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z5976,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,Z6833,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z6883 u64 64),(R u65 Z25 65)⟩,⟨Z926,(R Z4513 u100 100),Z926,Z926⟩,⟨(R u93 Z1535 93),Z5252,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),Z6024,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3885,Z7258,(R u76 Z175 76)⟩,⟨Z1039,(R Z4770 u72 72),Z1039,Z1039⟩,⟨Z1828,(R (R Z5377 u100 100) u112 112),Z1828,Z1828⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6214,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z469,(R Z4156 u102 102),Z7730,Z469⟩,⟨(R (R u24 Z1227 24) u56 56),(R (R (R Z4863 u72 72) u100 100) u112 112),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2187,(R Z5523 u102 102),Z2187,Z2187⟩,⟨(R u60 Z3061 60),Z6500,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4322,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1414,Z5132,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z5688 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3418,Z6674,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z6985,(R u1 Z42 1)⟩,⟨Z968,Z4545,Z968,Z968⟩,⟨(R u93 Z1590 93),(R (R Z5280 u102 102) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6074,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,(R Z3998 u72 72),Z7490,Z255⟩,⟨(R u24 Z1099 24),(R (R Z4790 u72 72) u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1947 u40 40),(R Z5422 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2921 113),Z6272,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4197,Z7778,(R u76 Z496 76)⟩,⟨Z1322,Z5061,Z1322,Z1322⟩,⟨Z2225,(R Z5552 u102 102),Z2225,Z2225⟩,⟨(R (R Z3181 u61 61) u64 64),Z6542,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4362,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1447 76),(R (R Z5160 u102 102) u112 112),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2386 45),(R Z5738 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,(R Z6708 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7051,Z88⟩,⟨Z991,(R Z4599 u102 102),Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5322 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2648 60),Z6114,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4027 u72 72),Z7581,(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1147 u88 88),(R Z4814 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2090 45),Z5448,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2982,Z6376,Z2982,Z2982⟩⟩,⟨⟨Z532,Z4232,(R Z7832 u64 64),Z532⟩,⟨Z1354,Z5082,Z1354,Z1354⟩,⟨(R u60 Z2250 60),Z5596,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,Z6578,Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),Z4396,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5202,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),Z5841,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3555,Z6770,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,Z7135,(R u65 Z126 65)⟩,⟨(R u24 Z1007 24),(R Z4704 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5347 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2757 u56 56),Z6160,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4132,Z7691,(R u103 Z345 103)⟩,⟨(R Z1198 u88 88),(R Z4838 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z5479 u102 102),Z2159,Z2159⟩,⟨(R u60 Z3009 60),Z6416,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,(R Z4276 u100 100),Z554,Z554⟩,⟨Z1385,(R Z5105 u100 100),Z1385,Z1385⟩,⟨(R u109 Z2314 109),(R Z5633 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z6638,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5226 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),Z5988,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,Z6839,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z6850,(R u1 Z8 1)⟩,⟨Z900,Z4462,Z900,Z900⟩,⟨(R u29 Z1508 29),Z5235,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),Z6002,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z139,Z3873,Z7161,Z139⟩,⟨Z1019,(R Z4755 u72 72),Z1019,Z1019⟩,⟨(R Z1788 u39 39),(R Z5358 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2775 120),Z6184,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4137,Z7702,(R u24 Z359 24)⟩,⟨(R u24 Z1204 24),(R (R Z4844 u72 72) u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2173,(R Z5501 u112 112),Z2173,Z2173⟩,⟨Z3045,Z6430,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4295 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1396,Z5113,Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R Z5653 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,Z6648,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z6927,(R u65 Z30 65)⟩,⟨Z932,(R Z4520 u102 102),Z932,Z932⟩,⟨(R u29 Z1556 29),Z5261,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),Z6036,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3980 u72 72),(R Z7292 u64 64),(R u1 Z200 1)⟩,⟨Z1065,(R (R Z4775 u72 72) u102 102),Z1065,Z1065⟩,⟨(R Z1839 u40 40),(R Z5388 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 Z2871 120),Z6238,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4166,(R Z7740 u64 64),(R Z480 u12 12)⟩,⟨(R u93 Z1286 93),(R (R Z4874 u72 72) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z5532 u100 100),Z2199,Z2199⟩,⟨(R u60 Z3072 60),Z6514,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4333 u102 102),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u60 Z1422 60),Z5141,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2336 45),(R (R Z5708 u100 100) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z6682,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,Z6994,(R u65 Z62 65)⟩,⟨Z979,(R Z4564 u100 100),Z979,Z979⟩,⟨(R u24 Z1611 24),(R Z5298 u112 112),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2603 113),Z6084,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z264,(R Z4006 u72 72),Z7516,Z264⟩,⟨Z1120,(R Z4799 u72 72),Z1120,Z1120⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5431,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2939 113),Z6284,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4204,(R Z7795 u64 64),(R u76 Z501 76)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨Z2237,(R Z5567 u112 112),Z2237,Z2237⟩,⟨Z3206,Z6552,Z3206,Z3206⟩⟩,⟨⟨(R Z694 u16 16),Z4374,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1461 u124 124),(R Z5178 u112 112),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z5759 u100 100) u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,Z6724,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,Z7096,(R u1 Z99 1)⟩,⟨(R u24 Z996 24),(R Z4616 u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5330 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z6130,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,(R (R Z4032 u72 72) u112 112),(R Z7596 u64 64),Z314⟩,⟨(R u24 Z1158 24),(R Z4820 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),Z5457,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),Z6386,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4247,Z7846,(R u76 Z539 76)⟩,⟨Z1359,Z5090,Z1359,Z1359⟩,⟨(R u76 Z2272 76),(R Z5603 u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3323,Z6588,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4414,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1492 93),Z5210,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z5958,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z6809,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z6867,(R u1 Z18 1)⟩,⟨Z908,(R Z4476 u100 100),Z908,Z908⟩,⟨(R u93 Z1528 93),Z5240,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),Z6010,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z160,Z3877,(R Z7169 u64 64),Z160⟩,⟨Z1029,(R (R Z4759 u72 72) u102 102),Z1029,Z1029⟩,⟨(R u103 Z1809 103),Z5366,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u63 Z2802 63),Z6196,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4145,Z7715,(R u1 Z420 1)⟩,⟨(R u24 Z1212 24),(R Z4852 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2177,(R Z5512 u102 102),Z2177,Z2177⟩,⟨(R Z3049 u124 124),Z6440,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4313,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1407,(R Z5118 u102 102),Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z5658 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z6658,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z6954,Z35⟩,⟨Z941,Z4529,Z941,Z941⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5268 u100 100) u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2575,Z6050,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),(R Z3986 u72 72),Z7363,(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R Z4782 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5403 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6252,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4171 u112 112),(R Z7753 u64 64),(R Z485 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R Z5537 u112 112),Z2212,Z2212⟩,⟨(R (R u60 Z3078 60) u64 64),Z6522,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),Z4345,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u60 Z1431 60),(R (R Z5148 u100 100) u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2361 109),(R Z5718 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3458,Z6692,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7017,(R u65 Z66 65)⟩,⟨Z983,(R (R Z4571 u100 100) u112 112),Z983,Z983⟩,⟨(R u80 Z1644 80),Z5314,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2613 113),Z6094,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,(R (R Z4012 u72 72) u100 100),Z7524,Z281⟩,⟨Z1140,(R (R Z4803 u72 72) u100 100),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5436,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u60 Z2957 60),Z6350,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z505,Z4212,Z7820,Z505⟩,⟨Z1342,Z5074,Z1342,Z1342⟩,⟨Z2241,(R Z5579 u112 112),Z2241,Z2241⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6560,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4378,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1473 29),Z5194,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5781 u100 100) u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3506,(R Z6730 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,Z7121,(R u1 Z103 1)⟩,⟨(R u24 Z1000 24),(R Z4656 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1727,(R Z5335 u112 112),Z1727,Z1727⟩,⟨(R u113 Z2708 113),Z6142,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z324 u39 39),Z4122,(R Z7617 u64 64),(R Z324 u39 39)⟩,⟨Z1186,(R Z4827 u72 72),Z1186,Z1186⟩,⟨Z2146,(R (R Z5464 u100 100) u102 102),Z2146,Z2146⟩,⟨Z2997,(R Z6398 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z544 76),Z4258,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1369,Z5095,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z5612 u100 100) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z6596,Z3328,Z3328⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4426,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1496 93),Z5215,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z5966,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,Z6829,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z6873 u64 64),(R u65 Z22 65)⟩,⟨Z923,(R Z4495 u112 112),Z923,Z923⟩,⟨(R u93 Z1532 93),(R Z5248 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),Z6018,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3881,Z7245,(R Z165 u12 12)⟩,⟨(R Z1036 u88 88),(R Z4766 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1822,(R (R Z5373 u100 100) u102 102),Z1822,Z1822⟩,⟨(R u120 Z2817 120),Z6208,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z459,(R Z4151 u100 100),(R Z7722 u64 64),Z459⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R (R Z4859 u72 72) u100 100) u102 102),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2184,Z5519,Z2184,Z2184⟩,⟨(R u60 Z3055 60),Z6494,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z600 76),Z4318,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨(R u109 Z2328 109),(R Z5674 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,Z6666,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z6966,(R u1 Z39 1)⟩,⟨Z960,(R Z4534 u112 112),Z960,Z960⟩,⟨(R u93 Z1580 93),(R Z5275 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6064,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,(R Z3992 u72 72),Z7390,Z247⟩,⟨Z1095,(R Z4787 u72 72),Z1095,Z1095⟩,⟨Z1934,Z5419,Z1934,Z1934⟩,⟨Z2893,Z6260,Z2893,Z2893⟩⟩,⟨⟨Z491,Z4192,(R Z7767 u64 64),Z491⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨Z2220,(R Z5545 u100 100),Z2220,Z2220⟩,⟨Z3158,(R Z6532 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4351 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1442 76),(R Z5155 u100 100),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2382,Z5732,Z2382,Z2382⟩,⟨Z3465,(R Z6700 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7029,(R u65 Z70 65)⟩,⟨Z988,(R Z4593 u102 102),Z988,Z988⟩,⟨Z1659,(R Z5318 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2617 113),Z6104,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4021 u72 72),(R Z7556 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1144 u88 88),(R (R Z4808 u72 72) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),Z5443,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2965,Z6366,Z2965,Z2965⟩⟩,⟨⟨Z525,(R Z4220 u102 102),(R Z7829 u64 64),Z525⟩,⟨Z1348,(R Z5078 u100 100),Z1348,Z1348⟩,⟨(R u60 Z2245 60),Z5591,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6568 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z741,(R Z4386 u102 102),Z741,Z741⟩,⟨(R u93 Z1484 93),(R Z5198 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R (R Z5802 u102 102) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,Z6746,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,Z7126,(R u65 Z117 65)⟩,⟨Z1004,Z4688,Z1004,Z1004⟩,⟨Z1736,(R Z5342 u100 100),Z1736,Z1736⟩,⟨Z2743,Z6150,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z342 103),Z4128,(R Z7631 u64 64),(R u103 Z342 103)⟩,⟨(R Z1195 u88 88),(R Z4832 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,(R Z5474 u102 102),Z2156,Z2156⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6410,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u76 Z548 76),Z4270,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1382,Z5102,Z1382,Z1382⟩,⟨(R u45 Z2306 45),(R (R Z5620 u102 102) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z6632,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4435 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z5978,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,Z6836,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,Z6894,(R u65 Z26 65)⟩,⟨Z927,(R Z4516 u100 100),Z927,Z927⟩,⟨(R u93 Z1536 93),(R Z5253 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2551 113),(R Z6026 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3886,Z7275,(R u76 Z181 76)⟩,⟨(R Z1040 u88 88),(R Z4771 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,(R Z5380 u100 100),Z1832,Z1832⟩,⟨(R u103 Z2829 103),Z6218,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z476,Z4161,(R Z7731 u64 64),Z476⟩,⟨Z1254,(R (R Z4866 u72 72) u100 100),Z1254,Z1254⟩,⟨Z2188,Z5525,Z2188,Z2188⟩,⟨(R u60 Z3062 60),Z6506,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4326,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1415,(R Z5133 u112 112),Z1415,Z1415⟩,⟨(R u45 Z2332 45),Z5691,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3422,Z6676,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z6986,(R u1 Z43 1)⟩,⟨Z969,Z4546,Z969,Z969⟩,⟨(R u93 Z1591 93),(R Z5283 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z6076,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z259,(R Z4000 u72 72),Z7494,Z259⟩,⟨(R u24 Z1107 24),(R Z4792 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1948 u40 40),Z5424,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2927 113),Z6274,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4198,Z7780,(R u76 Z497 76)⟩,⟨Z1323,Z5062,Z1323,Z1323⟩,⟨Z2230,(R Z5553 u102 102),Z2230,Z2230⟩,⟨(R (R Z3182 u61 61) u64 64),Z6544,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4364,Z671,Z671⟩,⟨Z1450,(R Z5163 u102 102),Z1450,Z1450⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5741,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3493,(R Z6710 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z7057,(R u1 Z89 1)⟩,⟨Z992,(R (R Z4602 u102 102) u112 112),Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5325,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2651 u56 56),Z6118,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z300,(R Z4028 u72 72),Z7582,Z300⟩,⟨Z1148,(R Z4815 u72 72),Z1148,Z1148⟩,⟨Z2107,(R Z5449 u112 112),Z2107,Z2107⟩,⟨Z2989,Z6378,Z2989,Z2989⟩⟩,⟨⟨(R Z534 u12 12),(R Z4234 u112 112),Z7835,(R Z534 u12 12)⟩,⟨Z1355,(R Z5083 u112 112),Z1355,Z1355⟩,⟨Z2253,(R Z5598 u100 100),Z2253,Z2253⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨Z750,Z4400,Z750,Z750⟩,⟨(R u93 Z1488 93),(R Z5203 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),(R Z5845 u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3559,Z6799,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R Z7144 u64 64),(R u65 Z127 65)⟩,⟨(R u24 Z1008 24),(R Z4751 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5350,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2762 120),(R Z6168 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4133,Z7694,(R u103 Z346 103)⟩,⟨(R Z1199 u88 88),(R (R Z4839 u72 72) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R Z5489 u112 112),Z2160,Z2160⟩,⟨(R u63 Z3011 63),Z6422,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z555,(R Z4280 u102 102),Z555,Z555⟩,⟨Z1388,(R Z5106 u102 102),Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z5636,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z6640,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4448,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5228,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),Z5990,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z6841,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41895 ok41895)
