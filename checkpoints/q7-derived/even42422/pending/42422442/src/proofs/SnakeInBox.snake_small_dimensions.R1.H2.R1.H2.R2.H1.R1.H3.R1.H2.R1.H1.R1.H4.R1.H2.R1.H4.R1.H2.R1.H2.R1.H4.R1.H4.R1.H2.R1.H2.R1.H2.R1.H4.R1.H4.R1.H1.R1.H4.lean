import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s33782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783927) (lf 9002947946860493013028) (lf 57349)) (node (lf 1269899) (lf 878296495001272336) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 6715389545532692463640) (lf 4362575917) (lf 4362575917)) (node (lf 12691760790363645214744) (lf 1098963530759962638) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13355835527) (lf 3162371) (lf 1153030364848652358) (lf 13355835527)) (node (lf 2617548809) (lf 900805692213452828) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172896167502018) (lf 7084360458003596869660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 1107982275759226928) (lf 843877) (lf 843877))) (node (node (lf 7527046286980775231620) (lf 3408175) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 963877535526600768) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 8855301942174068244526) (lf 13758980235) (lf 13758980235)) (node (lf 7584161865) (lf 8560226073697495678984) (lf 7584161865) (lf 7584161865))) (node (node (lf 46731190542357) (lf 3293529) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 6715317483540607893520) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 7896161336625625464904) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084202545) (lf 9445525680646158417940) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1204359) (lf 2105577) (lf 7674638259462424887334) (lf 1204359)) (node (lf 532509) (lf 963849490866397200) (lf 532509) (lf 532509)) (node (lf 4362592303) (lf 9371729699350954491928) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 747682760361295894) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432581) (lf 3211529) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181033515) (lf 1144003926019784732) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 7896107269240841109532) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 1062958374113345606) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 3359035) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719405) (lf 1144024269602144328) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 9371810779537410097204) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8781388846397831544844) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 9371720687753653223440) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 108862054031430) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 9076590800270807924758) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630618117) (lf 141304358887615) (lf 882802289893998640) (lf 4630618117)) (node (lf 6510092313) (lf 783709902542848024) (lf 6510092313) (lf 6510092313)) (node (lf 1581121) (lf 8265006119719660945432) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 882795697320525860) (lf 1810645) (lf 1810645))) (node (node (lf 11476770955) (lf 3277077) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 1080971124496269356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 7527082324569524437036) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473609) (lf 3293509) (lf 3288473609) (lf 3288473609)) (node (lf 4362477585) (lf 1080980466318344259) (lf 4362477585) (lf 4362477585)) (node (lf 16040730767) (lf 7896107283534492270646) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 8560027918612425900046) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838659591) (lf 3457393) (lf 5838659591) (lf 5838659591)) (node (lf 135801968320663) (lf 7379562399781945344016) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 1107970729612066824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818463007429755056) (lf 9076545771971115532324) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1006706695) (lf 17249067201) (lf 9445804919216218685488) (lf 1006706695)) (node (lf 1026919682631049378) (lf 1008895936929988632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 9371900836136794882072) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 936839992360697894) (lf 2089183) (lf 2089183))) (node (node (lf 112709673787531) (lf 3227941) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486540) (lf 1144013272338382900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 8265060173910305767468) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 6494001586253917896712) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638247921714299016) (lf 3178833) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1080961229026328720) (lf 1144046255204073539) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843385361) (lf 8265060184905422045248) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 6493992585651732906004) (lf 16175194287) (lf 16175194287))) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 9371909838938003128336) (lf 516139) (lf 516139)) (node (lf 1108007568553951430) (lf 1107970729880502284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007253) (lf 8707745998485074772004) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 548871) (lf 140204310323415) (lf 1062939679261392932) (lf 548871)) (node (lf 10478164998020038557708) (lf 810737552788455440) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094009373) (lf 7895981166252251250712) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 792718756500865044) (lf 761931) (lf 761931))) (node (node (lf 7305658333200028598407) (lf 3227907) (lf 9076861048134287851600) (lf 7305658333200028598407)) (node (lf 7046750217) (lf 954852741669879836) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172895966150788) (lf 9371756723147742019612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843811) (lf 891820486613844036) (lf 843811) (lf 843811))) (node (node (lf 3154239499) (lf 3162419) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 1008913531800387648) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921925) (lf 9371846805035894243374) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257865) (lf 1098953083654438920) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950764785684) (lf 7822122127965194256400) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 132506252353681) (lf 8265105225299742343240) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186161) (lf 6493992586751244533782) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1335435) (lf 16443613405) (lf 9002803832771928522790) (lf 1335435)) (node (lf 794649) (lf 1008913528579162128) (lf 794649) (lf 794649)) (node (lf 516151) (lf 8855247886883911794712) (lf 516151) (lf 516151)) (node (lf 999920077649821850) (lf 891797948437413910) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 684626317392527492) (lf 3178765) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 864785697394393132) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7822338307344378200092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1062963871671484496) (lf 1876069) (lf 1876069))) (node (node (lf 1140973577) (lf 3506491) (lf 1140973577) (lf 1140973577)) (node (lf 4362477615) (lf 1008918477656555596) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 7822338320538517733428) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 882782498684698636) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6641530511650192507012) (lf 3228009) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578662) (lf 8264925050528321617936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51132995510293) (lf 698140414741495816) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856721) (lf 8560181045397803286550) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 9463472261) (lf 1153061708313116862) (lf 891809489148756016) (lf 9463472261)) (node (lf 319523) (lf 819738699561877528) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 7822320290746845429784) (lf 12953575601) (lf 12953575601)) (node (lf 1810589) (lf 90170356072484) (lf 1810589) (lf 1810589))) (node (node (lf 24740957888523) (lf 3326231) (lf 24740957888523) (lf 24740957888523)) (node (lf 95119232770189) (lf 954858784151855150) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 8264961094718503436332) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 1108015261108060268) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3227975) (lf 79724190736521) (lf 79724190736521)) (node (lf 91882494649641645491191824) (lf 1008923977362178134) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1071971074081079438) (lf 8265105215404137693238) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574767) (lf 9445471634152094990350) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879251) (lf 3277173) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499317) (lf 8265006115321614434320) (lf 1499317) (lf 1499317)) (node (lf 1098999269653250196) (lf 698140415009931276) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543626759) (lf 141304358904033) (lf 891820484265033796) (lf 1543626759)) (node (lf 1368103) (lf 1143997876692082712) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 8855446045267516456984) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288977) (lf 1071947981182058534) (lf 6510288977) (lf 6510288977))) (node (node (lf 95117487743109) (lf 3260711) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 1008906383028650038) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 8265105209906579554348) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 7305703361494888349704) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 6641512492847125954576) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078722576) (lf 8265096213702441074752) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718439) (lf 738671708655091732) (lf 17114718439) (lf 17114718439))) (node (node (lf 48929945346057) (lf 3441023) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 6346382606463792283672) (lf 1564861) (lf 1564861)) (node (lf 1108007568553853078) (lf 738675560569667598) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443416757) (lf 9445615761434799013924) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548883) (lf 16577896681) (lf 1153011673150980132) (lf 548883)) (node (lf 990895282651873428) (lf 864780748316999696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 6641611576436974796824) (lf 12685058221) (lf 12685058221)) (node (lf 1007691) (lf 85222083985428) (lf 1007691) (lf 1007691))) (node (node (lf 1140924421) (lf 3318163) (lf 1099005860212703320) (lf 1140924421)) (node (lf 7046832137) (lf 963856087936163868) (lf 7046832137) (lf 7046832137)) (node (lf 12027736542807803314182) (lf 7379562406379015110684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876163) (lf 1062957274601717828) (lf 1876163) (lf 1876163))) (node (node (lf 9731956875) (lf 3473717) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 1144019866924638272) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 8855446057362144362542) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058213) (lf 6420241635954756255760) (lf 12685058213) (lf 12685058213)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 111225344864161882050265136) (lf 738672808166719510) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 7158066364012550996100) (lf 140753327849660) (lf 891803991590617126) (lf 7158066364012550996100)) (node (lf 1946361873) (lf 1143993478645571600) (lf 1946361873) (lf 1946361873)) (node (lf 1040447) (lf 7527091320773662916632) (lf 1040447) (lf 1040447)) (node (lf 6241820749) (lf 1062934734277804054) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803498022609028) (lf 3326221) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403964941) (lf 918841537910636588) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 8265105201110486532124) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 127553751547992) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435957263) (lf 3408193) (lf 5435957263) (lf 5435957263)) (node (lf 62126769446959) (lf 1144026463994478659) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 8855401024664405458996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 6051198666989325418510) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 7822230214356251344912) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 882790748243132424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 9076861016248450646038) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10000375941) (lf 70927023743041) (lf 9445669811227397324848) (lf 10000375941)) (node (lf 1368227) (lf 900809545872900120) (lf 1368227) (lf 1368227)) (node (lf 17248559281) (lf 9371846792941266337816) (lf 17248559281) (lf 17248559281)) (node (lf 8523604055) (lf 1098968479434702884) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957888517) (lf 3359007) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304007577765) (lf 1008913530592428078) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 666607517547266056) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 3408201) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783057) (lf 1144031961552699459) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 7527172407557188288576) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 8560172033800502018062) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 819738705199775878) (lf 3211639) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953493657) (lf 8855337954478412857360) (lf 12953493657) (lf 12953493657)) (node (lf 65426915254343) (lf 882790748511567884) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8781442902787499622436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764917767) (lf 2105569) (lf 8560226106682844512324) (lf 4764917767)) (node (lf 127005875364007) (lf 878297595318222876) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 7084324429206577840156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 882802294390292528) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552868493) (lf 3522857) (lf 112711552868493) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 900825489529700416) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 936859236700815496) (lf 8264952088618760306734) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 7526956208386795044880) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948557) (lf 8855401031261475225664) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 9076536755975767752724) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972893705) (lf 3342721) (lf 5972893705) (lf 5972893705)) (node (lf 1564851) (lf 7084252369413516525592) (lf 1564851) (lf 1564851)) (node (lf 48934106603545) (lf 882790748645785614) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 8707755005684329529380) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1204357) (lf 2023657) (lf 9445777891021384646692) (lf 1204357)) (node (lf 4228046863) (lf 918813493921603600) (lf 4228046863) (lf 4228046863)) (node (lf 1548461) (lf 7822203197156533583896) (lf 1548461) (lf 1548461)) (node (lf 1810635) (lf 1098963531162615828) (lf 1810635) (lf 1810635))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 9076897092324469669996) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1008913529384468508) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 8265006121918684200988) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1153029267149291588) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3424567) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 963880282359513160) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 7527136372163099492404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 7305649320498383061004) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 3490145) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443154581) (lf 7822194185559232315408) (lf 16443154581) (lf 16443154581)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 9002749780780306956310) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483101701) (lf 115457138711704186634616894) (lf 9445777892120896274470) (lf 2483101701)) (node (lf 6509797393) (lf 878287699444989976) (lf 6509797393) (lf 6509797393)) (node (lf 12819292335) (lf 7379562404179991855128) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037))) (node (node (lf 5033271307) (lf 3260687) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 1008900885470511148) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 7084333445201925619756) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 135250333057112) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3178821) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703085) (lf 1008922875703066708) (lf 7583703085) (lf 7583703085)) (node (lf 14966988999) (lf 7527136373262611120182) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823917) (lf 7231862345302922264590) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 3285391) (lf 5838675991) (lf 5838675991)) (node (lf 12819292311) (lf 7084369458605781860368) (lf 12819292311) (lf 12819292311)) (node (lf 134704470319301) (lf 1044920334828765192) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014928) (lf 7674593222366639472676) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13221666949) (lf 1729453182927241280) (lf 9003056039848619868208) (lf 13221666949)) (node (lf 3557138469) (lf 918841536568459288) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 9371864807339775852568) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 792724804284579878) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 900827139937992756) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485861384) (lf 8265042159511796252716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 7674584199774221926408) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559501) (lf 3440973) (lf 114910844559501) (lf 114910844559501)) (node (lf 132504104607917) (lf 1080987068958376032) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 8855337980866691924032) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 6051207677487115059220) (lf 16175194343) (lf 16175194343))) (node (node (lf 963870386017198214) (lf 3342711) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105565331554456) (lf 8855355968876922372112) (lf 105565331554456) (lf 105565331554456)) (node (lf 103366625961301253300994070) (lf 1044920335097200652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007283) (lf 7305793448880598712356) (lf 2007283) (lf 2007283)))) (node (node (node (lf 11208302727) (lf 17248952545) (lf 9076861041537218084932) (lf 11208302727)) (node (lf 1035923583015338118) (lf 864780749122306076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 8264916049926136627228) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 1044931880975925296) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 6346382602072256233604) (lf 3457325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 954868685058244672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249731208) (lf 7379562416274619760686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781927) (lf 7674737322161552801800) (lf 16577781927) (lf 16577781927))) (node (node (lf 29138736029715) (lf 3539287) (lf 29138736029715) (lf 29138736029715)) (node (lf 8929043885775664726162) (lf 8855121781696298680336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027399313) (lf 9372026958916594040896) (lf 14027399313) (lf 14027399313)) (node (lf 70926084202601) (lf 8781397857995132813332) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268876937) (lf 702640711203520528) (lf 10268876937) (lf 10268876937)) (node (lf 1466523) (lf 7895909108658213191704) (lf 1466523) (lf 1466523)) (node (lf 53332287332377) (lf 85221681332238) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 936838888352776228) (lf 16577880279) (lf 16577880279)))))) (node (node (node (node (node (lf 90117) (lf 16577781975) (lf 9076734923155465437220) (lf 90117)) (node (lf 1286173) (lf 783715955024183312) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 7084324427007554584600) (lf 4362575901) (lf 4362575901)) (node (lf 12691792317210438467608) (lf 698140415546802196) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 11208417415) (lf 3187075) (lf 9445777909713082318918) (lf 11208417415)) (node (lf 7046750245) (lf 900827138327379996) (lf 7046750245) (lf 7046750245)) (node (lf 7822338331541218279556) (lf 7379508363183486566428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 1153018272033013808) (lf 876645) (lf 876645))) (node (node (lf 7527046286980976582788) (lf 3440943) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015240155279) (lf 1008911876090232867) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925323) (lf 9371810776238875213870) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 1044909887320686600) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801155093) (lf 3342681) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 7084252365015470014480) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579089) (lf 8265096218100487585864) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 1044916484390453268) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335431) (lf 140753999134952) (lf 792724799788285990) (lf 1335431)) (node (lf 794653) (lf 963877532305375248) (lf 794653) (lf 794653)) (node (lf 532543) (lf 7084360455804573614104) (lf 532543) (lf 532543)) (node (lf 1728715) (lf 792718756635082774) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3227913) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745468587) (lf 1144000075715338268) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 8265042150715703230492) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 114359611883600) (lf 1990851) (lf 1990851))) (node (node (lf 1140973581) (lf 3391803) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622125) (lf 954875276826345507) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 7527172400960118521908) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 792710506137124876) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516339626117) (lf 3342691) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 7084333429808762830864) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 698134917183275016) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074417) (lf 9445525681745670045718) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 2483200005) (lf 1153061708850118878) (lf 8560172052492199690288) (lf 2483200005)) (node (lf 6510092305) (lf 810737553325326360) (lf 6510092305) (lf 6510092305)) (node (lf 8657575997) (lf 8855301930079440338968) (lf 8657575997) (lf 8657575997)) (node (lf 14832803997) (lf 891802896575283236) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624254603) (lf 3326229) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1144008874291871788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1153049058358591592) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957257) (lf 3342661) (lf 5435957257) (lf 5435957257)) (node (lf 7583834161) (lf 1144030862041055299) (lf 7583834161) (lf 7583834161)) (node (lf 16040648847) (lf 8265042165009354391606) (lf 16040648847) (lf 16040648847)) (node (lf 15906480301) (lf 8707601871202370748430) (lf 15906480301) (lf 15906480301))) (node (node (lf 5838921751) (lf 3482023) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7527136352371890192400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 1153006725885853704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1990771) (lf 9445480653445977653284) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543577607) (lf 17249067249) (lf 9445831940813982957616) (lf 1543577607)) (node (lf 1026915284114751620) (lf 1008889885857701912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 8265105198911463276568) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 91269867700262) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3309861) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 864791194952532022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 8855355984270085161004) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 747672310840082440) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256140) (lf 3211601) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8855301943827497320592) (lf 5756068777307456864272) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192721) (lf 8855355995265201438784) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 7231862348601457147924) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945346069) (lf 3359103) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 8855446040869469945872) (lf 417835) (lf 417835)) (node (lf 999917328870719638) (lf 1153006726154289164) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007221) (lf 8781532974780047196196) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 155659) (lf 140204310192311) (lf 1071946878650351652) (lf 155659)) (node (lf 103914386137229) (lf 810727102260609040) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 8264916047727113371672) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 882790749048438804) (lf 778323) (lf 778323))) (node (node (lf 1122313) (lf 3260675) (lf 9445795929609149972560) (lf 1122313)) (node (lf 3288637449) (lf 954848888547205148) (lf 3288637449) (lf 3288637449)) (node (lf 1630279) (lf 7084369465202851627036) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 936856485035114564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239495) (lf 3375413) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 1080969474624847936) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 7822338317239982850094) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 9445777875628221857800) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980732527781374738436) (lf 3473755) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716799950764670996) (lf 7895909104260166680592) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8855446076609772716176) (lf 8855446071655795523656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 70926084153425) (lf 7231862349700968775702) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1597579) (lf 140753864851676) (lf 9445525690541763067942) (lf 1597579)) (node (lf 532497) (lf 1080943082922860560) (lf 532497) (lf 532497)) (node (lf 8523341879) (lf 9371756720948718764056) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 936833944711200790) (lf 6510321749) (lf 6510321749))) (node (node (lf 900799099506311300) (lf 3195149) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 864785690951942188) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 8265060165114212745244) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1071971070926241872) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3522875) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 1008918473160097859) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177963) (lf 891789697939456012) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822122132367603810436) (lf 3260777) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503578646) (lf 8855220860888101011472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 738675560167014408) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 936831191771381782) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10000343173) (lf 1148553160883421374) (lf 8560181059691454447664) (lf 10000343173)) (node (lf 352291) (lf 864780748853870616) (lf 352291) (lf 352291)) (node (lf 141300197744817) (lf 7896107267041817853976) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957921293) (lf 3391773) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 954870335063883822) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 7379562415175108132908) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1108016360619688046) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 3260743) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 1080981565829988419) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159822) (lf 9371909859828724056118) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 7231916388498450808846) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834823) (lf 3309941) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953510041) (lf 8855301925681393827856) (lf 12953510041) (lf 12953510041)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 792723700276658212) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617368583) (lf 141304358904001) (lf 8560181070686570725444) (lf 2617368583)) (node (lf 3691372583) (lf 774708756574732316) (lf 3691372583) (lf 3691372583)) (node (lf 55531042086981) (lf 9371954879332323426328) (lf 55531042086981) (lf 55531042086981)) (node (lf 8657838169) (lf 1098969578946330662) (lf 8657838169) (lf 8657838169))) (node (node (lf 112709673787525) (lf 3309863) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 1008906378532118582) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 8855446056262632734764) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 792708307113869320) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 6715299469142098378768) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 8855392024062220468288) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203773452463) (lf 8560027921910960783380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677893641) (lf 3473791) (lf 1677893641) (lf 1677893641)) (node (lf 1548467) (lf 6420169582758764707864) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 738668412469018638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023669) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 864770297789153296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 6715398552731947221016) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770111562) (lf 1044920335634071572) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1677860873) (lf 3326211) (lf 1108015258624950360) (lf 1677860873)) (node (lf 1333122667527847972) (lf 963877533110681628) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 98531217821732469624815622) (lf 7527136358968959959068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387271) (lf 3506485) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 918844280247222307) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 9371954891426951331886) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 6051207673089068548108) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 3375457) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058197) (lf 7084324422609508073488) (lf 12685058197) (lf 12685058197)) (node (lf 16309199059) (lf 8265105231896812109908) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991998988336) (lf 8560027923010472411158) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1089541) (lf 134156258083004) (lf 936839987864404006) (lf 1089541)) (node (lf 4362313753) (lf 1144021517400522768) (lf 4362313753) (lf 4362313753)) (node (lf 12953575607) (lf 8264961083723387158552) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 1071941933532561430) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3162383) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 954857684640227372) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 8855446047466539712540) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 129752774836312) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398543) (lf 3473729) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695688721) (lf 963886874261880867) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854107422429315212) (lf 8855446060660679245876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 6051207674188580175886) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957885309060) (lf 3342701) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388647) (lf 8264952072126085890064) (lf 12282388647) (lf 12282388647)) (node (lf 102762974708232082422267924) (lf 891797947497889800) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419314385) (lf 6494001601647080685604) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11074117765) (lf 70927023611969) (lf 1044931877553242160) (lf 11074117765)) (node (lf 1400995) (lf 900803493190197272) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 7822338305145354944536) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 778327) (lf 1107975678689460260) (lf 778327) (lf 778327))) (node (node (lf 42334217805837) (lf 3408159) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1144009973803499566) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745161) (lf 8855301941074556616748) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 675614716802023432) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559503) (lf 3539273) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607919) (lf 1144031966183538774) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 7822320312737077985344) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 8560181040999756775438) (lf 16175194347) (lf 16175194347))) (node (node (lf 963853893275631750) (lf 3252619) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581237) (lf 9371846788543219826704) (lf 1581237) (lf 1581237)) (node (lf 48934106488855) (lf 891797947766325260) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675403390463279188) (lf 9002803831672416895012) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4765048839) (lf 2105537) (lf 1044942872669519940) (lf 4765048839)) (node (lf 127005338427527) (lf 810737553593761820) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 7379472334386467536924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474257) (lf 891809493645049904) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049477) (lf 3375405) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 900825483422752832) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 7084369475098456277038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 7822104113566684741648) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 9371909865326282195008) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 9445471637450629873684) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 734170311808974864) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 7379400274593406222360) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 882783600545136654) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390102) (lf 8781541981979301953572) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1335429) (lf 17248985321) (lf 9003074047650059616292) (lf 1335429)) (node (lf 1288081174635397134) (lf 918841536031588368) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1548445) (lf 7895990173451506008088) (lf 1548445) (lf 1548445)) (node (lf 1810587) (lf 1107970730417373204) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432583) (lf 3514795) (lf 9445840980998586548332) (lf 84122371432583)) (node (lf 3154485291) (lf 1080953531236483100) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 8855301932278463594524) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 936857584546742342) (lf 1892515) (lf 1892515))) (node (node (lf 11745222791) (lf 3473719) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715618958) (lf 963880284506996808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 7822284277342989189172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 7674584201973245181964) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 7895981161854204739600) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 9371954913417183887446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363565) (lf 9076536757075279380502) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630585349) (lf 115457138711704186097745982) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 6510092317) (lf 774708756306296856) (lf 6510092317) (lf 6510092317)) (node (lf 17114325175) (lf 7527136356769936703512) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 747687706351681572) (lf 1843421) (lf 1843421))) (node (node (lf 2885804043) (lf 3326223) (lf 2885804043) (lf 2885804043)) (node (lf 90671650296583557193433100) (lf 1008900880973979692) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 7527055302971760164908) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 1062977065811017832) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288473613) (lf 3195205) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1008922871206674499) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730823) (lf 7822284278442500816950) (lf 16040730823) (lf 16040730823)) (node (lf 16175177933) (lf 7305649321597894688782) (lf 16175177933) (lf 16175177933))) (node (node (lf 47832447000599) (lf 3342703) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282290327) (lf 7379517363785671557136) (lf 12282290327) (lf 12282290327)) (node (lf 134705007206597) (lf 1062934733338279944) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 747687704002871332) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221798021) (lf 2105599) (lf 9445777897618454413360) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 954852741401444376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 7896161310237346398232) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 792724802137096230) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000834017453136398098436) (lf 3244321) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 954862082686738484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 8855337969871575646252) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 738665111585325064) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559497) (lf 3457357) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030833297) (lf 1144037461594194016) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 9371846814931498893376) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 6124994653782087483412) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870385950048390) (lf 3449251) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 8855391997673941401616) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151126) (lf 1062934733606715404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662549) (lf 7674728330355460833316) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355786375) (lf 17248952513) (lf 936857580050448454) (lf 13355786375)) (node (lf 1035927981061849222) (lf 864776894858919964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 7084333436405832597532) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 1062946279485440048) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7526974222789667537028) (lf 3506477) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524510375) (lf 954868679756505152) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 7527136368864564609070) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 891787498916200456) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 3178841) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 9371630615761105649680) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 7822338331533634011208) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 8560081965106489327636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84122707067016) (lf 878287698908119056) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 8264843990133075312664) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 1044920335231418382) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577880247) (lf 8560226089090658467876) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 155653) (lf 16577650871) (lf 9445669804630327558180) (lf 155653)) (node (lf 1946329101) (lf 783705504496336912) (lf 1946329101) (lf 1946329101)) (node (lf 4094074925) (lf 7379472332187444281368) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210304249880) (lf 738675560972320788) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 13355901063) (lf 3195139) (lf 9076861042636729712710) (lf 13355901063)) (node (lf 3288653833) (lf 918820090991370268) (lf 3288653833) (lf 3288653833)) (node (lf 8412634141899923931268) (lf 8264952078723155656732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 1153018270221033520) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 1008911880586788928) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663115) (lf 8265042160611307880494) (lf 1663115) (lf 1663115)) (node (lf 16175145191) (lf 1062924286098604040) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465157) (lf 3359067) (lf 29139004465157) (lf 29139004465157)) (node (lf 11363464594523139899412) (lf 7379400270195359711248) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709085524113) (lf 8855392028460266979400) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084186217) (lf 9076861015148939018260) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1597575) (lf 1040507) (lf 8560081975002093977638) (lf 1597575)) (node (lf 204817) (lf 1008895936393117712) (lf 204817) (lf 204817)) (node (lf 8523358271) (lf 7379508360984463310872) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 882790749182656534) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3260681) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 783720904101576748) (lf 11611234443) (lf 11611234443)) (node (lf 15503777927) (lf 8855337961075482624028) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 114357464399952) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 3440955) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 954875276826345539) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323533) (lf 7822320306140008218676) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 9002803818478277361676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670533) (lf 3178857) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 7379481334988652527632) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 698136016694919176) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363505) (lf 7305793441184017317910) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4630683653) (lf 1153061708850118846) (lf 9076680886557006659632) (lf 4630683653)) (node (lf 10625756967207180632080) (lf 810731500307120152) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 8657575985) (lf 9371810764144247308312) (lf 8657575985) (lf 8657575985)) (node (lf 1810637) (lf 936838892849070116) (lf 1810637) (lf 1810637))) (node (node (lf 7453250302387237781643) (lf 3162391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 864786796906020910) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 7896017206044386557996) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3162439) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703057) (lf 1008923975214694486) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065159878) (lf 9371846809433940754486) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855504637150434525356) (lf 8781388847497343172622) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546404981246148614) (lf 3178869) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953510069) (lf 7822284257551779889168) (lf 12953510069) (lf 12953510069)) (node (lf 1098995421161226388) (lf 698136016963354636) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913395) (lf 7231916400593078714404) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617319431) (lf 17249067233) (lf 9445840948013237714992) (lf 2617319431)) (node (lf 1026919682161262724) (lf 1008913529116033048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 8855401009271242670104) (lf 1728707) (lf 1728707)) (node (lf 8657838173) (lf 1044926383417786406) (lf 8657838173) (lf 8657838173))) (node (node (lf 112710479093899) (lf 3326245) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488437388) (lf 900827140072210486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 7896161321232462676012) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 9445480638052814864392) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256136) (lf 3244369) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1080969475564880016) (lf 6346364587667236257808) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12396644407632368042000) (lf 9371864829330008408128) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203773485231) (lf 7305649324896429572116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910025) (lf 3383707) (lf 1677910025) (lf 1677910025)) (node (lf 1007659) (lf 9371954874934276915216) (lf 1007659) (lf 1007659)) (node (lf 1108007568553951382) (lf 698139315632504846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 9002893903664964468772) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 286731) (lf 9372058511608756486326) (lf 1098968476817227812) (lf 286731)) (node (lf 846763051944411276) (lf 819744752043212816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 8855211858086892765208) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 891797948303196180) (lf 778315) (lf 778315))) (node (node (lf 1140924423) (lf 3285391) (lf 1062977062656868440) (lf 1140924423)) (node (lf 7046832165) (lf 954870333855924252) (lf 7046832165) (lf 7046832165)) (node (lf 12027736550504451858498) (lf 7379517370382741323804) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 107762542116932) (lf 1892581) (lf 1892581))) (node (node (lf 9961448974183116652550) (lf 3391797) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 1080969471201927232) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 8265060175009817395246) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 9076861008551869251592) (lf 16175145161) (lf 16175145161))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170917) (lf 8264843985735028801552) (lf 12148170917) (lf 12148170917)) (node (lf 1728595) (lf 9371954905720602493000) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7305649325995941199894) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335443) (lf 140753864851644) (lf 882796792335859750) (lf 1335443)) (node (lf 794641) (lf 1080971122617221136) (lf 794641) (lf 794641)) (node (lf 516143) (lf 7084369463003828371480) (lf 516143) (lf 516143)) (node (lf 6510321741) (lf 85222218203158) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803497552822404) (lf 3244301) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 900827139401121836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 7896161312436369653788) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 1098992668690514000) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3350935) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703087) (lf 1008918479804039244) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 7896161325630509187124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 1044912086343942156) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957885309074) (lf 3309929) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11437512780695877238806) (lf 7084360451406527102992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632900) (lf 747682759421771784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 1044917583902081046) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11074084997) (lf 2105473) (lf 936845485422542896) (lf 11074084997)) (node (lf 417827) (lf 864774695835664408) (lf 417827) (lf 417827)) (node (lf 12953559217) (lf 8265042148516679974936) (lf 12953559217) (lf 12953559217)) (node (lf 8523620447) (lf 1062939682415673380) (lf 8523620447) (lf 8523620447))) (node (node (lf 42333143965709) (lf 3440925) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 1008901984982138926) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333810761) (lf 7527136367765052981292) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 6051162634893771505672) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059469) (lf 3293511) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524526737) (lf 1080981571400237142) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978771065127054) (lf 8855446061760190873654) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438291503) (lf 8781442890692871716878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879239) (lf 3342709) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581239) (lf 9371810759746200797200) (lf 1581239) (lf 1581239)) (node (lf 48934106587159) (lf 747682759690207244) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 8560081973902582349860) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4764852231) (lf 141304358772929) (lf 9445624786226239815748) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 878296495806578716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 9372026936926361485336) (lf 46734412128261) (lf 46734412128261)) (node (lf 8657838161) (lf 1107976778201088038) (lf 8657838161) (lf 8657838161))) (node (node (lf 95118293082253) (lf 3326247) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 1008913531129298998) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 9371954890327439704108) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 8560081958509419560968) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 7084234350616960499728) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 9371900858127027437632) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 8707601874500905631764) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 1548459) (lf 6641530511643681980440) (lf 1548459) (lf 1548459)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 891802892078989348) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 1106053) (lf 17249001705) (lf 9003056033251550101540) (lf 1106053)) (node (lf 8117414155484147122316) (lf 878307490117713936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 7084333434206809341976) (lf 1548469) (lf 1548469)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037))) (node (node (lf 4899086345) (lf 3350935) (lf 9076861061328427384936) (lf 4899086345)) (node (lf 1333122666856742920) (lf 1008895937198424092) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12027736550504384708614) (lf 7822284264148849655836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 1098986071620747332) (lf 1925351) (lf 1925351))) (node (node (lf 9731956871) (lf 3359031) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 918844286085726280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 6125057699778824273932) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148056213) (lf 7379472327789397770256) (lf 12148056213) (lf 12148056213)) (node (lf 14295916691) (lf 9371909876321398472788) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991730552880) (lf 8707601875600417259542) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 872488965) (lf 2089087) (lf 8560226090190170095654) (lf 872488965)) (node (lf 6509797401) (lf 734172511369134104) (lf 6509797401) (lf 6509797401)) (node (lf 12953575599) (lf 8855256894083166552088) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1098963531296833558) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3211535) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 963864884028997667) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 9371954881531346681884) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 130852286480472) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140957193) (lf 3522881) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 963886874261880899) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 9371954894725486215220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 6125057700878335901710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 8855247882485865283600) (lf 12282388631) (lf 12282388631)) (node (lf 102762974726246480931749908) (lf 936833943771676680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419314353) (lf 7231871364596804927524) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13221601413) (lf 70926084087873) (lf 1062946276331159600) (lf 13221601413)) (node (lf 1466531) (lf 900827138058944536) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 7896125281440327368728) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 1153011674963247140) (lf 1040479) (lf 1040479))) (node (node (lf 80999653353768227677749252) (lf 3440927) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 864790095440904244) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754491495030974873608) (lf 7527172396562072010796) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316510998665) (lf 3375437) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849681) (lf 1080987066810892384) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418185) (lf 7896107289032050409536) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 1044913185855569934) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386017198226) (lf 3277175) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1482905) (lf 7822338300747308433424) (lf 1482905) (lf 1482905)) (node (lf 65426915254295) (lf 936833944040112140) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279156) (lf 9076590807967389319204) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 9597689991) (lf 17248952545) (lf 1062957271447437380) (lf 9597689991)) (node (lf 819750800901554310) (lf 810733699330375708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 7527046286976412385308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942032) (lf 936845489918836784) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093893) (lf 3391789) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 900827140743299136) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044945627757707400) (lf 7896026214343152943150) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 882780299661443080) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 7895891089861657165840) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 8855446067257749012544) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 6494001592850987663380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893333) (lf 684626312694005776) (lf 10268893333) (lf 10268893333)) (node (lf 1564827) (lf 7526974227183351070744) (lf 1564827) (lf 1564827)) (node (lf 53332287348761) (lf 891797947900542990) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798700558169410289718) (lf 9002902910864219226148) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597573) (lf 2105589) (lf 9076861023945032040484) (lf 1597573)) (node (lf 237593) (lf 954842291477438480) (lf 237593) (lf 237593)) (node (lf 1564735) (lf 8264925054926368129048) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020251147) (lf 1080949679992627228) (lf 3020251147) (lf 3020251147)) (node (lf 127008023060679) (lf 9371810766343270563868) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 108862053744710) (lf 1990891) (lf 1990891))) (node (node (lf 783705509597364358) (lf 3506487) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 1008916280780783688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 8265006135112823734324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 738667310608580620) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525703317) (lf 3162467) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 8264916043329066860560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 9372026971011221946454) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 9445471638550141501462) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1409392645) (lf 115457101795695841518534718) (lf 9445831935316424818726) (lf 1409392645)) (node (lf 4362280977) (lf 774702703288090648) (lf 4362280977) (lf 4362280977)) (node (lf 17114325167) (lf 7822284261949826400280) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 792723704772952100) (lf 15101304989) (lf 15101304989))) (node (node (lf 5033287691) (lf 3178773) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238059478307651620) (lf 1008913530458210348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 1071984265065775208) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 1008922877850550356) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027382927) (lf 8265006136212335362102) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 7674584203072756809742) (lf 16175177901) (lf 16175177901))) (node (node (lf 3691175955) (lf 3375473) (lf 3691175955) (lf 3691175955)) (node (lf 16577388711) (lf 8264961079325340647440) (lf 16577388711) (lf 16577388711)) (node (lf 134704470204565) (lf 1071941932593037320) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107209818288) (lf 8560036937906308562980) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 7231862348606289805445) (lf 17249067249) (lf 9076861030542101807152) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 954846689523949592) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8265096191712208519192) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 882796796832153638) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720907) (lf 3326241) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 1008905283517022260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7822338316140471222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 8560027915313891016712) (lf 7986864231) (lf 7986864231))) (node (node (lf 792713258540826760) (lf 3490125) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607889) (lf 1144037459110920259) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418129) (lf 7822338327135587500096) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 675621313871790100) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 8265105194513416765456) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 1071941932861472780) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 882795692824231972) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134610055) (lf 17248821441) (lf 8560226107782356140102) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 878307490923020316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 7379481341585722294300) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668560) (lf 1071953478740197424) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7527046280383705464964) (lf 3522861) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 954870336271843392) (lf 105015240155303) (lf 105015240155303)) (node (lf 7181279307) (lf 7822284274044454305838) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3211609) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 6346382602065745772560) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206673) (lf 8265060189303468556360) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913457) (lf 8781442893991406600212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286299) (lf 774708755769425936) (lf 1286299) (lf 1286299)) (node (lf 855787295240175770) (lf 8855139800492854706200) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287234073) (lf 1062934733740933134) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114783975) (lf 8707800041680603316260) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90119) (lf 140204310421719) (lf 1044925280483475492) (lf 90119)) (node (lf 33537050976269) (lf 878297594512916496) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 7527046284777389129752) (lf 4094074909) (lf 4094074909)) (node (lf 761939) (lf 747682760227078164) (lf 761939) (lf 761939))) (node (node (lf 13356032135) (lf 3219847) (lf 1044949469739286608) (lf 13356032135)) (node (lf 7046832167) (lf 918841536836894748) (lf 7046832167) (lf 7046832167)) (node (lf 8412670170696942895236) (lf 8855247889082935050268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827427) (lf 891820488761327684) (lf 827427) (lf 827427))) (node (node (lf 3154255887) (lf 3244337) (lf 3154255887) (lf 3154255887)) (node (lf 131403519221903) (lf 1008911876090257472) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1071931485487562760) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46731190509573) (lf 3391835) (lf 46731190509573) (lf 46731190509573)) (node (lf 11363716799950764785700) (lf 7526974222785304559632) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 132505178546321) (lf 9371900862525073948744) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 6125057705276382412822) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1204363) (lf 17248985325) (lf 8781442903887011250214) (lf 1204363)) (node (lf 532505) (lf 1008885487811190800) (lf 532505) (lf 532505)) (node (lf 4228309039) (lf 8264952076524132401176) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 882787998591647766) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3326217) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 878297596391964716) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 9371846795140289593372) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 1044949473161969744) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3473723) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695688749) (lf 963882476215304259) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 8265042163909842763828) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749317144620) (lf 7305793435686459179020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136348821) (lf 3211625) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437260579116744491030) (lf 7822203192758487072784) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327403610133) (lf 698139315229851656) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 8560172038198548529174) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630814725) (lf 1153061708849987774) (lf 9445615768031868780592) (lf 4630814725)) (node (lf 303139) (lf 819744752580083736) (lf 303139) (lf 303139)) (node (lf 11806492703664705601584) (lf 7527172385566955733016) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 14832738461) (lf 936838890701586468) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 900827139535339566) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 8264952087519248678956) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 1099008061853302892) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219409) (lf 3211591) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 1008923970718318659) (lf 62126769446929) (lf 62126769446929)) (node (lf 999913480043151502) (lf 8265060179407863906358) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 9076536752677232869390) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 3195253) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405017) (lf 7896071233846752313360) (lf 12282405017) (lf 12282405017)) (node (lf 9003002017000365523092) (lf 698139315498287116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 7305703376888051138596) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764803079) (lf 17249067201) (lf 7674737355146901635140) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 1080947480969371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9371909843336049639448) (lf 1613893) (lf 1613893)) (node (lf 70925010280529) (lf 1062940781927301158) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 86321394720901) (lf 3162407) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 954863182198366262) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 7231916385199915925512) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248239752) (lf 3342673) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1080969475564863632) (lf 6420151563962208682000) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12396716465226405969936) (lf 7896161332227578953792) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040943791) (lf 7674584206371291693076) (lf 16040943791) (lf 16040943791))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751533025017898) (lf 9372026932528314974224) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108003719927611542) (lf 698140415144149006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 9076680879959936892964) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 286739) (lf 17249001717) (lf 1107975676206186532) (lf 286739)) (node (lf 990878240020267148) (lf 819734301515366416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581245) (lf 9371720692151699734552) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 936833944576983060) (lf 680011) (lf 680011))) (node (node (lf 4899020807) (lf 3293443) (lf 1071984262045827160) (lf 4899020807)) (node (lf 7046733833) (lf 963856087935901724) (lf 7046733833) (lf 7046733833)) (node (lf 12027664485213765386246) (lf 8264961085922410414108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 1044942876092203076) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387275) (lf 3424565) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 1144019869408149568) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 8855401021365870575662) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 6051171644292049518604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980840616371656237060) (lf 3539291) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 8855139796094808195088) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 8855446073854818779212) (lf 5839167571) (lf 5839167571)) (node (lf 70926083956785) (lf 7674584207470803320854) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 1597587) (lf 140753864720572) (lf 7674737338654227218470) (lf 1597587)) (node (lf 794689) (lf 1144003925214478352) (lf 794689) (lf 794689)) (node (lf 8523341871) (lf 7379517368183718068248) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 1044920335768289302) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803498022609030) (lf 3293453) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1417261) (lf 918828892922937388) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 8265096193911231774748) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1107999867945271376) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288473615) (lf 3375425) (lf 3288473615) (lf 3288473615)) (node (lf 35737416622097) (lf 1080976073842098252) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 8265105214304626065460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 9076861010750892507148) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503480342) (lf 7379508356586416799760) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762089264516544363790356) (lf 792718755695558664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347121) (lf 1062931982679998486) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13221568645) (lf 70927023743073) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 1351843) (lf 878307490654584856) (lf 1351843) (lf 1351843)) (node (lf 141300197728433) (lf 8855337958876459368472) (lf 141300197728433) (lf 141300197728433)) (node (lf 794719) (lf 1071946881670430756) (lf 794719) (lf 794719))) (node (node (lf 42334217707533) (lf 3490077) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 1008901980485607470) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852041) (lf 7822284272944942678060) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 5534689829625983565832) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015049) (lf 3342663) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849709) (lf 1144031961552699427) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978770662473870) (lf 9371954895824997842998) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541573222) (lf 7305793436785970806798) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118209782161559) (lf 3162487) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499289) (lf 8265042144118633463824) (lf 1499289) (lf 1499289)) (node (lf 52232775720983) (lf 792718755963994124) (lf 52232775720983) (lf 52232775720983)) (node (lf 1108019665060905138) (lf 8707655926492527198244) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2617434119) (lf 2105585) (lf 936856480538820676) (lf 2617434119)) (node (lf 100617059360903) (lf 783715955829489692) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 6420241642551826022428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929471084095537232) (lf 1153012774474874918) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 112710479126669) (lf 3457321) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 1144014371850010678) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 7084360467899201519662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257831) (lf 9445525674049088651272) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3473749) (lf 12013707411) (lf 12013707411)) (node (lf 7717953587) (lf 7379382255796850196496) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 8265105220901695832128) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 9002749779680795328532) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945329673) (lf 3539327) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 6715317487938654404632) (lf 1548443) (lf 1548443)) (node (lf 48934106603593) (lf 792718756098211854) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975162423) (lf 8560181053094384680996) (lf 69826975162423) (lf 69826975162423))))) (node (node (node (node (lf 1138821) (lf 2105591) (lf 9076843009546522525732) (lf 1138821)) (node (lf 188431) (lf 900799095143424016) (lf 188431) (lf 188431)) (node (lf 12684992669) (lf 7379481339386699038744) (lf 12684992669) (lf 12684992669)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643))) (node (node (lf 4899151881) (lf 3449251) (lf 9076870070726705397868) (lf 4899151881)) (node (lf 1333122667527831560) (lf 1008892084880957468) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14430052551) (lf 7896071240443822080028) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 1107993270875504708) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3408183) (lf 11745239183) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 918844288233209928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 7379562419573154644020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 7231862344203410636812) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 3473761) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443154597) (lf 7527046280379342618640) (lf 16443154597) (lf 16443154597)) (node (lf 16309215443) (lf 9371954912317672259668) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279994892218925104) (lf 8781388851895389683734) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1409359877) (lf 70927023792239) (lf 1044926379995103270) (lf 1409359877)) (node (lf 4362313745) (lf 702645109250031640) (lf 4362313745) (lf 4362313745)) (node (lf 17114341567) (lf 9371765728147973521432) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1107970730551590934) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885787659) (lf 3244303) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 963877534184423468) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 9372026939125384740892) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 134150821412952) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175837705) (lf 3547567) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 963886881576763476) (lf 3288702993) (lf 3288702993)) (node (lf 14027415751) (lf 7379562420672666271798) (lf 14027415751) (lf 14027415751)) (node (lf 16175177957) (lf 6493992582353198022670) (lf 16175177957) (lf 16175177957))) (node (node (lf 3691192343) (lf 3211631) (lf 3691192343) (lf 3691192343)) (node (lf 12819292327) (lf 9371756716550672252944) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400518164) (lf 85221278679048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132506789224625) (lf 7305658340891777351716) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11074183301) (lf 1729453183866765376) (lf 1153018270220746800) (lf 11074183301)) (node (lf 1351717) (lf 918817891968114712) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8265060162915189489688) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1153011673151266852) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000833945388945089052676) (lf 3490079) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 864790088998453300) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485877768) (lf 7896107278036934131756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 6493992579054663139336) (lf 7986815079) (lf 7986815079))) (node (node (lf 114908697043081) (lf 3391821) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 1080987063388209219) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 8265042170506912530496) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 9076861011850404134926) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026202252887867526) (lf 3309943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581209) (lf 7896125277042280857616) (lf 1581209) (lf 1581209)) (node (lf 65426780905495) (lf 85221547114508) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 9445525689442251440164) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10134560903) (lf 17248952513) (lf 9445777908613570691140) (lf 10134560903)) (node (lf 1035927981531652258) (lf 819740898585133084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 7895981168451274506268) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095056) (lf 96767425839152) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552966797) (lf 3440941) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 918839888039215168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747592) (lf 8264961095818015064110) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 8264825971336519286800) (lf 16308953267) (lf 16308953267)) (node (lf 16174948553) (lf 9371954901322555981888) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946225) (lf 747678907909849108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893321) (lf 878285499884830736) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 7822122132363240767512) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 936833944174329870) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783987) (lf 9076689887159191650340) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138823) (lf 2007273) (lf 9445831934216913190948) (lf 1138823)) (node (lf 237585) (lf 954870333050617872) (lf 237585) (lf 237585)) (node (lf 4362592311) (lf 8855220865286147522584) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 738672810515529750) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370119) (lf 3178761) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181017131) (lf 1080971123422527516) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 7527172387765978988572) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 1044943975603830854) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1144024264971190339) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 8855301945472603127860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458493610) (lf 8560027917512914272268) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235077) (lf 3195235) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8855211853688846254096) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 9372026976508780085344) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107185) (lf 6494001593950499291158) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483134469) (lf 141304358953199) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 6509764625) (lf 783715955561054232) (lf 6509764625) (lf 6509764625)) (node (lf 1144019871287656622) (lf 7896071238244798824472) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832804045) (lf 792723702625468452) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3195157) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 1080958479508570156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 8855220876281263800364) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 1099005862830047336) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398541) (lf 3260741) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695672337) (lf 1080980469741125716) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845521) (lf 9371810780636921724982) (lf 16040845521) (lf 16040845521)) (node (lf 15906676941) (lf 738668410120208398) (lf 15906676941) (lf 15906676941))) (node (node (lf 3691175943) (lf 3408241) (lf 3691175943) (lf 3691175943)) (node (lf 16577388695) (lf 8855256889685120040976) (lf 16577388695) (lf 16577388695)) (node (lf 1098999269653364932) (lf 1098963530357309448) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818464106941382832) (lf 8707610890496253411364) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1105927) (lf 17249067233) (lf 9445795912016963928112) (lf 1105927)) (node (lf 810742502000967812) (lf 954870333587488792) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 8855392002071987912728) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 891803996086911014) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743115) (lf 3178789) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 1008913530995081268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 7896125292435443646508) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 9445471630853560107016) (lf 7449927751) (lf 7449927751))) (node (node (lf 936828446616682632) (lf 3539277) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1080969475564880044) (lf 1144046257687216240) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192777) (lf 7896125303430559924288) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 6125057704176870785044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910037) (lf 3219847) (lf 1677910037) (lf 1677910037)) (node (lf 516147) (lf 8855401004873196158992) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 1098963530625744908) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007269) (lf 8560172045895129923620) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11208351879) (lf 141303419248833) (lf 1044943972181147718) (lf 11208351879)) (node (lf 3288653861) (lf 900809546141335580) (lf 3288653861) (lf 3288653861)) (node (lf 117111747289221) (lf 8264925057125391384604) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589652176) (lf 1098975076504469552) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7527046286980976582794) (lf 3359023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 963875879145463872) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679563) (lf 8265006131814288850990) (lf 1679563) (lf 1679563)) (node (lf 7584161893) (lf 936823495189987336) (lf 7584161893) (lf 7584161893))) (node (node (lf 29139004497941) (lf 3277145) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 6420169578360718196752) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 8855355999663247949896) (lf 16174948497) (lf 16174948497)) (node (lf 70926084202577) (lf 9002803822876323872788) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1269907) (lf 774698305241579536) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 9371648634557661675544) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438565960) (lf 1071941932995690510) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17114783959) (lf 8781587017975575740452) (lf 17114783959) (lf 17114783959)))))))
set_option maxRecDepth 524288 in
private def p33782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c7fc81e923cf026400281c4a2b31bb48f384dd1fb6115c01d9158a3cf1184254910122a716748a951e585d60ba47ff85431e79478e38a8744a3c30ef413d510b83ea442a8efc1f52315454e2d185a71fb6454c7b3515fa2be24ea8eec03b238d476e10b8f3ca3b31bbc88b51d7a1e23d9a8eac4590dc6174424951d386024442817d02f23a63b6403d8feb09763fe28e9c129097e3cf40408feaa05f3ff408f805f23a63b6403d807700f201d47f58f8f1f7240bc79e8459025e3f247fc85d3092625344c888eb135a1c0c3c2c78523aa114480251d584921dcc3c28365200a0b9c13683a5102e400a8e9c1291e7a01fc1448fb8858f0b4c16383fca3a3435c4a34883910624e234ec69d0ee1473e16a80fd0a0e14a47ed803b08e1473600a801f0d563ff435782d51fb614a407e51cba29626928e4c3bf2005471e22b86b922b3168c23945e988c2137c8ac45e78bce18742f451c58b221792062c65d009e09442f280ab0c4616642c881170062120c15480e10189470e08b8f3ca383169423950ad88be42b28dfc1e90ba6312a8dec6e30bae124a8ddc077015946e637b807b095146de0248149230946d603480b5002546ce4e988b6a363006400a81d0a35f26e446351ad8afa44c28d5c65d092e17828d4c637234f195c33b50d5810e43528d2c19d0c86170a8d1c57b2343196433d519f8d161fcc4cf89df13a14676330875d1085439e21e90e683b30124054801f01f907560ec802103a944564009114a337093c029825ea33313fc2a3519782da06a247cc9c311f14656107816d216123f649b88fca3270a6c17b51918da2099a8c7c7150ee146360b681d2a2ef1a343478770a1570bdc41290aa91eb45dc47a502f8db21b6c817518b82da06ba8c4c0bf0239461e32e8628a30b02fc07e5183844a302a8bbc9e113cd065e0cb9176a2f308941168c688cff08b48bc467d8cfe185433e518193de0f9c49b892aa2ff0eac8bec9e91233276c48c517b88be1b3424486430b7a42828bcc225043e2fea8bbc643214108e6116822504563102109c1fd042508c61188243047e08e45f851758456089410f8bf0a2e702fc07d5171840207f407d516f8b261f3a8b6c9df138d45ae12982a5006145a65b1822316ed220e44189450921459e01186a690831b9c248c45909210c1618288410ee145963108546939326e44e4437386e60ff28b1c2510dea1a9a8b0c6f500f209e28afc9df1141241e4e98906a2bb452c4b0515b928a277444f496d93b625b28acc04f090d455e5e58221171d455635387cb0c51454e02c8486a2a32774440514f8842111a8a6c45708e1123622c848ca29727744a2514984522faa8a3c61b0c4e14b28a2cc91044e2fca8a1c22116d9450603a913f80f6151a89ecb7503862daa89dc07f2273021c2a3513788ae1abc261847097ef08145fb513583da169462e513389fe14b2898c6590ced44ae3f4882e820705b40d540ff81fe005c081480b8cbe202c42347dd8fce1f743534609886e196c43688470de2103c31d88310e2a06ca28fc65b2255146628c86090a3d44be31585f70cdd44b632087e1106544ae4369129886e2122118c23117f608dc6204231846208f464c51278c8a20c2892c5030cc21d8c42483f30e3d06ce41788310f8e1b1c35341ad835a00640d95123849e0134367839704c902c60588015015d221e03b80ae910b004c4438884a2431fdc423861d0f9d43ee85189928003002400090faa23f10f4425511d8d86120288dc6c50e1d446687c88a4a22f09441dd827aa22b10ec42251138dde09ea888c2510dde09e2887c37707f9443623084e10dda12a2446c88d12fe1802885c16d03ad442622f824f00b600c24dac59d0c01149e3648527091122fe31f86289123277c45f45dd93ba26d229cc891139514de29b85390bba18a26ffcdff0c51441e368805b090944164c88940a2071edc1b251018b961802472c16f07f9225644a88e4a1ff260c0c588c3912a230a87ec03105fb080406242fb85fa0bec1fe50fb8c02432c23950f9937225fa87bc53d0a760c6287ac02703b543ce37c827a84fb094413e50f182da0742877c417042106960d28197006143b60c9819f006143ae73a853d1ce508463218210a1d318fc2e050d183fa4342873c6610ede2122872c2510df609f2871c40d08a5438649e90df93a622b286ec40f08a5433e0fe90cea1b724fc86cc9b91181435e4ef893aa1ab1bec13d497193ca25c24bbc9e111e925d64cd8976912f225c4ba50d392ee266c48e50c783fa431a868c647219f103410950cd8c8a14ca865c93b13be25f207bc64701ed431e32490c6a19324ec4ef89a6a18f106c10949e3937a1e4a4e0c2a3062926f64f189e51379226644c89c0a18b0fdc18e50c384a609541fe50c185460b8285fc4190e8620ca85ec41f215d232e4f088caa17724c4486c9e1121942e623184650c5142de2c785daa16b0dcc151841107f942ce209819b214142c6109820f082606ba857c36b075542b6366848691cf2774473493593de111c44ec89d12692676441899d0d1542ae41d89eb120b270c48248ff93ca23fa854c16d0061429e2c885c291a3279446850a593da235e4cd88d6a14727944f140f783fa03dc20b82129137226c467421183fa067410850a183fa084284fc71f07f618a284ec5030a89) (ReplayFast.packedGroup 6 0x3fac22c8b4500be444c76c807700f23e3c7dc86e71032207c7fc90032002174c1d291faa4471e8c38751fb8f8a1fd48fd89d4a2273fac00284bd1ff12d167f5800509563fec41088191ff2401480184bd095e174476c8fdb009e02b40fb83cf1f1e179c33e866b1a922d141d291131f711cb627f86288a9b1cb429845498a92187c2a652218d7216ac3eb521f8032074a8fdc9b9129612528f8c10d116727744594921856e1ad428991fa8123045c058400d93ca24841f340059ff6003402f8091010e021403d80811f723e3c76c8f3d0492206440f8ff9200640040f483a50dca17543e287f513aa27644dc892d11d22294464826d038a001408380988123003402f8ffb1fd647c403b80791f1e3ee43738819103e3fe480190010ba647543e283a5012121ae21b886b08a548760b581e30b4a01140c651f19ff63fac76c882110323fe480290030faa17444a289dd12f647c290dc1ef0b4e180290cc1290131485e4e789baa41f483c04c52158d7e484e38a87990e8948463408490a41f229c496894f091f116424745c9a1b647b2006c00d1db23fec2e484610dda1394254865d1042206440f8ff9200640043e2921103ee02b4027804b241e3f6c7b389410b4a1ae44c889cb0fa548468028ff91f1e179430b85910cea4844056804f00963f6c7b385a503c63122908c1f91ece169c3358d82938f094486a45c9801a3b647fd8feb1032207c7fc9003200217443e285c91f1e07dc8ec8fb900e647544a389df1276271c90780ad09d63f6c35c85a30fa5483e019804f238e3f6a2e4c6e308b201c48de894d1322275c3fa839f074a3ee412891128b8b171430b85c893031694022860112fa26044ef89911276275c23986850fe9483629c87d6a41748147e4498382d616940e28601119224b44c15209809602b2903c0ab240b053c8ed5203a3b63e3a900c1ed1ecd47e60f68ff8a3e7079c7fc51c98b9617448e481d6a3df47448e351ed808205ac2d28205031547ae22f848694a712444e7c10d23662522462c643041d0ee6311861f0bc10ed649d89df00e647aa163c0450b4a05ac23981c5127202364ee88c4801b3fec00682c70dda0234354881f20021acc35c8ffd1fb613748f98f1b026e47b47e442c7a3de0b1a186c6230bc10b1e7f58067240102464a68a530fe902368fc809301223fe440f9001011a48047f5881920062084376830d1f92480c7dc86e5200a047c163867d025219ac79e83b904d6273c2e583b4939f19ac3e291e912fa26044ef89911276275c8e387f31fb620dc26e8fff060e34121dac6ed08c2400c3e283b509510ee640c9003103e40043e28ff91a860ed626e89c51fb50b1e40c90031ff2207c80092031f721b9437684611c8a0e7c1e689cf0b9617542548f8f0e1a0ee41da82c706cd480e3768251222e474c13d8f8f1ffe0e7c2ea86dd139d0c36801900501260d04142812b1f723cf4128827904f60c3418883cf079a21147ff88371889480640c9003104240147fc91d50ba225144ee897b23d1456627f854a939f1f143fa89d1139e277c4ee893b12f645628f6c7ab0e1d45668ac91c723d947fe79e81211e3547f649d85a513be25f430251fb8e261ca28fcc1351e3547de17f9110a3eb1a6434d8030a3e7118435f805509ba14a424251df8dbe1d428e1cfff13771b7c248400d9ff6003434086850d52206480191f31ffa208440f89bb1ff240148008fb90d7201947ed91c30dda1ba47f58fff23aa174441b91dea3870a147e487ab00ca1c3c26e8feb23aa17444a68945129226444ee89d313ae227c45b87f50fe60e7c13583a5106a20dc7c78fff0e2a470a8f9c6b3103e40028f8c1f123d319ac30151e78c7646b28efc94d14a61fca50bc7f70d4d1f5603391d4801b3fec00686bf1032207c7fc900113763ee403282851f921eac50b8fdb0faa3fac37691d789ba1c3a50bc03b142e471a8e1c771060e3cf40868003013207740f791d69377207c8008ff920060944377827b222e0e7c1e78f8f03d2470c7f5846113763f6c26e84a922a619748e28c48937707a403189baa38707a437191e694a726444eb447184a209ea006d1df0dda2064801800d1f721b941428fc91042207c7fc900520021f144e28fdb09ba1b0c3878471233a1e8c1358fff238620dc68449c58076168c8e387d30a7314e44a044718f8a118425491530b961f4c3fa89c513ba273a006d1df1032400c37684611ffa094413d8279073e10e47fc881f222e0f3c1d990011f1e1f1403185d503d211c47ed84dd0d861c3c529800ca3873ffc80186ed08c212a4387865d0f6a0d5488f9005106e2f4a50bc93b13be22840f8809888e307a40318e4508ae00ec04c88a1113e277c4ee893b118a471c2388473038a4004289859d0b4a05a478d8f6700a20e6401881b10182082c1fe49bb8076471c45dd15f013100363b982e70ec23ffc38986dd0ea226dc4dd89df125a267c45d868b001a285c08691c2a3bf3fac3eac0671ff2206440f91e9200640047dc86e323aa17443e28947129a277c4c889c713ae1f4c3ea87f50b3a168c2d3837b074a3f6c7b38f8f00b2477a8f7c1f11ff147b63618fdaa3cf019c22c85d3092625144a589dd1372227c46391e6a3d7251c42051e980ce116412886ef222e09ec7c7839f077a400c8de85d7128a252c4ee89b9113e)) (q (ReplayFast.packedGroup 6 0x4727fec06f0a4e000c7fc80050eea01ec76c8003029e17240544775800a01bc2938003128a137c7ed845709563fe412481f9014a029c7b3816b0b4a1fcc0228941127224fc4c889dd137226b444088c1002647b40c580b31e36080c07c82171e7a1dd47fe82d51db11dd60378527000a1b6c002800309be3f6c35784ab0a863ffc3ba87029253184c1f38929131925160028ed91ff2000c4a281f91ece1724037852700f6481a2e4c003009e01248898fdb0b923c6a889c003000a00cc0278fdb133f131c4cf49459ff2000c037852700f600141248ed90006001405680b1009e053c7ed8f3d098e2512817c527205e000c03d8005052a02b47b3804f1fb643ce22b86af098e0b1a817c4610006172c2ea91b92005251622b8003000a00cc02580491ece3c6c0b5899f236a454449c47f3808a267a293c5271ff248048178f8f02da000c02580770fe600147f58ff90976149c0ee86d908b239140548155029e4724249894513ba25ec879859d045217fa879c16d0356465485ac615216318642a3502f9ff2079c29347f38fe6001476cc2871f91254e21c90b4919f233c1f38929933624a23f9cfb90a4e1fcc7b3800300f207748f98ed91f1d23b603c825122c21bd4185830f12a51fce8fc85268f0b01e4057474f925a23b2293c7f3000607e43a780051fd63fe425d80030fe6012c36c84590dfa39148798f8f0ba6124c4a689451322277447589ad12f618042ce902f1f92444c05880a909de009401081af03560e641e990010d5a1c0c3b9878506ce3ff416a85272161444e9028002a1e700147f58ff90976000c3f9804b0db2116403b816d2392124c4a289dd12f618042ce81af079243c24ebc5cb03ad1d3e0018fb900f200147f58ff909761fcc02586d9015e02a480185d123aa25344c889ad13ae3b647c785e70e9e1c0c879920a8e9f000c03c80af2006001434286ad0fea40041cf874ea1e7000c03c8251000a0d0c3be8c3f1ffe0f3437a827a9db30eec878495384f60ecc1fe48c7840a035a3f9cff90fe63ee47b38feb0006231c7c781f71db1231e00284bb0db211642e98493128a252c4ee89b912f6231c30084d50b4e0e944a94ed9800a3fac7fc84bb0fe63ee47b380030dfa391403b8ed92006205c40990052002169c8178fc921e6013c05481550cfa3c6c335820518ba23145fd50f389de1714624502f850e001276cc005097617448ea894513ba25ec30085a7200223a640e91e92009232627f85308fe73d9c0028feb0db2000c03c80af20063fe425d85d123aa25344a2894b132227744dc89ad13ae25ec46386010b4e40043a7839f077613547c7474f800601e4057900304a2001413d86f51ffe1d3c3bc88370e061a143f948b78152005c08e43c184a20f0487947d3910a251a26bc08d1349003e31185ea80073b64001806709ae3faa001ced9000a0a247dc8003010e121c7c7800f1f92094437d827905fe476a001ced91ff207c40028feb0db2116476c84bf1192172c249894913a622dc4a289dd113e251c4ef893b05123ee4474808300fe1f4c2f38f3d013227640018ffb85ce0432474c0051db20a247dc8251001e3f2405785e7077623a24e8c3bb010643c23e9c0051db20a247dc801500fe1f4c8ff48c9800a3b647f584bf05123ee4128800f1f9227441dd8083221609d47b382ff119200dc79e894513ba227c7fd81dd24313fee0028ed905123ee45a2c3bb03a927460028ed905123ee47c789d100fe476a4ecc251077a1be413b49d19f1e001476c8feb097e0a247dc8251001e3f2437e8ff909ee46fc1e7827505fe480a4dbc25104f609e41d982fa815f0944057496b93c225aa4cfc4570d5e47024a9d00310264002359c4590d6523c62d5847388ae11ca474d11704ea1bd417f854891930c048e147d3823e003c7e48ed9000a007c8e691cf205d121e12884868e9f207480246e5823200c2359c5d30925003e0078ed889af019426b82511f71153612883c121a9135e03280631f723e3c243c3bb21a902be37c91e080231dbc88f400f852200167fd800509562d14410881f1ff240140078f8f010a004476c829503ee3d9c056804f1fb6171433e866b226900465a2800509563fec3768461103e400440c90030f8a02bc3728821200a3fe42648fdb0d86454c3878773050a3f243d187ab1ffe3ff438988370d661d3c3e9916d136d003e7fd881f2002206480187c5015e1b947fc8b45000a12ac03785d5074a1fd44ec892d119213547b3800f1db201ec14a400f890e3f247fd8819200602bc1d286e500de207c80087c51ff217543fa89d9125a23245a286ed000a12ac26481e91fb6071436180110e1e1e8c3d58fff1ffa1acc00744d582d6078c0e24487815e01bc7fd881920061b9412483a5103e40043e28ff90baa1fd44ea89b911d209b48f28b44852b07e490440af9ff62d143768461091600142558fb904a2021c88b84a904f209ec40f8f8f0cba0ef480084871db20a54478893712a6135c26a85a30bca188c2c883cf079a02b4057804b022e3d9c2a581e323a61d8461e8fc90686317a243cffb168a1bb4043825104f60ef400284ab08c212a432e91171ff2179426486170c4616442cb8fdb0d86121c88e86a70e1e01542a6400b80160432007c6dd0e261fd44e889d913be24b44cf88c90d16003c0e24b459ff6) (ReplayFast.packedGroup 6 0x13c0b180aaa0073ff44c286c312ba1522800cf91096a3e327fec0011ffa27927ffce430c51004e8d780129ffb3d9c0008feb842e3faa7fcc2171f253fae7c884cd1f253f6e10b8f869f93143c8a64fb9a42245327c7cfef1f6e0a1c7e34f6789ae006403b81f703a53cf678a850f1f693c6e26684c11fbd3b665a288409c8f1bcc2544e4580da19a4624c6d90f1a12445a2d15d0ad1279679f84cd1e8127863c687832025277e287913693bb1b2424249db8c3a188c2a349c393863f2a4ebc3550e1d275606e803090cb219433e49d38c7a083a4e2c131027a3c3a4c5c98b1fda12dc80349c38ba23f524ddd1310cb203124dcc54913570c044d1c6f504f126864d08fed095a3f724d0c4c1096a3f624cdcf5f040a3c524ccc615105526461cf81d4931f4364009498d988208845fd498b899a12d47f749898df612a24c3c131028e3cda4c2c6ed0951260e898865921610b1e0f182c68177137c05d4981899227124bfc1ed23d9259625e91be8007117c00145bb809216ea05ec07501792576374922292431ddc490493788b246f2182c7a506091826304851e84b7091c12d446f88ae11ba23ac45708e909b6124826c89271164249483d904a20f241cc8251071125622c84949077209441d47f3898e1fca48fc937123d236649b88d89247266c491495b93362662496c99b12b9224e496889291bb24b446e48b1925a22c2453c92d114d223e4c8888e929b26444a648af932222ba4abc9c312b523be4e188ee921f276c487490993c22422445c9e1111525164f08956924b2794492491593ca24524a0c9b913a924ee4e9896491b7274c46d48ab93be22aa1b8c9dd06e122064ee88808d17268c345492b93421a2a309c9890c25249e4c58612924b26143094923931a184a484c9870c250f9e49283e691d7249c1f3488b92460f9a1b8c90906e1004e44580129113222400948819102004a447c88f0025224e4498012918b07f446248e980da26ea460c46123711f5625e87d4915b093c8c8484180e62102443c45f2239202e04191168eeb1bbc88d417583fe05d2156c253055909e6128827884ef094413b420d83fa0832107c1fd041d08560fe821484cf093c1334265849e0992130c24f04c1098e127826284eb094413a448388be120a244c45f091112a623084a886f309541bc459b88ca166a12fc24f04bd121622f84848903117c24043c181060f02008c6610021173e04191d88a4f01fc8fb43a18876202a13dc08721c9075e22f910682e7191485f400580da01cc79a40038a461212000c003000201dc0eb8feb0a4e01cc7dc83a1077643c47b38ff903da075c7f5852700da3cf400185cf02923c6c1d0800100e63ee4002814f1f920eec03b825121e23d9c10281d102e609ec37a8fff0efa1dd41e086fd1c8a178430a8657041e2fec5fe822f0f7e21ec5f845cf83ae000c00080770742001437e88870b9e02a23bac3a103ae3fac29380731f722d14000472d80621a6413c45cf809e13ba2e6d21f015117262c885e08b7322cc49c41d78b723fe40eb81dd092e4804001800100ee46322ddc155015116e60eb8003000201dc14a91f91ecd075e0eb8ff9000600040fb80771c8a00140568295009e01247b38fdb1e3616942638205189223145f944d780ee07dc05643a383ee221a0ebc1d71f72121c00041d780060e840008077092e463424b84ab00063fe426f8fdb0742001436d82490746000403b8f670fe6250414389911f9223ac0eb826d00d63cf490f80bc83af12ac002800309be3f6c35786db1ff23d9c3f98941132226b438187730b4a24ec4ef897d0c0a24f44e988ad050e3f2402284970742000403b82e709ae3cf42dd8019014616e40eb45bb8006000403b80a9023e055478d866b016a081480280d508a20abc1af44d78956001400184df1fb61abc36d8ff91ece1fcc4a08991135a1c0c3b982871f92135c0a785b9879a0d9226bc3a1000a000c00080770b4a1fcc49d828713be3f244be80bd0c0200644eb43a3892e0e7c00081d5074300040fb800285cb01e412882ff04f10b7e16f83ed05c9031630c854a8177013c23086cd0bd212142dd85b90e5900263b087ba80033fe47c781e7000a3e3c06280691e7a02ec001825100f201c47f586fb04f20bfc7e483111ffe1df43c290030baa1b5c00480910956137c7ed86af00021c0c2d189ab200226e44bf88e8801302ec00182511f1e03140388feb21aa0e7c03c86fb04f201a479e80090f0a400c2ea81f91ece17241d0811701550e8600286d7000612ac26f89811fb503167c781e71f1e000c05d878520061754128852721aa0e7c03c86fb04f20314002902f0956137c7ed89831ece012c05486d70d5e476c2938461000602ec03c82511f1e001417f8311021e3f247ff80310efa05a438184d70389031605d800304a2149c86a839f00f21bec13c84610f0a400c7c785d51c8a00140fc8f6721e63f6c26f80c5095102ee7c78ff903ce3e3c7dc91db000602ec7b3804b0eea0014037852700f63b6405ec14f015102ee03785270006251426f8fdb08ae12ac7fc80050db60924723816b0b4a1fcc0228941127224ec49f899113ba277c4dc88eb110225f44608013243a062c7fe8f3d017a02ec1d0810904d90e8620383a107460f9c4958937131e180430285cf0b9a18bc3095113829e))) (q (q (ReplayFast.packedGroup 6 0x3c6c283851112f63fc430286c92323167424448838fb607dc0fc88829eb31ab43814883800204c40ee84ab0002085c7c68f59108219a44a4894b127643e42b486030c0a1e2c8e885a7110540560ee804f026219a42b286030c0a141c2e9859d1f2612240f986cd1ed6169c80a46ab8d561e1c38150ff97be15645eb41038fb612ac000807b09be040c79a8fbd1f76464487f51b583ee3f6a87fc5bb1e2a049c33490fea3231f6c26f8fb51f76000479a84ab220e45467af81f31fb543fe7da8f151e7a4642081c7db09be01ec255800102063d0479f8f391fc216ec78789df0a1e24f449d89c522a13f860fc91071e61040e12487db09be01ec000806b0206401c7ee8fe10b763c7487f90e49fc307dc87241038fb601ec25580011fc23fa42dd8103138a3fe48da82171e25454e49e893b22a319a42b2410380f646340814399873216fa081c07b0b7601ac12481030b764542081c1031e3d454687f8f11220f19a40f68f96a1ff115c05a89df00823c6c49c4fe98fb607dc0fc8ff903ba12ac0008669042e3e5c7ac4fe18fb6137c25580011fbe42fc7b3807b231a01ec2dd8f171ec600f405a812700d6092433481ed040a22c42888fe112ce3c6c4b0897b0ad218143c585a71fd2209c7f24967946e274c53148b18aca035c4588966a1e343fc30250bf8fb6137c0fb8f67842e3e2a081c50f008202d409384571ece3c6c2ce85a511523dac06b804b0406040a7b3c457016a143c78d8f669f2f47f43f94f67927211ba78dc88102d2074a623c5a70c092796334856891073e644078f9c8b7304342dc846e8fb7220c03c87db016202b40248989217d277e02089de91073d9c62388831ffa27943ed8f3321e23cec62585d710323d1a623cf1b00021f6c7b389e51106311c10b8f969f931ae42394f978162047c8ec4f1b91063ff47b3911c988f3d9c7ed8f670fb627944418ffd223a01b400080b102aa047c42089471292435c8d98217188d35060dc81b71a81311e78980b5021a0bbc7cb895d0d521b0c7c580411f91220e4418f351e82311c1438f36988f220c7b38f3313ca1f6c0008c471e763c6c878c1e71e7d3c6e62585d31e7d311e03d85bb052a02b47878f31009e3ce40ef82050a1e2fcc8a88c4691073d9c8e182170fb602c40aa811f1e3627947b380011f1a3e4c7c388831e2601b4420804f016a25248d9893b021a0bbc7cb90f1045215a42b287870a0e27747ca50f1989643c42b38c4f0a221e7c7ca50f18f163e74858c81723a13c6e3ed8f67000201ec05880ad023e00cc02780490096085c7c98f8b1e2643c405a850f1e35400602786c30909391e36d86e71fdd279600089e50fb600047b38e47042e4002723ce47009e01ec056498b881a42823edd1070fb63cec7b38f331e7e174c4c59152a15b01148e347dba15a441c4c58f672162026c3ed91e18dde476e1e784708fb71f6c7b3898b220e42c40aa811f215a000488e821723b33e447c38f890cd221044a4893b0ad21e3c88fc8211f3942b6883898b03ba3d9c00090ad1e663d0488f8f3ea3a33e442e88f9aa23b085c7c650ada15a3d9c4c5910700f242c43ed8155000215244c186f504f21d8410b8f911f263e24334878d1b1542b6883898b03ba3d9c00090ad1e663d0479a8f3f1e761b6c03985d32239473e24991cd9296472687c8602a15b441c4c587db1ece42c40aa8001130642b48dfc217237d47068e49006a37f47047c950b18002260c09890b0a20f3d9c4c5910700f626244c287db237e05548e1c217238547261438fcaa3873e4c7c391c1850e3e228dfc07b22c301240555107a20e3cfa4c5c0011c8e00044c589e593ca3cec25a8f3e93cb01ec4c289e4931707e44c54feb84a200c24c5cfeb0fb60124000898b0d8647ac242863f13b6207c2e14feb9ece000403d89851fd54546323820e9e373c6c4ef4d838d0245323edc7db1ece00047238d831e1e3ce47998f3f220e3cec03885d322a23d040008e4722c1454602086d913be474424950d58b4a35ea6c1c00122a23ff43ed8e471ece42d44ed898321aa1b042df90e5042e3e2c7cc86690b46360a8dec0791355220e7898f931f1a3e2c36c806d0082220c4ef515183f21f6c8a851b980d23f6478c8f651f6e115c02080b502d625fc124898ea2a300044e28f6722a146d633491958a1e464602089df0aca45b649d893ca2a3085c7898f911f263d648788f8b016a1fcc01e850f1e37438406b4e47934201ec4c28f1b1fba130c80347db9ece391c3ed80011e7e45447a091619e7e3d9c7998ffd1e76174c8a9c0010cd2260c6c451519e660774883911f9e7601c42e986d9223b124c4a590f9223719a430151079e6601ec46089891e8e3cd41d285d5079e350286ac001138a3ff47b38549130625740b190b09c8f391c0fc898321a943ce78c82051ec943563ed8f67000242d410790d521ca19a46c48ca30ba643c678982051eb1439610b8f90a1ab3c648098f65040a328a858d0b1179d42fe4dc8162a163085c3348f90a15b3e1c7db8fbb0cd2174c6c4502f8d922322809c6691fd940162de90ac9c8f01ec72384a90d1a013c24284ff0a96187402791eb090a18fc14a90038fc2170a7fec07b13091f6e801807b0046013c7fe86c323d6121431f845f0a921ba438787990a62188c38d86a70fb607e42e15003a006) (ReplayFast.packedGroup 6 0x20847e1474f80da12ac36c878d0922252449d85690cd23eea136c001000a04c4340806d01f61f6c25586e71082253c3a7878709d625ec174826d21ca01b437388411292253c3a782e904da24ec4f2878f042e447a4bdcfcb1f8a19a44be806d00ee46347b081ed0b991e1e3ed84ab0d0221044a7874f0dce01b407d878705d209b44bd4787800a3f2c0028fcd0fb612ac34080011082252c87c8949127604c4245866909de391c2b4804f0a0e1e1c3c58fcf1fae1b24244859d0bfe205c4e149838d6a02d402082b701b243848a6468181f600143ed84ab000204c43408fb31f6e3eec33484e500f6137c7de8fb50f1a15a44b190d70fe63d7c8c68fda91cf46347ec8fed0002404c7b289831e3244d2340c7db11ce139488e87db000a03ec47384e51f8e0ba4000901300ee13942758fd91fda12ac34081ed13211a063408991a31a3d92340c06b0d01239e00291c1000a3e3c47391be92fb085c7c4497b850e3fe2473c001000a1f6c25580fb00ee137c8c6866900d6220c17482871fbe3dac0f686818b4a0114302897d12f6435c47384730d0209b64c8826c91073f147e691071ec103ee8da80fb000a1f6c2558841129643e40fb888309d6439400081dd09563d9c10b8f6e910707dc24591c111063fe207dc7db000203ec0ee84ab1f6e3eec27284df0cd23ef47da8f9703f23d7a07dc7db014a029c0ee84ab0002092403581f703f23cf427284eb20263fb47c68f651fb246e40b585a5008a115c8788f110c0a080c283897d01f602cc4424f3d800a47047c78fe9217d3c6e14390069e3342d44ed85c09e2f260c5ee4f138cda15a24b3d137020745b42b340d79fda137c7ee40058fb6040c27280d71e6a3cec00286e712cd3c3e2d281e30c01259e3ed84e51e763cfc255800112ce3ccc2e986031f7e124a4b3c0010fb63cfc33484eb1e72139479d84ab00ee259c2dd8f0f0082143c78b81ed1e253c5e03b8f110b4a3c4e8c68f309e231814865846e9c8f21048ae856492cf07740f985cd1e61035e3ed810309ca035c7db806d00023eec25589671f0e174c247899b9f7e180a4b3c7db01ae040c2728fb71f7613ac7da8001026219a44b384ab00ee16ec78a8f3d016a01048c6899b1161259e03684ab03ba45442e6c0450b4a18144be897b21ae452c908847281af040c06b896683b3169423740d78fb612ac0008841129643e44a4893b128e22ac4a7806b04923c5c72381d9026217340aa8f1d016a010428780d7044615922e6c5cd00ee43922e6c5bb01523c7402588c71ed1076600087db049201ac2558841129e252449d894b21f23c5c723813103b202740aa85cd1e26174c301c66903ce180a2e6c841129643e44a4893b0cd2159428785cd03da463478845cda31a3c620ecc0010fb6092403584ab1082253c4a4893b129643e478b8e471e361594283850d0b9a1f6c27584e51ec6076416a8f431f293d8e25580011e26079c7b64e47895621044a7845900d609247b18e46918f011409880b50a1e231a7b1c841129643e40ee8f6303e63dbc2e9911a9edf19a430286030b4647444088f989edb12ac0008f130ba6180c85a870d226643fa789cf130cd2143c2b24f638cd2181430185a30b4a17447b788111ee13c6633485650c0a143c2d28f109e2f116427584ab1fba04c43348f191fca02740aa8f17016a085c7c5918d03a63d8c0b48f6c9fcb17347c58f4383ce174c5ba45cd80ee173278cc1dd0c0a180c2e985d11f163f9c0f98f630b4e20447f249678fb6040c27584e5095600047f68fd912ce047c053809d02aa3c6405a850f202a463488e49678fb6040c27284eb1fb212ac0008f431fda404c4b3901b0b75259e0ee89671eca01142d2860512fa435c8e3847308de3fd435a85071fe21eac16a836701fe103441490a09e871f6c08184e509d63f6425580011e32143c05a81271fda404c80a8f43009602a480dc07722393d0e78c850f00823d0a80acf1900823d9487985a501ae43842374f439e3202d409388b121e6259e0f9911c8207259c79f896702061f6c2558fbb1fda092403584591082253c723d0e500ee07dc2dd8f1d016a074c8c681691eda3da24b3c1030fb613bc4b38f351e823cec72380050fb612ac00086691e863ccc0f385d3239d3efe87c894a9e87013c03b8f43023e3e760fb80a89e8701dc000804f0fb612ac7a14f73a3aa17448e64f438cd212444a4894b229624ec87c89a50aca1aac2838f430d9212242ce86050bfe07b42e88f311ee63d1a4b3c7db020613bc255800112ce3ef47db806d0db212444a4894b229624ec87c89a50d563efc364804f026219a42b285070912167430285ff03ce07b42e88f871ebe3f0403b8f73877e442a4b3c7db020613bc2558001049201ac4b38fef108225244a5894f127643e422c8669202a3e747b98f929f3b01dc2dd8f1f016a074c8c681691ed63db601e889292cf000409880010fb612ac4418967009e3c6c88e88411292252c49d90f90ad215943c587870a0e3db47b9c1e70ba6180a7b6cf9d1f2a1b24244859d216217fa78dc6690001259e02780770b7627144b388411292252c49d90f90cd215a42b2878b0f0e141c8c68f1b0c0a17fc0f685d11ee6205c7b84f1b8b3a122436486cd1eda169c80d4967938a463478c80b5202601ac12490f31eca07b401e89671162)) (q (ReplayFast.packedGroup 6 0x1d40a782c720f2013c44180ab0152425425584e909be1acc8499089210a14d47c281f31f62174c4cd83928a6b01d40a782c720f2220c84a85351e5e013c05584df210a13a484490930fb63ec42f385d302ee04f4334820517ba274c5c547db80ea053c1639079009e3e72163c14f00ea239c25582c7207622dc05481f903ee3e148498fb10fb6251c4a0893f21b225fc7978535212a139484286e70725250603a814f116e02a40fc8f852126169402288e709561fcc23990950d7a250480e47db80ea053c45b80a903ee3ec484981f91f0a239c25590d711221f6c4bf8f2e916f0b1c81d88e7095600cc026804b203a3e1435e8283212a13948499085076b16941da8472858f239c255814f00ea149c17282ff212a1bec13a86af210a0e7c1dd8fb1116e01c422b81f91f0a424c2e982c6928301d40a7804d0152239c255846709ca13b43629093210a42241318265059e0dec79783110a1e25047c281f31f62179c09e85d317ad250602081dd0b4a07640c7c18f127d239e0a78075015600cc026804b009240747c28f2f0d7a239c1d190931f6216944bf90db08e5239e849852f898212bc2979088831f4364102818e9107013c27580aa8fb701142d2846f08e6141c35e91b7059e4072359c6d30db60b9481d4535817e01240a780750a6a02a480e82cf233603f407c819b8336104c32390a08a6b01d40a7828320760bfc8c4452f8a7a421226ad089212641e4143828320ba407402691071f0a07e41ca85bb015202f412f8f2f023e3d5c1578041016a143c4ef90e101b1123648b83aa862314bc30c853483b301140ec41338df6045c13c40d78622268a002c0010fb612ac00280d70266123479d84e509be3cfc7a08f391fc201e408f80a900922712246c133000a00042458549237a261a1c9c0710d65082e3ec86a68267035c00287db0956220c79d8133091a3ccc0388f3f0ba61e147a38937129646bc2a48de900f21bd48de88ed08e20e7c26a8f3100960e4c054816303ce082c0e2816903511fd63e291c70fea250449f448d81ae220c79d80050fb6000479f84ab091a173c7a0448d87823d1c2e886690dc601e424686f5222d12367a2877b168a1232099c0d71e7e035c0998f330fb6029c4418f3b000219a42e98f168267035c3ed80a711063cec002800107823cfc0998f469107220c00280790df6035c3ed84e51e823cfc2558001090e3ccc0f3827905ce239c8de87611e6e1e344bd8c649107001403c86fb0fb609e417380a701ae137c79c84e51e823cfc25580010cd2220c79988e7237a1d8479b878d17be25ee2ea80af1e8d239e0008f3f0cd226447a2488383ba3cfc0f98f971e611e2e05a86e314a51c661fe854d85961c642a645b9816a010428785b88f0f0104287874f8ace258c4b090d722963ee2341c06d11d20bb44e742ab85561a9a2ffc61d0c46152a06bc001026200142ff80d70b9e439206bc0050bfe035c03c86830fb51aae31086270a8d1a0e03680010956401c36c8491129224ec34190110f163c4a341c0010db201b4248914b134a1aac804848b13723f2c3c687030d5a209c806460380f226e22dec5bd091117fe00280d709161f6c301846709de173c3c2800100da12ac33482171f3647448ea894b21f217fc2d1881f1f31180e00087db0c0619a400280d700da01e425587850d0613ac2e78f668d07405c7b981e703da3e4c7b583bb2215180e06b806d00021f6c25586d9092225244a5893b21f204c400087db0956279400287850fb601e425580010f1a1a0c37a89ab08e2270c1dd86031f111a0e2458548826717443348f1681af035c099800500f2152437a8471077644722a6c0c1055904ce002848721c9035e00280d702663fbc2e7911c826700143ed84e5090e3fe206bc7db000a000406b81330f1a153403c84ab0f0a3fdc36b8001202615a488e896112760eec2ee89a908e209d438186f505ce1a0c3a88ff28a9b000406b878d026600143ed84ab09be19a42b4893b1352153435787030dae121c3c282171f35153610b84871f15035e3ed80010e9e153409880d68a9b3fb4272900681af1f6c3a780d7000a00042a6807909563f2c4d585bb20161e1c78e454d8fb61d3c06b800500f215344dc8fc68a9b1f6c053800500f212ac00086fb1f9609e44d589bb2016220c80890e70cda2f9441b8217201e15347c8488380f226ac80582e70ef61b543578703134e269486b85dd13be1d4478e871320120b543d7887306cd1d3e000813100021f6c002807909561d3c7e384e509be220c473918d12f9239e44181f312f91d3e00087db000a01e43a785bb12f619a47888fef09d6239c88e4f1180f212ac27284df1e3e3f7c05a80410a1e22c41028f6b231a3fe24bdc00500f216ec4d5854900021f6c0028079135619a425584df0df609e4173897b13231b543bd856912c224ec2ee89a90ea21a0c381497b9fc6465479047878ef6040e4ef850f02051d3e0028079135615240028681879e271a07dc7f321921c0a002c001000a261c07d8f3f00021f6c25580fb1e6a001479b86811e761d3c3348ed88e9f1e343c78f4110423d22340cf3709ca0a1c7a0426d9c8e17fc283919081f71a04036800101f600143ed84ab026209b47d9874f1f7a3eec33487870ad225848a5848f23aa3f042e98f87077e07523c3c0010f1e) (q (ReplayFast.packedGroup 6 0x1bc04e8681203a0134764855109de04c4362903b04ca062c83c84ab0d0240748499123072a42647c286b9008a0ed2163c1ed17ed062e037811f212613a4844818b1eae01b433488b6831713ac84a86d90026417427490890f1a1a0480e804d00de1b4413182650822117c04e84ab023e424c0a48f2f05c245ac16381690cd2269c4d289a91122452c49d83930ad63ec4283816d09123e142ce81ed040a00f40c54681802641743bd86a909d61a02354d09300de1acc0a890890ef60524009825705be417479782b3111222c43544889809e004c26f854312821b0c800888923d5250682e9089212e1e0c84a87bb099a336a359c01320ba1acc354c6a91f61236e2c89186916f004c82e84ab09be13ac8428c49212922c60da9093210a179c2e984b519ad222631f88c88ef7091c03790930026417483c877b1f620a3413f9095207601e4444815102ae13b47ab8f2f052a207c03480b51f0a42641c188e691131dec7d8909320f2079c009905d04ae01bc84484c1042e3d5c0a48f2f05be0c4444482b30a1e029c66a48898aa241e412b905d1e5e0b7c18882b30a1e301a3bdc0130d524172037c77b00dd1f6e1028b7c88e71694239477b80264174354901d009a25ea354c28d04fe42542e7903a8d030a3484a46038f1a1df44a090888a5f0b5c12f406f9f6201bc359426d850e40ea0a3c6b31f6101be1368f2f00923ec4849801320ba01d405580a90956051c81d806f061242142e986e70926251c4a690d7135a07e47c2827f058e407484a912309d6426485690788613004c82e84e5050e42520a3c07504da3cbc02480a9015602fc849801320ba094406b90970612421423084df09ca138c4e3803120f2425484487bb06ea1df40fc8f8502ea051c2d2859517b50c2603a80d7212e09b47978049015612ac05f8fb12126004c76480710ba61b7c2498947129a435c4d682c7212a13ac09886ef20f2407413c86bd008e4534184850701fa45cc20b82dc892b1504844426da1260e8c7ab826d00ea031c009905d0156013c0269079203a0b7c159852f02762e52136c3a31eae01d4063801320ba09b424a908509be13942719079212a4224188878d0a1e2f643dd828701ae40ea24ad0931f620e8c7ab826d0956122c03885d30bce125484a86d9058e472c2494495818e13ac276907921120c442878bd6858f01d4009905d050e0a3481d901d01ae448c84b90990efa3d62136c01302764172098c6ef0d8a03ee238827904ca254c131406ba1be2222009c06b207601e400984ab01f6056c24a80b120f2424c2578681210903ee8449093002612ac035903b00f21334260909520f2444437786c313ae220a009c06b207646f484b8079058e3d5c009908500da23a44a491b3127603ec79780b504da4224093810d05ce444484a877b0262424a136d09300d640ec03c815b092a41e41368f8501f63cbc01e82c71eae46f484b8013210a23a44a390d70b4a267c23990950d521bbc27684d58f6e1c3a24ac04f09d202aa07dc2c71eae01ac81d91bd212e004c84288e9128e435c03c826d1f0a01240aa80ab01f613b4274909521261fcc83c41cf8da2098a098c13113c903ee00982c700d6180c81d401380d640ec8de909700f209b47c280131e5e01240aa80ab09be139427190792126425484486d50ef61abc07d401380d640ec4e3839f00f209b47c282c71eae02d401e849502b6138c4c480ab0162172c027804d03ba073c83c901d1f62115c123806902d6004c0e24495a11212543349092892b09b47c28205058e3d5c844812700d640ec01e80b5018e01e445885070a1e41e402784df0906262446291a9194501ae1638f5700d60e8e10b8fb080d70b1c7ab84950746047c0ad908902aa3cbc849826d1f0a07b41028669007a01ac84288b703ee2fcc4e98c4c80d702d40358841128e252476c88ab2366236c3b980d5021a091415782e708820d7a1d1d093092a09b47c284d5212a1f6c03b888320f201142d283a309da139484490851082251c86b847308de1aa435e850f203a3cbc02682cf04c50e8e1d187db8fb63ec226ad093092a09b47c286db05064074891804d2132169c26a908512f63ec40f183930ba625f6446894a8fa705ac05a803d0fa525ee03b8f9c89ab01ec05584df09c613523e9c4590fa60e4a2b4c04d04bd12562b4908902b612ac8498495212a12ec263908520f201ec02780aa928314ec84b4495a12615a4844815b09560b1c7ab806b049209b47c287b7092a41e4257908500f61bb4055870f009a0124360901d1e5e42641c180b511ce0e8c7d848e7808a115c0b5898f243912562b490890f6e056c25582c71eae01ac124826d1f0a013c361888300061c3c03d80771e5e1b4c8428fb1016a00f422c816b0ba6224c4a784948ad312ac16385512126133425a84c1212a421483c807b130a1b0c800895d0cba4562136d09300961f6c7d8807703e602a41638f5700961f6c7d881f311ce42140368077023e056c0aa90891e5e19a425a80b5237609b481d91bd212e23a44a491b3127604342b482e70ef6444484a426d896a07cc03b804b1082391c4a5850f21f241e42759095231a172c141901d0da209b2473c0770152047c0ad815521123cbc33480ad116f422425584df09ca41e48ca90948fb70b1c359c2171ead14d627280aa858f) (ReplayFast.packedGroup 6 0x5a60048f0d026e1e0c28785668263005c84a8033002a0024786813120760a0480e805b00ae41e47c281d9026240ec0b490850dc200247868065212607bc0d041d9801204d4786416980123c340b481390242422429e8f5682d307640048f0d00ca05a404c41d980120c0c78641699142227c86b88b302d23d5c29e90890a1e0764849416980123c3403280b505de0432098c0091e1a149c8888f5705ce018405a8121026202648f8889e826300242b58f0c802f00cc00a801700123c341448291051e40ec82e901d00b6015c02990791f0a3cbc2658131210a019c0b48fb1077609d417382ff1eae02d4090921682d3002478681e106120b1c8448f5705fe054c08e41318d5e002478684cb051e4074148905d051240ec7648603090e1bec7ab8fb1136e018409081e1059a0e4404c826111421b3c86b88f12131023e84b80091e1a3b241648f2f0262023c80e8169212a0a2414884bf20764174309908482d3023c80e86c504ca098c0048f0d012e4174136828520761bbc1e48276812f424c25580091e1a12f4267908521121bb426a408f80123c340478097012a12ac7978ec9051e0a0414590952076417412886ef0a4e173c7ab8fb1016a0bec8428461010e271c4db8279130a0e7c1f682e70b96197408688b9235e07142f281690c4643f217dc0091e1a12f4849413180123c3409882fb212a0e3480e8281207615ae2e781e51f610e36362826500123c341ca8f85060707bc84942fb80123c34098809303ba00d4764828905220a3c81d905d203a0bec0108087010601fc8428fb11eae078405a88e91f0a251c1ca88ab04be06a4157820301a90bee1d189b70d1a0994131838d058a0bec1fe83b704e904c60048f0d006a3b242b5908506063d5c03081210132228444f88ab116604c484a828905220a3c81d905d203a184e04386fb136e0e8e166839104bd04c60048f0d024202d40308131203a0a0481d80871ff64442098c6ed00123c3401a8ec90d8a098c15780d90a0e0e8c83c850f2112138438787b720ba0a1481d808702610e8e26e84848607002478680350c0642541d1830320ba4224293813920760a04032901d01321b14452826521f20e541cb8f8521322084849909b0cce311a301c08100123c3414482912076417417f85b98df609e22b5c0091e1a3b241849089058e3d5c181909505120a44147903b20ba407403f82ff04ea09e41d983b70d1a14be13282630722104616283fc860700247868ec9074641740a9852720760a0480e86c504ca098c16682c5071a0ff4181844922050e8e0048f0d1d920a14145903b203a01fc09842c7806a048416343098dbe019c01a81390343068424842c780c20b1a164c0091e1a0b2480e828120760a2c82e828f212a149c7ab85cf07450b5e00481e51e190b260048f0d059240ec144828520ba425416783b48593425c0048f0d1d92062c184905d05220b5c84a90890d8a04c42e7826504c6021c03f8fb1072a0e341648f571f0a0ff409581e1076e0f548428fb100123c3484985e712ca15e489e430983160b3c131919b0d1a1a3c1c689b705f6007c13b82ad076e0ff216bc0091e1a3b240a28291212a1b1409885cf04ca017c043807f1f620e548428f571f0a12e401b81e1058f23a40d0d15b0131062e1c8852e828f02d410280d4817725b430940138d9e0992004c1470026002481d83c9138d00260a38309001101be30a85e48027051c00484df20f2424c340901d009a099436790990b46062c84a868d04be004c82e84e3211201bc05d807b023e3b24143903b090e271c13c81331f620ecc1db82e705463d5c03483fd05ae16e479740098316425405d814700f61a0480e804d00de424c009905d0c06068413286d10d9e41e484c80090b460a542e28d848343004c82e814700f6062c84a8681203a01340d080ac84db104486040098afe1eec379800883430a1c81d83c7138d002684a905d001209e4136418b828e01ec340901d009a1b1427282c704c902ee0a3807b0d024074026806f21263b2425580ad031642543628ffd0dda099432e870f0afe4224260907903ae47ac05d863f0342429a0c5c681203a12ac0379093098e13343594147828e424c84286a9212a12ec037811f002641740a481571eae39148444147828e1a0480e804d1e5e062c13284110ef5062e84990850d52425425d86d903161a0480e804d0da21b3c83c90990082471c49c914b072615aa3bdc14700264304354909503161a0480e804d20ba09b403c8275078e02b2354c18b210a1a0480e806f21261aa425784b50d6741e4844857303ad1aa6340901d009a1b14132818b00de1aa47ab8075029202b479781470822062c8428681203a424c1ca81f71f0a08347d885e7040a174c65046a98d024074026818b042e15ae26b8fb0876b1b14131414783161a0480e804d04be051c163c3d50159051e03b8075028d062e8428681203a013403790930026417476484ab014e062c83c83b5211205440ab84ed1eae3cbc84a8041016a0b1c12f82630d9e42648e38939229623a484b828720760e4447642c78db241e479780410d024074026806f023e424c15782c704ca1b3c84c91c7127224f48a590df072603547d88203040a465c7c242c79e5e41e4340901d21261044891839521323e142e2820d0b560b1a1dad0850316))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc18c4e458cb215ec33b45958de206ca0bac59502e93506140902499b721d44cf4cd790ea162433e4991932232441178ca295eb2bd41178b1c85e30e9c10b82f099431b2c1324c49886e196c4098846988f18f43bd4bf7886e102c430845317bf431c32482d510611ce61eb8738914b102c1a588a4971716442f14b4581da431a4f2c4a10d4d0ea613583a893c7328c0768bce93a715f48d049cf90fa270e31d877a937718ec45c49b9874e085c17c49ad8e9226da478c87d0ef7196433c473988161dec39c835716de087c1168bf3189a26e430147398ef6102c39c8c4d045a088c5b789cf17e51ce63bd873911e22fcc10f8b6f135321f44d2c6590afa18ec33d48f18816313c301863d01da21f45b788f118a2114c21a8433182e30bc3a48107066610c41e988b9184a312c1b5826b03861fc41d682f9120a246a39cc77b0e722dbc10f822d17e6313443fc63d13511ce6205877b0e7221fc31d899f8e7a20c239cc40b06b231341118bf301da083439c887b08a51ce6205835907e60b8416d873900ae06823bdc1dd044e0874114899f135a26944dd89c3194603b41ab81dd10f6114c1f983570afe1dea4e1c58910fe19f23bdc16302ce0b6c03a877a9377270c4e989e3137632924f1c35703ba18ec35489e3109a114c458843318fa22e44178c8d03aa35046508813065a1fc47d049e383ba21f445c88b1079a07546a08c7d13af0cb47d149d39946273e32486a8934b266c4d2863d1aad270e1ab89c31b1a271621b886708a5270e1ab88f1194e26ee076860293730b5431e887d106126de4f1883a935b089410e8b8504522f3c1138bc10cb218f443e8678935321fc8d149a5933e266c35489a3187208945e049a38456089c5b7499f8816105c4cdd1450442087461c4991844608846ab498786d609ac475897f920a0bca45bc8250fe20dac45b4953881e22c24a6c0c704ae0b6a4a0c3f305b923c621b886d08a5069e0d390a091db20dc74c48b98cae19e245bd181107922c61a888a5886a114a448c7f110712226202863101a61f260c482088ef70134056471d92ea27b2370c6cf04c11ace7aa82171f591aa607682128d1f170c340c5bf00b22772309c05704bd181636282608c0718f4867456b8c7a084a24ad15b09250ece2728ffc87471b0c8eb430380fa42a20b4c16f06f1025e17b890511d5023e3d0870e802f16ac7e44009811e005c0048f0d01ae40ec14080972039035e03f80d6812f00247868289050a425482e86c5012e207c4108169074620b20b4c81f213214bc7c290930b4e002478681ef1042426c047801700b641e41d9893f21f218143338494811f0024786808f207605a4140830300ae40721dbc00d12160e221d9c0091e1a00ec40f9093238e4262187c00d11e60b02181c169011e40ec0048f0d05020a2480e81d9212909b601b84c908e505a67c28169212a023c81d800905123c320b4c08f207600247868169050240720b4c0170dd2002478680371eae0184362826d20ba025c410881f2136424c84c81ef0b4e0c0c04c88a1114a435c87c91c70c0a41e4333816921110c0e00481291e1909b6047903b00120a14786408f80123c347ab8061011e417409583030766425413685cf103e3ec484c830f1f0a0784145901d0eea12ac04c9093114222942d390d721f218048e385d3076d0c3e1d99095011e41740048f0d061e14be02b81d889ab0ff4208c7c906f10ede83c84dd21090ece0048f0d011e0a4482e439b80ae1b3c1cd826487232f4424b8bde871b0154241430b8da2016c24443038ee600247868f57011e417400b8303212a1e84844838d06160c3e145901c86173b2400b86f508e20ecc13c830f06160ff43628391083209821c6c5cf1f6209b40048f0d0256018400a8087210a12e4145901d071a1b140ec826501323e141bd83971142228c0b59099112224ec0c685670b3a16ac283848920f10c0e00482911e190b1615683fc811f005c37a8f5700123c34764830104f209dc00f8015011e1e8c84a828f203a0edc1d983a307fa0b1438e82ac811f005c18086f504f2021c842808304ee0024786806106061a3c3b886610876211c208808f2129104600b83010dea09e400a827700123c34764828f203a0ecc22883a308220d7a181c01706021bd413c8083010e005413b80091e1a3b241819095051e40741db83b30a5d0c0e84280091e1a0184047c08f1f6242140048f0d04da20841e783cd2126179c84d83650ba607a408f8c65187e026442a91c91149023e0048f0d095612cc047870e85f70e5c13240038d86139c00142d780b24012001c05500050b3628d8957124d0b2649d88a284db00247868033007200dc80e8f8503b31b140d0c39504c905a63db813189ce1c3a047c6c320f1005e84b80091e1a3b2404780150066005c84a816902623cbc02a805300a241e480e8f8505020a2c35e903b20ba1bbc29389b70b9e3d5c22682d31f62018416b81a1211204b404c88a121ae11cc84941a182b21edc1b34169834241740ec816920f10766361809682d300240b48f0c83430024786828b203a016c83c81698992424a098c017212a00cc00a80091e1a04c482e8285051604dc81d901d0dde173c02d805708e23ec483c8f85073e018c0f0816b0132227c451808d127607142e581692112443484285d32125) (ReplayFast.packedGroup 6 0x15224cdc0c7020a058a45ccd270022268c28f899b124e22e439c4d278a3e00444938739133618f461c82251782274c28f80111a2f249c4388738989b106c41749918b1e17c42d84927845208bc61c47399aae089c62640118a3e1ce47898991002208bc66c8401124e0c6c69390c7018e0cd412c87d1103a0f3c6a1836b070e244447c82c31a0f1c84612c6491ead2f3e3248d06924f0044117822b179e108c4c883e5124e431a57ac8010876257e3308846924f33646c5833d0802031c0778d7d0e4a192420d90b3105e349c4268447126225dc61248fd8c2a186479d47cb88020c8c7c743e58c92106c437882e802326446ab822d1782004479a8d508023264466583e500221c843928d590d9f192420d886f10611636367826687cb101468b831b8c9242ca008cd57045a2f045788ccb13222bd4324841b218e341c859821101ba039c0bb81911aa600c4008822d1782026c68b80c70c5a193c665857f022a059418f835519f2466c7c982590c1223dc47c80011a6e25b433481cb06360f94493858d0b1e3554284c65d0946178a1f2ce1f042e37aa18dc60f0a1216ba008cd57045a2f045788af51322431c06e80e70c92341c0c88031083608446a990b31a2e05dc063862d03fa356418d84fb0c1e04540088cf91ec623dc47d896d12b60f94426866b105e1f442d840119aa623f46ad866100221dbc31487cb0a36166a47ec64f0862213c1f2899321462ebc41c87470a3635543f883cf1a6d146e32e84a30a9d0f962ac862d0c9e19bc2f68d55039a128c2f38813102e20ba18dcd571ab21564316864f0a3625544af88fd1ec633e418d892507ca0ce4160431b8b1e355418d884d109e356c7c2c43d0b3f1ffc32f8846863725144ca895f11fa256448785590c5a193c337859f1f090c5e18d83f3062d3e7632e81c90bc923160ce88c49f37218c7ccc7ff23393e563ff80109f270c847c7c29b05813cd607790c69a0f106c8504d05818e1822652c41b194a431a653c3350c1132962929126991b03bc1074c7d8df209da625c3210c1131263908c16985f101419c8c2584b20b0a436c86d081e18ec624882e982f103c4184c0584b20e12475c65508621fc44754bf380fe09d25e9c29b04d60bca5e8c9c70a912eee3a48baf8862195441d451f87ae147a5c2c50505f92dbe2ac89b695071b2c131469d8d2e1a7253fc63d2359295619389ac94a345f441e48eb838620f4852821a8a3f21cc28f4603801a23cc15e451f8e7223ac53f8603044a08a4528840d0a3e0c7c190833908a610d46834a5199b222e45ca451f8c0608a41128a7f11d6147c5e88d8b117318f44e9451f8c0608a41128a7f079a192428f8bbb13a6350a28fc40d04262a0c8508177018e06dc304851f117222c44e98d0491730f4c5d7451f88520a6c13588b905e61d1c3a48a510a3e274c5e94a519b1a198489448b99202240c4bb89191ec60f6c1d3460394fe23ac39c8c05189e180c626822d16de192420688b1182e0c9c1e68c2f0426428454180c702ee18241e98c248c1310145284603881a0f3461784290c7a180c45c90a1018e312c0bb81c3180a313c54188b918960f3461783390c1129461b58259070a3d0c161460994aa2944304882f18a21f443f187f1184a0dac2028f3509192a0e390883094ff23ac39c8b8517e621f41e68c8d085229fc6028c4f06722a0c4a98f8e974b1b2c1304a8394aa29443044a7f97e621f439c88eb079a32341e98ba506d62e1410e8c73194a101419c8a7f1506103c30488b1194e31f4412829b19052fce7c98bf3044631327c9c21d0452328a7c7cc05182e2fcc6278c51053609ac11186550e923134179890513d620f43f889bb18953e364008846970b3e34112821d17093e365f9821f16dd23ae20788ea991b30bc10e8c8c990709ac1784ba5984a087464142f188520bc2475c87b0e723dc41e68ba5045a08a46028c17185e2dbc216829b06ba21ac1e98c51184a2094202836b064209ac178c3e711d6246448282f0974b21ec1e68f710e723e345d28cd9189a2f3c6828d43036e0d74216829b10d60f4c6c68f931a4d2e9643d83cd1ee21ce47c7845310d60f4c20e8cd7172a2dbc5d28bbb17a62ebc14d81b71f272094202836b04d6222c48b83a69f1f0d745b7821d1f162e127c6c87b044a087c6268bf31f1718f48d14f878a3618343374f858672096415e83e3070d3dce07790d09ee310d41a984529edf0b0c7b6cf4307153d9e3f0882e9ecb103c43988b09ec70a6c19382c09eb309641c34f57883620c27a4c8710cf1391631e8e449e8f13fc2954f4588023cd4498844707c20f7c16083891e87243c47b4f3592ee243479a4f418836084279ec0c7218d3cee2bf8761022e152a79cc1770b5d129608a8759094a152279ac2c107c60e22799c8711e631f8c4174f2f8d8e478a088c50502213c86212883890f321e42bd867c8ef718f4438877a8cb71c742ed45958c76106432d885f087620c442388490e66165266dc41919b53c660748f189e3f0d0c2234f1d8e9220ea78cc0df0061044608882fc9e1b05dc1c549e38d9247aa39cc7391e1a0884117822b1e2626444f190c69e1b1ce47864f17a2fa20e2786cf0d1e2721c44e14f118cb6217c33c4f0d883226446ab86490d5208b45e048d59232235266dc63b19b53b6637a82769c8f)) (q (ReplayFast.packedGroup 6 0x6c00e83f90c4a016c3948e4a877b0fec1fa8a01062a186c31086270c4a427c098801b003a0fe41de85dd08ce3efc1468db90e531bbc36180af0d4e207c3e745dd877a368c15b83ef07f60b8409883f514020c6455387770e260b9c313861b0a6636c44908513135e177408b8b9723be3f821dec3fb07ea280418c8117026201347db861b0c4e013c29983ef07f60b841fa8a01062a2a9c0fe86210c4a0ef47df8dd1051a3a3c3c285cf1d2e389474685e50baa31dc66f80cd17350ef61fd83f5140204c40268fb70c36189c027853300961ddc389831505ce00cc1f782e10c4218941de8dcb1242144c4d78b970bba04fc3a880010dbe43dc7ff43bd8eee0fbc30d83f90c4a0a341de85131bb2371c40f8ddf0b860e7423ac5ab0706330a1dec6b50e2607f463a8729135e26c44d985dd220a22543a8847504b61b4c36e818908e20ef470d4aa78c4e07f430d8ddd1b7a0adc027804b0a663a4c70b8513154d3f861fd83f51b4636cc09f90f71b693efe7df805b009e36aa7dfcdb1009a3902762c3bb23613aae743853d0a1929b60ff81dd03c238741dd81d0940328045368eab1d893ee602c8e049d8b36ac7e4829104f21bbc7254eab94da28047e4828b051a09e43778db894db28045368dcb051a09fc6ec91111b992a961008fb894db186c3138131009e14cc1f783fb05c228045528fb7009e1ddc7558e410a2632ec67182eb065638e45368b969d57013c146827f1d56144c74791111cb93aae13f86b700961ddc389803303fa32ec63a872919c60cac4d98b97112a0284536825b180e05fc7034aa59c9e0a3413f8aa4955f07f45534a0182620fbc1fd82e10c4e07fc0fe861b0402442402b853314023a4c6ee8e170a260adc553c20518e92a9673491111d79280630d8627040207fc88485330262013401983ef07f60b845008da3050a373413c86ef05223762500c777056e280428986b5124232ec67189b105d60cac8828b97229a29b46d684c50afe3982536c2790dde15fc3dd4a019b620a1472e82790dde0a44747413187de0fec1708fdb02620fbc1fd82e103fe0fd430d82011f7e3f847db8aaf154a0c6418a82510062117c755850d140237743bb8ac1154e37643d98830940307f453680cd0a2628047f3858904462af2755cfb703fa29b422f8ddb1c9a3a44066850f14023aa40a88dff851636ea552cfb7155e07fc1008aa51fc637fc76282eb1cce1cb6128872c9bff2a94557862703fe188410085110a2637fc7f28eab0a8a0bac2308feb1cc137fe31381ff0c4208046ff8251006211842a74fe583fe080408e857f0af23f9c0188693157e12147f24fe788be2b047f2c7771d253f8e55281ff0402376c6ee877705d60bb46e68dc504a20474018845f158215fc2864fb79fc63edc6ed4fe19f7e04c41f783fb05c2189c0ff83f50c360804298853308be00c412883151d3237fc5528fe31fc2376a7f1c2b3056e39326ffcdff05da0ba47344dff8c4e188430d86251bda0bac6ff4e9984023a627dfc13107de0fec170862703fe0fd430d82011cf6373c73e8e3d1fc60ae4298853308be00c412883151cb22a941778def1d3315cc08e413187de0fec170862703fe186c1008e991cf6373c7df8e3d1fc614c4299845f0062094472c869b0d260a0c73c87a102613f8e71e82b903fe080455785110a2639d4738845f006209443498e59090a13a47efc2811b5d3efe1f783fb05c23f6a74cc3ef07f60b841fa8e991f7e3f8c1898fde9fc337346e28dcb05d20ad45524fdf9d32189c0ff861b04023f8415b8aa5065a3f6c7e38fe500622afc3d085311fbd3f96313862108c22b043d085469fb707fc1008fda9fc73efc1f783fb05c23a64313861b0a8214c47ef8fe19b9a09fc1438dcb076a37627efc1ff04020adc557850d0a224424730827f00013f6e131824f0d2200c2557c1ff04022abc55880308a1b3f6c288850d1ba13f6e6ea85131d153f3e7e384eb1f933f2413f828b1b593f2671c82851b553f1e7e3828d050e38e27e3ce4b04fe39927dfc3ef07f60b8474c81ff0402399c7df8031049e3f1a7dfc3ef07f60b8474c8e671f7e3f1e13f8e4c9f7f1a441314fb982a2047274cc62703fe186c10082510062117c34885331d32376c7dc82631c993ee622f8e910d221bd41598ab10a1e3aa41468ebb0f420a2c38784ed1b753a6630d862708be14cc7dc82b515623a647df8fc1851a37627dfc61b0c4e117c29982b515623a646e8850d1baa0fbc3d08ac10f123efc6f14e99856a117c1f7861b0a261444745828d1d1e1e8456087891d323efe40d88329f731a4422f8fb9056e2ac428982631c812a9e1f783fb05c2373c0ff8201154e0944018828d0d223ee61318dca954f373c1438dcc954b07fc1008aa7154a00c27dbc2b51b953ed63208415225525f62e8897d23a93ec61cb82609f43119423085e29f271b2436385be9f1f21bc20d8649189a20c43ec8dea8e371c6c3144f5784a609441894f3ba18e01445e74f01847609045b14e1f85520c626f5c7370e561a9a6c5c707093a13ba6aac6cd05ae47ac07a82148587188c30f85e4857f0b0c1ee82be801f1974007854e9a8708b469bc2231705349e8388f01096641f268bc79d23c522e61178a608a3f045430e86230a96153c0ac8087062d004600888b90a3e345a4d1c1150946) (q (ReplayFast.packedGroup 6 0x1ea428687290d2a1ba437786ed0dd61d1472c83151ce63a0416d806502621f5402b894f1c12229c0f780988e5336bc7388e7709921ea435f870f09c239cc033872903e21d4609a80988e531324450889f21ae452c8ee87d51cfe2044740450d8f521afc28685fb8ada1c3a286c3fb07ea1ba437786ed1cfa396418a8e7300ca04c474c8def016a0bbc90b43bd81aa39c40658daf1cee1324019801b003a017435f8dcf1cea451c2878147077a1c5435387c30fb239fc35c8980877b0ef473b8e7108ae1afc30d83f90c4a39f4386850d1036205473f85bf0f9e3a0435c85a3238e1f1435386dd164624e4388899c8a1b39d473b86210c363a0c33a86670efe363a1dece751cee1afc310861b0e1e1e9c74186750cce35f20a3c6270c421ba437685448197035402e8e771ce201340258e0907de0fec16d8dcf03fa186c31285a50b820ef473a91470a1e13040a38ca91af6032c0518bd4877b1afc31086250f5213b438786ed0dd639cc74085e1095e17446c040d580ba373c1fd83ef00b60b6c06a41318402047c090811d1bdd035602c8e09009e36bc73b81ef01aa013c6d786bf095611e427384dd1cea39cc18492131cf903560278daf00b2186c31280d50a42400c44340d59cee39d4267801080bb0fec1f782e10262035473d8dcf00ba39c40278daf00b2382473b81ef00b638f415c81fd0c4218941478281077a39e472c80af0b9e1bbc74085e51c4611c42ea8c77181233940c483c719890ef60278daf00b638f402c861b0c4a170c147881f1cf1017606a8dcf1cf604c4019862703fa186c31284670d6a144c299805d057238f402680571b5e382473b85c1099207bc13685a5128632a445380cb01322f54033806500c239cc72c81331bdd017630d862708ce14cc06a8dcf1cf6144c09883ef07f60b8402e80571c12119c30d86250f1239da02ec61b0c4e119c29980d51b9e39ec289813100660fbc1fd82e11c7a051c6d7805d0a261ad41de81dd03ea39dc71184c900c604d445d914c877b144c60382811cb2274471181e91ced051e0fe8c750096081470440d582620fbc1fd82e10c4e186c0a38ddb077a14cc748850d1b7601347db8e4d0bf6035405186b71d5213b41468eba8d6f04fc2878b9681ab3a8406a8dfd0d6e3aa428784ad19a91ade0fe815102f22e5463980cd19a905e62578eb281ab3a840268e4d0d7a091c0258e1508ae00cc0fe80b5024a01b41028b7d01aa028445488af17d22204471817904b517ee0a381310a1a36ec0268e4d0c42189413f828d1cce3aec24387850bca0eca286c14707de0fec170850d05223aea286c28b1c9a1b1414282611cce1bbc23ac3c908e10ef602d804f1bfe39320a3c13107de0fec17086270c360ef43948475056e1d440278533028e028c2fd8fbf0d6e3a2c286813f172d1ade276828d1d1d17ee15b8513172e0cac1a28cbb0ec2338a0a3c61b009e012c313853308ea0adc0a3851319aa2abc7088cc30982383429d8e0e828f189430d804f0096170415b80331f7e3a3470581471d16143409f8cd519ba2e5c2fd80a1180d051e35b8247056e14ec743828d1d1e051c12d8383103e3a520a3c45911be238486f81470a8237c405a812500da03545cc817d1101051e08f8151028e37c23a8c3ef07f60b8409883bd0e5211d450087510a263efc6d889af154d1d4639483bd02620fbc1fd82e108ea2484500853b1b6636dc15b803319863efc6d880591b4e1d4447090df1d5615046d24eab816a049406c4cc38c4e186c23384af0a663352500c131077a1ca41f783fb05c211d449086270c36330c23385130a662802661cfbf1b62139c553c28d1b71280609883bd0e520fbc1fd82e108ea248415b85411b4a04940ae8b9692430adc1f783fb05c2189c30d85311b6a144409f8aa68ea31adc15b825b051a0e0c6dc881f1b7d11d6313861b1b46013c026804b0a663edc6e5828d1bb211d43a8850d1b8e374430d86251bae1e262e085a519b91d466e38dd10c36189427687a10a76374c40d8de31bae17043c484af0b4a361223acdc71b9637441f7861b07f218946ef839d0b8e11d2394c729077a0a446ec86e91bb20fbc1fd82e1050a0a2c6e68dcb124211c2394c3bd02621ca45008cc30ea20a442a08dfa8ea30a443a88e8f00b63a6e1458e4a8ea304dc2598750998714ec1488e9e9403189c30d85310e5204dc15b808b07de0fec1708a01154f059c5cb4a018a220a44753472985161ca24d8c9b11d36133c74e49b1897212f475149af8a0e221c1f7912c9307207c41947298e52022c7e483ef07f60b8430d86c51f6220ca394c3bd0dd20adc1f783fb05c211c43948921879218123a8c51313051ca6374847107de0fec17086210c4a173c0578e1d1ca639242f285d503d20f3c60445dd87f218940578750877b04c400d801d07de0fec17086270c420fd430d83f90c4a427c5008315077a0a2c14889210bba393c3948ebc92430fe43128dcb1bb21ca636286ef015e26ba2eec61b0c4e04c43108625213e0fec1fa8a01062a0ef414582910bba14cc18c8033003600741f782e1026e1ca449085131d55248615b8117172d1ca63948e8f0d6a248428984b3136244148a64729856e1bbc1fc86250b9e02bc39486c5135f1a9c3a8cfb10f9d1ca6310848b0c4a17ac7208e1d1ca6144c2eb8cde8bbb) (ReplayFast.packedGroup 6 0x253c453809903ba07ac0f28e1313a238ba52fcec51c5d260623c85fb1b72174475e8dd9007e297c74784b3024a37ec4c0801094bf00fc0ff820114b7442474d478b9b721e2c01f403b806a00ec6e84a5399a2288e1118c709403280450f8b93064e2f2a50fc32306622e7a500cb9117560cf45d149af802e47747084981840215e408e45fb87de186c2eec821103e20ba2e8c05d0f3a17442ee86bf0bf6345a457c8af097a12cc74648af9d0e132474e46b1807200d46e545fb8dd217ea2eec05d0ba211e401f8db90e2a0a141458e651c96094437a86cb1fb6177400e86a68ba3017423c83fb07de0b6c2e8879d0d961ac410081ff221214ec40ac4f500211e2e1428e648ba3174423c805d0f3a0fbc1fd82db0d961ac44c088150a7601743ce8715007e18841fa878b1042211a3c5c6e90ee2150417388af1bae3a7475c8df900ce1e2a4d3c0b514a5260637485d100ba1c541f783fb05b61b2c127861b102a260441787d90fc61a9c00e8264930314ec31286210bc21ba410081ff07de0fec16d910900ba1b2c127879d0e2a00fc30d83f9103616fc3e786a710b626042a08775115e15e42ba8a29133b288c2f68a1e93030fec1fa87710a820c4a40ac3ef0c361df640a8811105d174601f847900ba1c543ce83ef07f60b6c36586b1040207fc884824f0c3618946d88db90dd214ec6d98db70efa00c4353805704ba369c2e085a5130236b403988191b6e36cc0fe86210c4a37042f085d0930336dc6d981fd0c42189423880d70ff636946e085e100da17462e8897d1a5a05fc656477d8a761df24b2c3c904c91df600e8db71b661b2c3ce86210c4a099440c8dc10bc217445a6834307a62c02358c20103fe4424255853b0e521ac46dc472989561ca425986b11d3d1ca62558e8f0d631ba4387447980ba0fec0ff83ef040211e44b2877d0e52442416d86b08e5314ec4c084cb097e1ca24c0cdb3096236c23bec479007e07fc100899d22121df43c2496588f207fc1008965130244244cec99d09961344745499d9b6a130c6d84981807e0a443c24965807e0a444b28785007d259623c803f07f607fc1fa820122121df46d884b11b6614f418c82870b7236b223cc03f052211e2358c6c90d6105160a281371ba922be09581371b891a0e31386210a8911e623c8db6824b02d40928682911b01b45294479807e07fc10084790efa36c48848785851a36aa3bec291007d1ca629d8e868d63148468b4479807e0a4423c449583fe07f402b81aa88f31abc6d18041051a0a1c6d58dad08f21fcc8e38da7073636fa23cc0af1b821b5c49c90d72296269c381877d0f1a36f46da86f5101636a41c9853b1b6504c638a9162807f39dc01f8e791b9e01740ff81fd040204c423c888d0d623a0424a8e230e5225943c281f91cb2382410288af0062118454985d31ce522be12788ae92cb017401f8e791cee11e444680111b9e04c43588e81092a07fc1008daf03f6259401886930f85259622f846109e91ca66e7803f1cf204c402e8e7708f222343588e81092a188431285e30bbf125c008449583ba07fc0fb83bf1b5e076c01a81350b96177c73986d900ce125404c46b19cf207fc310862504021fac35883cf03b6178423087288d631fac73c81ff0c4218941008e230bca1754358872903ba117c2308e711ce613d4038897d03f2169470446b183fe080458c8b1b006111e60988e77007e39e4310862508f239640578e8112ca388c2f286b1095612ec4c48e728d6317543588daf014a0042358c6b103fe08041478e3d2212015c7388e0904da432c787496583fe188431288e18776076c24385e0826339dc01f8e7900ba07fc09881d303a20eec1df8e5908f2189444691ab002104c673b81ff0402388c098892108be238401882511cb124860ff861b0c4a080473888e31c1217042d281e314be296c01848e383fe07f430d8625073306ac1cc81a891c300fc73c81ff04024424457c2831c79223625584c7099a39c473a86c90f1104c673b803f1cf2373c0988e5908f30a0c1448e3d009a36ba098ce231cf204c4027804b0f0a22bc7388e091d0224fc26385a503c61754446413188f239cc73c8e2307f618841fa86251b5e07a447080af1d0217942ea898909f215e487b813116e9238602d88df851e38f223cc0331c4639e40fe86210c4a122c36c84bb0ba60e4c03885e3128e253c86b88a7115e36bc0f4896517f2026427a8479019a3152457c04f009639c43f98e0891530fec1fa90f68d631abc3588e7100b638f2443c06700ca018c7398e59090e388a3e1c28f034238f23c4c52109091ca6018824f04a2032e71e82831cb100fe10081ff019600fc1de80308a1b168c4be43bd9cee1184739845f1ce2188430d8625103e206473f85bf1d0217842d185d1166d00fe73b80cb01aa017435f83ef03fa18841fa861b077a36bc01f8e7309ca1c3c3d387a91d0619d473a8667152a114c249c221160900fe06580d500ba1afc01f84ab096a1c3c3d48e74807f0ef46d78dcf049e38f401f80cb00ba1afc24989390a1a39c48e3881f1cfd143630d862509d6207c8f582950b85124e1288e5900e61b9c0ff914b072647542498e231d02172c1df81da877b093c71e82510502396206ac1ff040247d2065c05d0d7e373c1fd83ef07ea00cc06a8e71019636bc73b84c9077a)))) (q (q (ReplayFast.packedGroup 6 0x189c31085450a8e0a1406b8e60800f017401f8479026e01ac05c86bf0c4e0fec0ff83ef0c42080400385070082051401d85450a8e1e6490a82db22121ca406b80b70a1e0a1472e40b79ba6373437380b6807707fc10086b1221200ea05bc06709220a14145894f1b9a372c453852f0b9e02646e381e11b9101060038507007e11e409b806b0172017431383fb03fe0fbc31082011b46143c6d8910905b604ca003c05d007e11e409b806b0172189c0ff86210c36080405b8da31b6604fc0648dab221214b46d88041095a1a0c90a82af0a8e001c3c78dc3104e36fc35c914d1272452c42080d71b59001e25680410ace1e1c4b1800711560362064c03f016e368c09f806b1b6611e409b80b907f60fbc310862504ae0acc16d8fc90dde09e42e780af1b5217ac6e085d71736045c0b040b7826e01ac4d8803f026e051423c806b017207fc10080b71ba6019c142828b1b9a372c88482c9007637443b9874e816f00fc14580c9006a00fc09b814508f201ac05c862707f607fc1f786210c36189410080b705b63ffc0338fc904ba09442e780af129e38742f58e53114e175c04c8ab719be29b40188fb9228d02de064803f026e051423c806b0172081c10081ff22123a1c6d08035050a397c377827908e2173c29782c905ce0e7c7148e0d0ee602da103c137007e051423c806b0172081c4a4893b050a0dc21a4ce93069237c21b8c5670f1e189c31085450a8e035c4108e6e840f04dc01f814508f201ac05c820700b90d2606b8e5c840f019c10081ff221200d41038349108212446c18e5c869314bc033820103fe44242e782c90ee61e643c38e931c1638940f08308840f14bc0338943114e026414282071c0e07bc731420780ce250c4538099127a24ec0578206859313c43ba42078aca124424785f50dc63ae2064c03f026e017423c806b01720acc064889f2296081c12ec6270c42186c3128fff00ce09742e780af1c3a24dc729425d908238e2103c2af0c4e07fc310861b040244242968133a42a1512064c03f026e11e403580b90192019c03280631cbe173c71440c9807e0acc01a8137028a11e403580b901320a140648e5f1c86173c2978e2903c23832064c03f06720a141598137028a11e403580b900ba07fc100856712c2452c24886d30dbe032422f91091c720e4472740c9807e0acc1578479026e01ac05c805d0c4e186c29692150192393c2978e16819307bc2788d7f0f323ad205cc62703fe07f430d82011bb236e47538e9f006a051425c845900ce02e409982b31c96093c884852d09e63a3c64f8b13162e032401880571c26081c4508099050a07740f08a5f1cc9081e86b888502fa11ba099cdd91b723a9c74f81450172019c25c80350c4e07fc0fe861b04020a2c725824f221214b42798e8f193e335458b803100ae09747098d2302fe062404c915f08dd02e60ff82010a1e296c747406b88f200fc0ff8201026636e452d803f08f204dc0998ea700d63af43c18db9028a376410081ff08c21744128803100663a3c262850f0516392c02b8e13090e38bc03181e1059102de031816b03c20264450889f1146435c455808d120e453423780d901b607141a486850d0e16a42d08189017202dc103865308460dc4494406b807e04dc23c81331b7205147538dd9040207fc23085d104a200c431381fd0c3601ac2968e8f0a1e0a2c72580571c26035c0b08205170d1e6e3ec882e80d7017438a84790266376410081ff08c2174412880310df604dc01f83fb07de186c364910922c60b6c7258247056601ac3a2879b03660fe4312846680d701647098db9028a376401981fd0a0e11fc2a181611bf62e645be89ff00c202d4755817d00d504ce2e8805d0266137635f84610e2a458c1fc8625138e1fec233c7d90f9d0e4612889808267017410081ff08c2174412880310066122c09b803f0c4e0fec31083f50c361894233852d090e16e44e380af063217944c2813309ba05141c88ea31c563abc2ea88ed83d20f3c5ba43918956188431285e507ea212c4e88e931d1a3a5c71287830baa0e445f087a711d9274631086250bca2a4c6eb8eb50a1e2742549c4ab07ea18844258a931bc23b2c71b850f0f06018c0f482c98ace0b2404c4a9389562a4c2878ddd1b921e0c2ea839117c21e9c41b8de295272f5c2ea8e3313a31e0c3868bd889bb188431285e50c4e186c2968da31b6a36c46d48fe11b6e370428785d517ad119e26e846700211e2e40c85e488cf00fc09b805d0ba20fbc1fd820103fe442416d8467040207fc884878b051600023c5c4cf040207fc884828b1c91119e310862709ba152c4c4820103fe1184128803108ce1bec6d18db51b7a3efc09f82b30b72271c1d181170f4e3e6c4028dc3174220dc6e045d18f1636b409b8db51b461744376805d08c200fc31383fb03fe0fd430d862504023f2412791090a5e14b46d88da70b8236dc28785a513020c546de82eb1a15260635f83f90c4a1c54353881f10321f3a3c5c5d1026e00fc31381ff0c3618941008145050a3f246e68e61221214bc2968e5d0b82381c731850f0b4a059c5ea45d188f21e2a09bc03f08f217ec6dc813707f617441fa853d06320a142dc8e64826f11e42fd8db9007e37642e883fb03fe0fd41008e9f13020c5452d8ebd1d3e1b7c6dc8137006a3a3c25980670922) (ReplayFast.packedGroup 6 0x58417083b51f9105860ec800702823694040807f00fa36b46d783fb07ea09746de831505d620640b0425d80460094374898083b3001c0a08da500fe36b46d782871b7105866d48dad1b6618841fa83f90c4a37041e185eb0bae0e9467a4145931e06320a0c1051b4636bc01f8007002a0fec0fe83f502ba04ec0418dad06260ba45bf8fc9050e08146dc81d91b4d04ee10b8da8825f1afc387403f800e00fc6e78135024636bc03a8dee807f050409d812f1b4601d46e2400780ba001c01d806d007d04fe0fe89fb04422852099c44505da2e8a081cd431791033600880b9819a02e425884c71d3903367438e8f09763a3205cc0b91d3d02463488693006101b6364804f09d21e2201fc06d007e0334003813f00960134048806d007600fc1468dcb1c0a04cc1f783fb000e013416d803f0276081400880a3020504ce7e38133115216e2081c03b007e01741f781fd07ea040c5be87ad066a114c5c1413f80da001c01f81ff03fa08040188691027e02a40a2834102c2087c53e41478ba62cda0a2c0a903fa27ec348822102c2285209fc091007e08040ff8031050e1a4423080d500da00ec003805d07f60fbc0a88147027e161c2c280a705b609940a282070c36189489183950b7e09741028dd7044644d212ec4751c0d081e6e88205072a382a0a3c28701aa02b4008813304ca081c25881471cb9081e0a38e5e82670a3409984b11c85058606a83d1079609942388fc6828f0f1c238413f8d3e1a442c385810e890246003813f026e024209fc06d007e033612782511f8d02460368dd90076001c01f805d01221e742a08dfb019a04fc0a2c3fb03fe07f41fa82010d96013413280d500622a7c196834314e229f418983c508e104fe7e386f5042e202c7174103800e00fc1fd81ff07de07f41008b8f13f60ce40188b7d009a0b6a066c1ff04020814709804b0062118474f80cd03f202a2066c04b1d1e07fc0fe861b0c4a0e640538011017312bc758409180da001c01f805d012203341fd83f5063202e2066c06d1bb200ec003803f03fe07f41008151020600c4055856d0aee15d406689fb044628a2066c345153e03345974103800e00ec0a8806d1bb200fc1fd83ef009a012c16d8e4b1c260acc09d81fd0fb502e601d80070c4e188455285b90a9d024675e8e8f07f607fc1fa861b0c4a0804732831505d63f1c365804d04ca00c489183951d7e171c70985ab159501b601d800700ba189c1fd862107ea1afc3d484ed0e1e1ba437786ed062a2a942a7404190e6114a01dc05d008200ec0368091028a3a9a048c007008200ec37a805d08e20244365804d12c9024603680b9007d01b6003804104a204dc0a3820700da12dc2618e8680db081c0a3804100761bd413c82e7007e024409f8747000e094409b826902063a1c1a486d900da269a081c20103fe01041288103006200fc01d80d7012204fc313861b000e04dc296850f02c6286a081c03f028e1e3402e8041000e094409b803b028a024409f810302c1081e01f814700ba01040038251026e00ec0a280d7012207fc100846100620134025816113be24f486f828d1bd2231c7024161809a04ca0a3c05d0082189c30d800704a204dc296803b028a035c01f809107f607fc1f782011d1e143c35584610062013402582db1c96384c1598aae828b035c313862102890246020803b00ba189c31080d7012237640a2c4dd0a8d024601f80410076035c00382510c4e07fc310820101220134064c03108c2151a048c28d1b9500ee04880070082094401f81ff040200ec753868308c200c402680b9851a000201dc0070082094431381ff0c42080401d804d017100ee01f80070082024401d86270c36094409b852d07f60fbc1fa82db0d0616e418c80c90266045c35b41339d1e0a3472040b9806211842a2403b855e02dc01d80b8816f01347ed403b84a204dc05b803b098637641598e4a8077094409b80b703fe080401d814508c200c401980c9027e0acc2878e4b13c2259a064cfc11b950246313800700820fec31083f50dde09e423883190122151205ccdd50566000205bc0b91ba1024627283cf01210106003803f00ba0fec1f781fd07ea186c02080b705b6032409983150d063f1c35f81470766139438791a70f4e114c0b08335044231ba0b0c6270c362b1467c8cff026e154c2968cfa826700fc05b8132828b189c310861b0c4a374c1598ffe819302dc01f8fc70192017401f8007016e0fbc1fd82db1f8e051c35f81fd07ea186c34183b309ca0ca4190870f234e1e9c2298a52826f07fc100845f009e00c2099cfc7019301741f783fb016e0b6c00386bf028e48543cc914709d61c3a05cc2b31c8102de020820103fe4424313861b0a5a093c003804d006202dc01f805d0172374425680c90022029c0fe86210c36375c33b866901b3299410e8a988193013436580a907aa099205cc20103fe093c026803122121b2c05c804d03fa186c31291231d2a09941ca8e0b0b8e081454685a71d1902e609f81fd0a1e12b450d8a87162e029c10e8a58816f118400381fd1ba63a1c2878a87040a087470681f914b101ae127804d006101067308dd5000e00fc0ff81fd0c361894100828704fe3a9c000824f22120134297912300623a2c7078ead0b8e16ac1028a8c8077122c3414007826e001c6da806b007e)) (q (ReplayFast.packedGroup 6 0x3f6a001c0651d52049c0018e9107f60fbc1fa861b07f21894377827901b6118487b84750f6e056402980510e1e393470a86c11d8e0e742e383830b56349404a8bb081b70194754812700063a4406d8ea0828712cc2484127824e3a840328ea908c2050c6dd86ed00ba1edc1d18e9100221324759414380ba1edc1fd83ef02b602c403582e307ae0d9a093c01100ba122c0a18e6700ca3aa402e81271b76056c44181791d21049e0ff82010966049c74841438c4e188429391d30a9d049e88482811c99036e259801081af055c8b040658c4e18842a881270a8e01946ed80db00aa117c06b8e4d08ea399c0a1827f1cf5050e18380db00ca376c02a814309be08040ff845f00f600c43498551024e1884313854b12ba3aec2668eb2860f036c0a184df0021050e6dd8143060d134676388111d910c1e093830688eb07fc1008251010e00c206dc12701b60c1e31086270aa2151a06dc0d70aa2186c313852b00ca376c06d8307028636ea183c3fb07de07f4100804902aa0b740804143824e035c72685510c4e188414582811cf6399c043814281b7154430d86270a56049c06b8e4d00ca376c1fd83ef0c42036c8b882dd002a01246dd82811cce050e4d5854a824f035c72680651bb61544313861b0402049c73d814b060e02040a1811d0a560bfc8b88e6700921342183c0651bb6049c73d814b01ae39342a882eb00ea36ec03f847485d7189c3108201023a0c1c2a2414380ca376c02a8551024e39ec0a580db01ae39341008081023a035417f834f1cce0e8c175412781ae39340328ddb0aa20fec1f7831f05ba036c0a48dfe81b7189c0fe861b040203fc07c80550a55035e0328ddb0aa2189c0ff81fd0c36080402980d71cce036c884852b22e204041678e7b02860524093414380ca376c10080530aa2189c0ff80db049e00c409cc46122c9036e06d85510c4e18842a380651bb6014c0fe8201027239ec0a582cf01f104e603a8dbb01ae0a147334127850a36ea06dc07b1b76035c73380651bb6154406d82cf050a39ea06bc5510c4e188489d80d681b7014c31381fd0c36080408081cf0a55035e0328ddb00a6093c2a8862703fe1884100803108c2151c0328ddb0402014c2a8862703fe093c01884610c42035c2a240658aa2031c0938dfd01b60194733807f026a017206dc535028636ec2a886270c36031c29884ab098a075c7484065828636ec03282690a6a00d409c81271bfa0b242978e1501b6020403e8ea11c62078404c889f229624dc2c2c8191d91036e29a852f1c2a1b140a18dbb006a04e40ff820122123a44287820503d6026445090d71156005c06d8ec7055e3ec229ac1431b76393429a8565851e3aea09ac2ff00fe26ac09a4535824e37f406385351cce149c03f80068a6b39340a184d1850236ea23ac2811ccd050e0938dfd0aa2189c30d80c70a62188403a814300ba0c1c17f814f1cce151423084d11d22143c0358e4d05063aec75984c10a6a3acc2688e910c3618940258e1508ea170486a447589ca0bae1418eba80d707fc100806a824f11d42a886270c36031c29882eb1b761884082854709a23a4428781270956139475d8eb322a6277a23ac5510c4e186c063853105d636ec31081050a8e1344748850f00f60174230854b08ea399c0ff83ef07f2189410085650062012c0268e151c9a0a0c75d895d0d823b1c1ce85c7070616ac69445658d262c544ae84c31d75134603d804f026e137c349848488eb0bac6dd81050aa2189c063862100f201748de854a85d704142a88627018e188417584752272001a23ac2eb020a154431386210a9604142a886270c420c041b8854685d70b241f7861b13050b2673382891d75050e10080752226017209ac6270c42050a099c6270c420b2409984750f6204d417f814386e2151209ac61b0c4211d43d887af026619ec3d582c90ee604d41ad814f0286159431381fd0c360bac6ec8ec31cca19b41408e4b0d96098c02d80570a5a3a3c709850f040a32aa175c4d105120a3c7348dcd1c721b543658fb104c639ac02d86ad1cba1c0c86489de828736b46dc8db503fe08046db84cd002213dc27c8081221204f61418daa826b11d43d887af0f5604cc16481350c36188433d862703fa040c33f8225045a050c09e8da31bb2375c0fc84cd1b8e00447cb854509be37420a1c2011d4e39846da8075023a0d3c05b8283000104d630d86210cf6040c0a181351ba9040e0fe82eb03fa040a2b3c21d1719159675382891cc111d609982c908e9137674182851cdd11e673e82851cd111d600380810c4e18842a2800700fe01d40a087a90565058673c84bf1ce504ce16483fb07ea05843d887a90f5a0c642bb801108ea15fc003803f091e050423c8e791d7a04cc761448f80da01ec05c447989a60a4473b4475800e37bc6fd84750522050223ac06d00f637c42588df488df132c2698e8c878f37ec2618df0878b07f41ccc39914f228d41208a9487330e6410e8a4a873308cc45c4371810e16e21a4ce4f051e3af20b0c16105930b243cc879d0f3e001c31386210692050489c82b28693189c310913e85d708841178b8c85931e7c3cc800700fe01d40a082b3856639641488e6485670a141448e7883b334246ad83291cb209ac6a241618c4e18842a54141800e00546d781411b4a01fc0ec83ef07f6) (q (ReplayFast.packedGroup 6 0xa0c71080af138e17aa051c5bb03fe074c7178dc90506388412891bd015e04dc7198e371c4a1b740f18e29014612c413a82e705fe04e46f341e3a37a189c31085b913120bfc271854a8147094409b8e25237a38a4258801101460b9413c8de705ce04e605a81231119028e31386210402035413880a3023a153a099c04d008900ee310862509ca1782004c03b0e660022094d17503c5002600480150092001c01d871502721ec409981f306ba04a40584139802a012400386210c3604e40ad80b106ce0b3c0944139802a012400386270c4207cc09480b1029e152a01dc0090076005402480070c42186c09c81f30f62056c1b382cf88a219e20f9c6210c3619da09cc0150092001c02786270c3604a4058801102b6053c29682c9027207ca164c7ab0d7e1d120f9c2171bed04e610b83c68253012c05181288077002400a8049000e012c310861b007607cc2288679025304e409441f3809607f48ba813903c7450c5b1413983ce077c708412983fa19fc8b441278fc60e7201dc009002a0124003804b009a056c051814f06ae0d341ad803b025206d41fa83f910261f8c09383d8825306d41f783f50c360fe41ce882f07b2205c093c3c30df61aaa01dc009009601340278015036a0fbc1fa83f904f204bc01d86c7073a0f641e188051182049c00b403b803600741f7861b07f2189435387d9105e205c3e74009801200ec05e8129015a16ec05481a103c608040ff861b027200c431081f28273189c09c420780be0002048c1ff040202420f9c6770789078e313862106ba0d5c22881e3228e137c2a341e387de186c3a286c7105d06860ff82010d3e1a84018417981b6397a0a3cdfb050637b2094c07b007602f400486aa81933ac41418e6280bf39841418ea6807700240a3812900be00240da86210c4a02b4054803b0292032406584e50bc6238c00b800504fe248473b40c98c4e07fc310820104a20322094c05f0012051c056813704a204a20a3c6270c424502065cfc7019504a62758fcf0197032c73c405f8012189c31086cb008a098c16c9141000d0026036812902ae056c003809d00f201ec02f86cb04ca0e54004405f87de186c2ee8fc7002239e472c80650962036a004c12902ae056c003807b00f202740a8806d0c361894365912304ca171c1fa83fb0626001c02f81b503fa188431285e3002e09240048e111cee37e46eb82e9040a077c5f5400986f600246fa8e871c1a374c05a88e68013002470584af002100262e981fd03c600241038bf8825301b40da86210c36189405880a9095613b4271805f00ea01e42f188e30b82005c09386cb008a098c16c81291d1e384c74f80091d6104a612486db050e37bc6e78e771ce61f4c70441278c4a186c2e08621036a178c02e806501b6002472482831d61036e74f82831c85019672082831d1d017670982831c0901161688a82802f189430d85c10c4206d42f18e631cbe397470380098ba616940f18c5a8007019475480030956036c74880091c9a011c35e80171b7613b42718eb31d763a8436c8283051a399c73d815b008a38c41c9894721ae11cc70a804b03f2238a022c1f71d8a25ea00bceb3002e3a84033808b01b63a440048e4d008e000c25584f5008a38c40f4805d01320a041458e671cf6149c0948dfc80bb000c045801701b613d47508e910956228444f90d7229647743ea84d0808b000c045801701b613d40048e4d0502173c73340178012393400180651d5213842b2400981b63a4400184ab00ca3aa402280150066014c026805700ba36ec70a80091d4213847598ebb03de1fcc00b8943114e0a2404c8e6700c216e417f8dfc801300247594017808a01346dd801500a601746ed811f024205e46fe4009808a01346dd806700ae38540298ddb0066000c25581ef0ea20114001804d0916036c27a8e9100ae38542d28dbb03de019c01984ab1142435c00b80091d8d0116093839b000612ac0228ebb00ca3aa475984e11d4213b46dd8067024e38540f780db1d221694004c81112fa0022093c0651d52000c0228ebb09da36ec2708ea101b63a4475984ab1d8e477449c914b0faa1612022c24f01b63a4400180651d5207fc310861b0c4a08040938dbb09c63acc75081a11d8e16fc2d18045092a027c0f980311c623e840a3404580ca3aa400181271b763acc06d8e9109c63a8436c86af049e12ac0ff82011c2a0114239893922960e4c718807700621a4413281f7079207420d0c127224636ea093c6fd024e3a8423084750591049e06d808b0dfa000c24584f481b7000c0328ea909ce13a475d8dbb024e376c06d8159052239ea093c0651d52000c26d8ea109d236ec03384e71d761b6475984ab03fe188430d86250402049c726910900b61b440d08e15059201fc0418dfd1c62178c17d85d30fa63b1c2e185a7166506860938e4d0da2016c0d0412780ca3aa400184e91b76139c2b24003800600441678dfd010201d409342cf8022000c10b8e3100ee0214093cdbb1d4212f4759400380063aec0938e910022131c75941798402047417f8e6705120a0c6dd804d1c99049e0018ebb040207fc8848e4d08be049c01882510506399a093c20103fe442472680031d76013c1478dba81b7015429191708007019475481270006035c6dd4003824e000c7338285050239ec7268053059e) (ReplayFast.packedGroup 6 0x122c230808706e211d41c88007063239dc2f290f700aa0144875803b0baa199c33a85bf1b2500ce7e48e591fbe38f2005c5fb000600240ff800b04ae1b2c02282d100ae014c7d880150066016c130837b006e00e47df8db91b6e369c6df86af098e11cc2d2893f21b243e44e4921d244236a43e28dc1077e07440ed81dd220100e601c80611c26376475f8e8f03de169435c818f04d90186144846f1b9a381c7358e5d23ba07bc04840399d620a2473140378006002c36582d104c20dec7d8804500b6015c2e28033002a014c12b831f001218841fa8625019200dc05789ab1096179401c806900c237ec6fc8de51c0237c4237806d23b901a67178e251c0638b471b8e350d5e09b42d287c52419018603080691d623a346eb8e111d6e11bc09081e1117626ba034c0690baa3b0474b8e1b0d5e09b4036d0db243901a60fe80690496093455a8a8f169e102410c88250c0501a60368e1b00d23782036c06100da384c70c8e0b1b8e11bc36b91dd0fea115c05a8943037a224a036c0691bb2377c6e8846f23ba1f1405b406983d2018409080b511ce3a3c74a846f2436446404c40398c4218942f280331f7e36dc6d38da31b5236946e08457243a16940b580b500d2175445e8b331101002e004807b0016002401b8da5019204ea01bc13500fe0332005c00900f6032405180370016005403f80b10072047c090806d1bb100e6004807b0192028c01b8eb10016021c74f85d3097a392c01c81e900c6483a005c00900f6032405180371c9600e475881e900c6188431280af1d82179403b800b113e026425584bd13123a7a005c5d503d2018c8a588b3011a1f5474f8371138e0b9c17f839f0162002c0e24077801201ec06480a3006e07f408f8077016204840968dd91d4e0b5429280fe819307fc310862501060f044704037851e3924004807b0192032c70281ef09a6189c3108625036a00dc00a8055015e26ac6e585e506920354721837113120bfc26d854a81ab0c2416380011bd203360a98076806f018c1478e49001201ec06480cb1c0a07bc01b845f09a6094431381ff0c42186c312820108ea00c47ff807f0db202c41c9894f114e026408f812100da372a065c6c908be392426982510c4e07fc310861b0c4a080402c847500623ffc04186d91c3a07a42e98393129643e44da89e30912148427b40c9851e3924269807b0c42189472080c91c0a2054230808706e2271c2438475015e0bfc2f28e1d00a2394c05889890baa372c27c8579024223b2064c4d3051e189c310861b0c4a07bc3f985a5127224fc8a590f90192394c05789d9010e01fc1808fff016223a41a440c989a61f547218601090e175470e40918b4a063a036c1fd040201b203dc09100f636e205bc539244102c66fd828f1bd1028e717828f1c3902460488e650502392a048c289051e38e203dc13d1b5901de10082ff023901b616a80f880d71b2c16c826280bf017c032c221045e2a6202fca7d04462c2202ec229044e2c2201dce090b4a39c2004c6210c4a00240fb803b00ba094405781370bca478402f89890199017e12881ff03fa080405380a501aa00c423883cb027e087c1158a7c80bb00240fb86210c4a017402f878b0765017e01d805d08c201ac00481f907f60fd430d8625019601ec02f85c100ca01dc03684e301ae14f4008853b098e0c7475e8e651c2637646fd82ef0b4a048c5d3406d80d6032c03d807703fe188430d82010cee01b400880a5006202443348206812307f45128079843e2a5203bc0a702b60044036c4c1098e3a9a02fc03b001207dc0fc86210c361894364804f09be17a406a85c30952204c2f2405d807607fc100805f00ee17ec02e806d22120bac065405d8076002402f80770bf601e40528091034212ac100811d03f207741fd83f509de15042b685770aea0c543a281330696040c116806500f601740bc407b81923922032c0651cb9017602e8e651f2e381a02ec05d00e6173203cc0ab0022013c05c40778292053c003405f80760024313862100be151c35f83fb07ea13b43d480d70e1e001c37483d702b60c741b2405f807600240fb805f014a01dc02280b1000d01de03b8e1d042e37a203bc14700ee085c71040778506085c717405f801207dc31086250bc600ec0ff820100ee004405c806d2212001406d80c9096a017a01dc009013e004403a807b0076123c35540779cca397c73184bb002100ee31086270271002631386210012028c01d807500f201ec03b8e211c460a1c0f1403b814600240ff8007009202b405480d502ae02c405b84eb11c607cc0e981d1077e00ea0f9c6250c36170431086771c5638947168e030cd244d205bc0cb10163874711828d1c5d02c616c80b6814700240ff81330146387403b81d303a20efc2fd8e4b016200040f98e49099a177a0f9c6210c4a1782058c6210c4a056c05884e30bc1028e05180090c4e188403a807900f601dc710828303c738bc09cc25d0a9d028e00486210c4a17ec051813903c60efc2f080090bf6028c09c81e307760efc2dd8133019207cc13c80b1015a00440ad804f00be1304032427985063764064862703fa188430d84e309be14b433b805f00ca143c3348cab043a315a0f9c6251cca46ac058801102b6133473041e38c42189471782831c4202bc2f2413983fe188431281d11c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d940a444e58a9e125c2c544e388020b02270c48708f1137e20a87e90c8220ca24cc5770e0e126427944dd892e0bae32e82ea82af055c668833f1ae9136e5e8831689a311dc874449581060c5a248c25304a20c5223cc1a308f1123e46a83a689171fc441e44878ece1db435344818c7e11dc2df4479862e387c137803088eb0cdc1a28cea810f191439d808688e71f8c42d812088df166431444118a96152428189e488072ca4596803087ef10ec7c643f58fc604821efc177179d0f1e14d82ba878b10bc17bc74905ed0efe1b88548877b109c2178d4e855715dc15543b586820d146ba43af875e3f346a08eec875f0ebc144828f1f650ece777902b05023f5a1d7ced705063b821d6c4890616015416d43a399661d2463f439d81c60bf21c9c4990a910e462588ef8871f11a4837404b81520e3c025820c871f012405443498c2a18642a7432f892e19742a242e985d23b92184c26b1a99022633080a301122122183ced918fa2112180c7210f2d0bfe2f890b683df1d740f742a185421d2c17942fb8c8e2322175c9db0bc509ee63e827b04ea020c2f342e99dbe0a0c78542e78c42211a172c7e307c90b4620a886f04b90b3e201840118f10b1e39e886f015d0ace42d90e685571c3427b42a7892e13c213cd0b9036509b60d086f9062907a63ae81e884bb1cec893424d892e1522125c9c70bcd091e0e6849f0bcd08662348518840f0a9c1fe41f3909a20044af41ef90c644520f4c6611091078e2c891a48347046c3724195832a068c01841618c7e05820f0c3f707da0fec0d341d98386318a0ebc4f70a4213d20e7cc33037235220e2cb5516b21a9a0d0c31503420c620d3d0c305560ff20d0c07f08e1063e10990a100a246120c6c0550911062e135902a82f32134873416188ee14aa0abc347067633aa0a4c76b0d4d051e43190e68257104c09541458ea61d6435341438cba152a0a0c4970bcd04fe3aa875b0d4d04f62178a54816321440584069808601a209dc9270e71035636680d4827310bc78e40cd89fe033205bc64b016d00fe112803e826f0cbc50f41358b323e72099c2431e0104be20c8bde81f3195407c40db8856036a057c415015d028e33080a2825b105c354412b8c86069a092c0530315048e206821080db1b2c0364067871e019a031c6cd00c5016e02d81ce82431924626410d80b622b2081c1fd083620cc39f87310c52165c35340ff84263cec07e40f9886220e206dc6511121035624086471aa90336817852c816b03bc462403d816a00f40a240cb86ae114a064c87721b902de2f690b6816310943a48331136d02be3f1882c81471da43fe884281331ffc421407780ee152a048c647042502363a1912681131d8c35340878ae2232203bd18901021512038c7fd142d01b602982d904cd01ae1d783df075901a62d383830319019e0b7841080c701642de40618c7e13fc46d403f843a08a45c6403b8ada466201ac2211ac100ce566822314dd005e01291668017088c5f840098c420fd41fc86250f9e209c42340078006002c00b8009056600d401b8007010e005c0048035006e001c159807f006500d601a88df1cf100d61488e9a8067002431386210066153a004c017001205046d78db9006e1e12019c715002e0fe431282b30dea202c019829105163a7c6fd8e2f1c961164033812b0d9600dc0038dd9004a005401a80b522c609941318395072e0abc70987cf03c205ac4ec82e7021a22d48d988ab110a25244518eab0d12050c04c85071d1e12ac0eb4033802e05847118e731cf2221c14786d91c7a12443658037129e001c01f8dcf114e005401a80990f860784704401787de186c3be8061006600dc00380150d7e09940048141002e3a041428e6d04ba1bbc1e4803a80c300cc01b800704ba001c04286270c4201f42a74017801200cc01b8141000e005c7118dc9050a388412e808700fe38cc7148de71c5a12f40924017802e0fe41fa86ef07861884374884b00661afc01b8007002a099400481410dde0e5c29786e908f20fec1fa83150dda186c312870910420f4c2e189e309ba22bc41b81d8802f00cc01b8007002a0ed435f8265004a00240a0824f0c420fd430d83f90c4a1794410852f04ba0e5c42385c30f9e1a9c3978735025e0c2c1e483d5007611e426e883700c2020400b8285074a39cc2eb8d4a80c3001c022c49b011100ee1fd83f500fe0c6413b4039893613c201bc05300d500ce00480330dde00dc6d78dab0b9e00244108dc31b5218841fa861b0c4a207c40c85e51b6e36fc6e088470baa00e43d487991b6a19d46de8667106e366a01cc0091b6e17544108dc30c42186c0978039007636d201cc4ab09c2139c6d98db100e224dc02391ee806f002401986ef0c4e188430d8625006e38f42e78e1d00c6208440f88190bca39247288e5303d2175401c812f0956011427084e71ffe143472040459c923954310861b000200ee33a878f0cce366201cce491caa188430d87a90e1a000433a84cf0cce362201bc28b007600e4410803680730fec1fa89d91c8e02ba01bc3f50c4200ec4248e831cfa173c71182470dde094435f83f90c4a3a0401b881f0dba20dc73985eb1cfe1f3c22c85d70f8a1aec01c403b8dde09441de89808073467c5a987110d4d00de74183f50c42207c74085cf1c461bbc1fd861b0c4a) (ReplayFast.packedGroup 6 0x44a43b1876904f210b421b88470fd61d1c1788d4d06120dac1d4891b120a0d9467580cb8816032a1b2c32107450bc657a827684f310dc423812f144a0e6c20681d884ef04bc178840d04f234d45d98f73116210c41e68b4519e234541358d33065a34d43a4812f17662b7456f8cc70a7224144f5848b1a5e19740908c25218e1b1c3ec87450d2a1c5413b902702b2052c208427985e2103409782791b3e2f947b98d911162344c21683cd0ba6344c6a7826b06d60cb467686d304b2101414d87250c0638fc71d90c7138e3b645f981590a9109e6178840d025e14ec1e683bd0ba622945de836b08562ea4196826b04f20e9c0db836484f31d2413c43bd879a14ec178840d0cee3dcc45883bd0d060f5c1f04683997a0ce434143e1865a0f8235cc1211e5e309235bc6c70e891a0e67b8cbd1a1a1c945e786b7218d0f863a483e106d618041358c0b036e0e9c13cc9171236243448282f307ba09e21f0c3e11992351c12c84050e4a0af447b890f02422f3c3e88f0c8cef0f3429d82f1025e19dc5de460188560ce420288250c0119de0978b9d06721ae229dc82505e210340978be3116210c468883cd1a9a0dac29d85d381da0d5c10690e307e60b6c1708057194114ee3138ceb080a0c8414d8d070c050e1e642821d184d0bc6178838705e20874642453986721d245e943a385360bca1c3c3d7184d0bc617883d70dbd0bc61eb82f108160f3434186e50db62294647836b18fe0e8c33b832d0a4e32c42a381ad0a4609ec7ba42f1879a1a0c1cd88250dca1b6c1eb840f18f2101412c8c8f06d6174c1788bfb086a045c0db853912160e141c385230fa214ea341c3d70dce102c37286db079a1bb445286dd0e920cb41358547035a148c34146ed879a0b62373c3d70dca1b6c20786210a8e06b4291858504b20ce47b042f185e20cb419c8cbc8dcb32cc10e83d718d11b6e1cd83cd063e0d5c1a886db07ae0bc2371c8ff122a26e2178c3bd05e21b7e65a821d18d50bc641286df191e31e463f867706d6101414d82f08dbf1b7441287490b0a101c14d898705b11b7610e8c1c8db7367c659830919d634446a68825080e0a6c1b582f08db3016c5d2919b06211b5e002815e8bd7186c62480068b9f096419c8fd68b0b087460543b5894217aa1cdc12f171a08741b2c3d716ed0b66647821d186509e60908bcf0fa2173a097c2d9025e09e421d811f087a0d941da8585014609dc11c8121179e0e6c40f81f9075d1b561b585d084f3161420d812f0b0a07f48618661109209e442346d3a336184c10646d19e860e1213cc7630ed207660fe8278839f07640e742798c9209e2362c4850b89005e2d480170d4d1a2636582668d0f08ac58443e187c233220ecc1b703b10c261848d108bbb03cc0cc820c8b0b1abc1eb867e823b42e48aa4017802e00ac08e41d384aa00b401181d30785129e1bc83fc88eb1d041c5c7df10590b2e1f4882e825f04bc165812f044a0f5c63542cb845635da0abc259071504be11581570d0e30948638121179e11d416c8d3d01c62c145848f3b0d12064401887330d8e04bc32485bd0d4e0b2c13986c50bba16140e684a68bbb2c1458481050bb91b163a3811b062d0b2e16c81570d0e309409090c7059607f420c8bcf08ea019c358c43f07f9129e25386339006179a293c42b0fe2122c8be83a888eb0f3c34442f7880e18ca0abc2d91aea3344343841b08ea431c0638157179e05dc17b8d3d0d120c6c270c6091a390bde34390c7018e2f3c16c8d7519a2106c23a8f3b0d120c6c0c88d1d080a0bdc21c8c2502421b1c5828b09023e1f641b384e085ef33440ab8d7519fe149c14d8f6311e623fc08382f68d130b6411c468785b21aba319c6330f9111d63908725224e358216cc3d70d82103c08f8475114a19fc0908c25025e431c1fa82d908a61a1c21983330a8e207c2e6802104ea012c1d7447588ea19fc0908c25179e431c1fa87d10e4205dc06391830d12096435846c187ae45e235ec6410b7d1ae66128bcf218e1c8435bc1771a091ac62028f6e8bbf191c0cc85de8d5f08ac10f8c988d5b24d406d46a983860612344c225184d1a1e1128c1c8d0b10ac24546839efa3b647ba467798fe09ac64745238aca148c5fd456582fe1592313c25919d518863708ba5105918063a4829b130d17ee20785468bd30ffc1c445df81ea083a2eec487062d175e3fc85970bc117560c189908ba710a42188d4e8ba30a6c202888a8b9f05dc1c444e58cba13940a145cd979e3cec0d7437f92ee222c1bf82bc811b106404645bd88321e6a2ddc41907f916e642d85468b5300a4011811c83e710ec0f945a5929a0e122d1c7cd0b320de22d0c73d09da20b22c2c8eb1add031630a80c48ae310ac52883b087f30fe48b7448b8ca2122a2b2c183195d151e3208f668a8b06ec0c245418fc2429a29ec0710a5f1914297453b8c8220ba29cc915001a0e9c14c8269062514d642e825d07d207a2297c73f0fbe20aa105c645224e20bc398873f041514b63f0882a8a4f10842178d768a4705fc0c48c5c877b0ef467b842b1a25143621d880110ce257a1f0c29b19ed061621587f122fe036a0bdc17b030a224a026c6cb00990be61ba83fc809b013413242f585f20f8417a44f3919a243c1c244ed85c20b74009c053002513a620a8f3089cf10d41a980c88293)) (q (ReplayFast.packedGroup 6 0x117c2598151015a12e40fb86b2811f0c7c01280470956118c22f808f0966035c16f80af097241cc8468f2d0a26433455840af88c2117c05784b10f920adc83a40afa00e0ad4846408f815e12ac348808f096f00740128047095602b434c846108be12dc25689a104fe0f3c238902c896f1a64012800104fe476c81940af88be12e425b84d3015e0c7c41087bc815f12ac25b801d004a02bc02344d3863e007401284ab008e02ac22f87bb20e6401c84680d70b060ad416f8f2d099f144c55844b788be12e418f804709561a6434880250e1e12cc25b80d705bd12e6258828d1fb912de803908d211e0ad43bb8ac0896712cc83784b1210d12ce25b84ad20e502be2bf80aa808f12ac34c869108c2117c25c804709921c3c3db84b3015e0a2c26740af8972117c2308047099212ac34886990e1e1ecc3f9801d015e0992267c4cf008e118422f87a71fd912ce267804708c2117c82084b32091133e22f8461008e132425586910d321c3c023846108be12e426487b30f52133c23284cb1032207c2bd89990bc1132636e84bd09a61324835404789721b9402387b310961b7a35ac65f0c51011e372877309721a44017801d08be132c35e8ef50dbe1ea43db87a10d9e02bc7828eeb1e0e09940d886b50e263b6c76882b50e4e26cc44a80470706207c78446bd9096207c35e484b88c2117c4418735895e12ec77b46bd899e132c2bd86e50972118423287a91056185440c85e089971f8435e44b9899612e236fc46108be1b7a372c73508be11843728f0309561a4434c870e8d7b117c23286bc8e6b1a4434c84ab08c21cd425784c70e1e3bf239ac45f08c212ac34c86911de23bd425d870f1ded15ee39a8b490bde2cf2267c84b0af612bc25e845f099636c426748839de222062638efc8af7212c265857b1096132c23088811b66133a440c84b08be118425586990d22134c264870f20d5212e42584b9099f133c4e144b988c2117c25c8ef51df612b477f44b988c2117c44084b9098a41a2440c46108be41bc259907a9097118422f88af1b6d19ce230845f0e1a029c27a46718e1a13ba267c46308ca19c433986288997133c230845f10950e4626583909097212c77884b51de5212e26084af1df1133e26484ce9083255c28a44cf88c2117c26784bd20cd1a56114822317f91a3634686950e8920567818edb051a3baa397c40d1ee11c1e39787069017063403182148feb154c210467f865a26b2047c6e9011d159e33f803f0ace2dda118c3bd04722ddc1138bc8826708c40998b77179208cc5c647f38f521c3a3f3c14b23091f6e1fb86af179208845c647d5801626343e9c227043a32623e6c8030bc11f263e484b109763ca23e4cf27098e3caa3e1c40b06b2114a3d6c4150c763cca1cbc4ff117d004e1cb8012807b05ac01e425b89923f12023c04704b5189e3138d328f4f12cc7ee479f8aa600023cecc5f18d217dc627454586d615123cdc57522611e3e4398c168e071f8c381478d867a111a065c85b01951e2e2fd8b888f13103c43b825c8bf721cc2fd4787887a21123c2c6d90f070964000477d8e7609de43782768eeb1cfc3f388328edb209414d918102711dae218821a895312a42a4472f8e5e132c25f903e854310bc1504475883211d2184c42906110fee1fd80070e420fbc17041038c92040a3b3c427130d1d9621588b68eab1d546a985f918711d562fe85f718791d4e2158cf28ea30a3413f90348a73148c29c474f844608a451c43e1845e0f823a5c4ff0a551136117844c8e73007c00a81008e6b17cc2fb8b368e631b3424445298cba178a1d3c61d074d12a60a184a8831b14a40c643c187821782397d0430966412a394c931088d1c4636e86df9dea1b7c78147079dda3b9c2588ee88e071054419430d861a153a377c027003203f2373c24f0dcd1bb63248832807f198c01f4195832a428236ec6dd20e612cc83f46e784a60b72372c6dd1dea1b7e2588efa8dbb12fc26590688db718b43158d5c8d071c8400346778c5a18ac5ea418f8c92063a2e9c42b1e2e0ec229ec53d187a17d46b3453d8bf217b461f403f8cfe00fc1118b628a7708a45bd45399f96408c1408eea8a571914295452d8e6e1cec24445238a463b8c13f8eda8a470a2c1428fba891703ac018444d844629e2210c22f0446324a005c22f0452002a0c6c6c903191046208842105060a3c77144219db60a247dd4411a00e3c0c14090368267198c0998231170608d45b643f7845a08bc69b409181de02421f0c22914950ae682a8f2305723f2a1d4c42707510ef63318239045208bc5b643a78c46153a1d1c001210e0a0c819439b8c8604b2184c6530386086a178c54b0c52164c24342d99ec623d409c42798c821984892882b10621f741f48769109109de320852c83b3108432a81d88197028c33080cb0e6244920ecc851067a0ffc0e7c9350271032e105853d07d2211a035c2770cc244a43b1876904f2073c065806b198d032e21b80ca80d7439c678866122521d1c21b884707ee34542cf842d04d60d9448189190fd634bc0e1806a839f09dc33091290ec61da421b8847039e07f420690c303b1073e13b90e7086e0bc418383090b3e0f5c0ea81cf07360cb41d1844d05b23e7a1d1c1d5039e0e6c2a381ad0a463d6c16cc26b05b10e6e36e8c7e861309dc8738d110cc2) (q (ReplayFast.packedGroup 6 0x24c32483950973023c1eb805d1ee6092225bc2e905020a3c81c44b583f213d2156c08f055912ce217876c894f045c18b427d86720eba0a7c725027900f601e808f00b900f613e814f007a1d3a0a7c03d029e00bc265847185ca173201ec14f0ce600f213ec14f076e024c13e445f835e085222acfd720320a1c7e14453881625043e1440390c2437215bc0a702c90ab61db805c829f100c156853f029d02e6326822d175e267405c427d845e09f2156c69f0d320ab43b88403007a023c02e846108be13c427782b7014e0e6c206882111610ade04782b700b9100e047805d007a100c1db40fb81f628b42ad8b2e807b00f4008440388be11842bc84f1014e01ce0478072876f088c11689fa855b023c156805c81f7156407d42ad82a20ab41cdc229045e293a156c151005e219c21b850d056e1a7c351802b21ce1d3c0fe840d21c60d5c1e982ad094d0ade0a88249845a08a44fb4151849208bc0a8427d845a2852124c03d0022118422f824884cf216c57a423d897e3bca0a8c22d07ae2852076c73b184902be80f906304fe40f2049c87702421f44612873d0f12192420d802b179e1cbc07f817706ba0324435841d08660fd401e8093155a2b1c5908ae515b2101414d882506d60eda049c46108be02ba02ec09300ba0f5c5844093847a05441cd80250d3201745848151079a03b415b827d15a22bb411e8adf14ca1a4400e835d06b228a455e82670152024c13582591da90e6e02e806b1611054602e8873161103b602e8b0910e601745848151153210341e68aed047a299434c802f004a114c0e8843508e208940db8ad104d628a47cf80ed06422af211ec05d1612054454c80658fc621cc090405f81222d1422a405d80ca2b7c220805f0636017206cc7010f2d017602e8a6481af04843d7883280cb01941bd844101ae1a1c514839b003a00bc015802500ca431c2208687145203bc2018b45157a031c20d864901b21a7c3488b590e8a0cf43928c25106621343e88f4481af431c20d869f0d2200bc53285cd047a151c8968a2910de2d1406b44b18e7a1b3a257c73b0d9d0836324841b184a097410644ad88321cf441644658832267a1cdc03d0ce62c72106c73d01fd03b6017801d082e03b41cd81af04190e563a2878e82a30f5c0a8435390ee0ae639e8c16856f0d441a9812f14510546101807281b30544532817701b22b7c0bf82b681b30e540a881770572036222ac74518490e561ef8a988623191c64642df92ae146215cc45f08ca1fa432085c6856f2f3c54c42b590e604ba131c5730a550926053857909e105461ef8a9902ee054459e818907aa2b7a0a8c45f08ca19042e0414f83fa192485c40fb8ac6286a06ccb3d0302299206bc0ef0e8902e687d866e815f161c338408f807a023c00840ab8c7215bc898408f8c761e6a023c28d04fe40da01ec025003a12ac02380ad07ae023c230846308be1194057863b0cb200f458085e1103202e4314403d811e00f42f780aa815f023c01e8b090bee02ae2658afc811f02bc01e80d7011e011c2558025003a02ac00e80470956054401e80d90976035c22f814f09ae3d4410b8fa681b3035c02384ab08c2009400e845f01b202ac0a88f4f09ae085c7d240d981ae02bc01e808f9042023a06bc0470956009400e80ab007a130426384af015e118406b882120f9035e0238151007a131c25784ab08c2053c7a98461003a135c10b8fa8815f00f402384ab004a007405780ab02b6053c06b80fb01b1053e2558047004a0a5400e84d7015600f434c869108c2117c387881f103216242e285e70af503ee26384af08c2035c222904a81b3118422f80d90976111481f40d9888a410a06bc45f01ae12bc25d907681af118422f906d098e420a057c03d01ae131c23084af098202bc83e40d7807a023c057c01d004a011c255803d08c2117c26b8295103e20642f385c50cfa15ea047c46108be023c83584cd20cd023e25d84b520e101ce3a780d8807b12ac34c8691003a023c1328263007a0b1c387403d815e023c00e80250d321a44230845f017203ec01e9073050e40b201ec047003a009425580ab08be053c259815101ae023c348869908c202e407d80ad04ca0dec0ee8455096240dc7968f55049201cc0fb9123072a3eb48488f830b5600f20a7c01d011e0094348869908be118405c80fb015e41fc1439030815f007401284ab008e02ac230845f015e0ad4834904920fe056c261907a815f0074348808f04c6009402384ab01561a64230845f0e1e0d6c824857f015d023e00e80250956011c05586990d22118422f808f20d2053c83f870f056e41243da815b02aa1eac8408cd720f63cac188866d0a1e2cb215bc4ab08c2023c7f6801d004a011c056869908c2009413f91db2061053e230808f1fda117c834801d004a011c25580ab098641ec0ad828d2091023e00e80250956011c055845f011e053c15ac4b302b6414c2589040829f023c00e80250956011c05586990d22118c22f870f056a053c25586910d321c3c00e8025008e02ac22f80d702b61fcc2c182df1e4641042679054856b12ac34886990e1e023c00e8025008e02ac15a80d702b61fcc15c42b5808e12ac34c802508c6117c0a7c0af029e1e8c25440afa09a12b4820408f89561a64348808f015e1fcc25b40af808e007401284ab0156) (ReplayFast.packedGroup 6 0xf540c0c01b005a0602146caf906862cfa0e8c25103a20a34815828320b50a3613f828d207111261f4844d0d421a4c1328649168a02443a2881d10650b9e789839884cb00cc107cf1303d507163248b450a1d00ce439840f04a6095413281c5089a254c21b840f00be02fc0198aa1044626945ad40338d421a6c21b87711e2600cc3a4832d089241820e2c40f00be2a6c22686a10d361a4c3528223038902fe42685a90bd602fc585840f00be088c54d40bf8bd6198c426820f017e0b9c20d81ea85cf21342f586630bd202fe350869304a609542078437017e0ff440982e6841f17ac427884d041e103c02f8223154117ae2d4884d089a1a8434d82510c723c4c582840f12a60f345668ae9065a17ac13590c3086e2d6c3b887490892409a31cc84d089a1a8434d86930d4a07164d281c48b5321342d484410c72171c0f5463988820fa42f4c05f03d506060d8818080bf1134350869300bd16a642689a5089b01e422685a91e2628922d4c07907ae08a44f9444d9e26113203cc0791e26047c226431586d617a215cc73d0dcd02961288253062901e6789811f0052029403c88770f12103c32482b901fd029678986390b8e08b408f84350b521a8434d84370ee21a4c3528acd014a07145ad810708960ccc3a48f4c8c733c4c03cc22d00f1185657c85f715e1083e30a820f1615185642a884f161d035e20d864901ad0d061a083371551014624b8050889b1134117822d14211136582822b1449080e2258b45040611344388a948407080c226822110e22c1218ac43d0629074e1e781d28a6f1a0c373450f8d421a4c090841b10de20cc0488744862b1d7c18a44938c9a20ea107c85316bd07b6324820e800f0f4c0038435086610dc0f68ae115862bbc569845584a2093c190826b04b23eca0f6c00703da0f5c21a8a3f04523c4c566423384b20c847eb41ed805a08cc78983d70bf62b742e681ec8467209411980070866107478983d70926143c1b584548a1f2ae41148a3a88ab0a6c22a449395d208a45234455880a0f66006890b1eb10e7e1b584b284673c4c3e88007086a10cc21b841d07d221cc2fd882f024219141198ab916b62ba45668add152a2ce4594882506d60a6c2028281919e2222119c7d110e6048411183d7045228d2003c25304aa103c1fe861b000e1c843c740a98036008c05685870151081679282051efd02be128824f015d07c676f82851f8507b60f88a7283cf3c6c7dd41e584a2093c7b08f5f050e3daa0e8c251049e11520c0cf1303da06040f2839f07b2074430a41e583ce08d40f283cd15d1079e5308a4704760f3452541819e2607b451a8a95030217e40f341f1846a290a0f6c3d703d711342498a9483cf3b44128824f1ed20a047bb418590a206120f2c1e5048208d453c41e5952a08cc58241df8c72143a0e8c1df004600b41e681d083bf079c0ef81e503d63d720efc1e71da2077c76941e783da07c40f38ece861b14dc186461f8fe242ba0c0c181030629ca30cc871137515d632c85750ce918561118a608b8f095412981fd08360ff22d5c7fd0fee122c13b45958e56165442486150c3e20c41f6871e8b2b0fa41f988310c321c7a2c4c7351de100ee32e84970075161628b860f0b5d15ee2b988c88ab70c8c8a7454b8c6211a428e453f8cae3d2229ec579054d14ae12c8f6c8a2706cc423450f8cb215bc33d450d9012201c1cd44cf892e14a2098c7ff0fb2132c267402b854600ac1a68313218204c416d41198546038c08c8b8489a711a428a44cf8cbe210a266c649184a048426386b689971da43b1839a814b04bc512409f814a027c01840bf905e185430d8847218601c2028c9db2355005e05f8051002d131e20c85bd08ea20c4399839a83671bc441887150365130638a86f30735072e2a3827707d60fa489088450eae122a020c40f0081071e0e381cb02a112fe33085030ec6152a147c14d230900de148828f006e3f2a181c055031a12243668832802f005c1814195802e0652065c01701950bc600b82f084f3005c13c420b802e082a23cc01708f1121e00b84868293005c0a44145802e0512044c0170111068e00b81a2834f005c0d341e1802e0782038c01700e1040e00b8102827f005c09f44bb802e43b225cc0171f1d122e00b8dea834b005c0d24463802e3c62230c0170b29114e00b916a876f005c3ee41b3802e06ca1cdc0170d4d00c600b8030872b0b543f340998cbe026218cc355062d0ab6039858518f109962f583fc801f12840074249811e294c1108c788343096415f4151802e038424540e7802e039c4ea40fb8a7a03ea098c0170d9604c207dcd691ade17c46204035884200d465540b998f21c94659408f844608bc6384073844608a45f4405d87fe3c7a00bc08f00ba054400b403d9e722f3a017c96d12b100ae151834d0631007639086ce802f005c047839b00b9005e1eb808f00ba1d3c0398b45011e01741db84b9005609945168073011e017401e869f0d321a4423084630d4603ec50d862d055a0924877801d072a005c503854f09ca1984519884f0e9202e2015c08f045a0172012c64d02710076039803d0d32007421a834b05460f2c0d0401d805e009400e802b0e590e5621a834b13810996039835910f61a4400e83d304ca1cf4229409390c244a2039c09307ae01ca049c69f0d22)))) (q (q (ReplayFast.packedGroup 6 0x122a021c007034900ce00384628063001c230402d800e0eda014c0070735008e0188007800e3c4c10181de80371c348f5400787aa080c003801b068202a419c886f1615006e003882100362b54003881d004601ec128824f075e01a40fb80290706205c1e78fb31f123f541d28ae2805301ec128824f1fa640a414190588047001c03d8251049e07e4011401b800e01ec128824f0036008e41083ae803707e45e78441041d001e03d8251049e008c01480070152006c1d94007800e02fa011c0230053001c02f82528047001c019800700f2284405f800700f61a6c3498251049e074438780a703e20eca00dc1f90085001e057807b0572001c0528f13160a00b40118029003602b406b86150d2647ac57c8aa907aa2b5412c8af100f228441278fdd08d2049c57b40d78d26006c3f0877d0d8902be016807900f60ae400380a514222aa401480a70e1a02bc5258ad504b207940c1817f15f20c4c53c402d80f201ec15c8007014a2844014801b005a035c05380af03520c4c0d740d78052008c14a40a580f60ae47898029014a07e45e780d6824f191439d85830f82207c41540d780f6001c0f540a580f602a4014801b004602b4057870d014a0742054c33506810296011801b015a1c340548f13014a035c53040a58cda029206bcf1300f60ae400380d706260e6206bcadd003600b40d78b39030601a2057c01b005a095412782e5024d029603d8251049e413c0008283204100a6014807b0572001c78981de805301ec15c80071e2600a45548ab902d608ec535402984a201ec12780af07660ae40038079005228445128853145e029406b83d51406283422a8a088053093c128807b015e0ebc15c800707aa05ac01487a904ee0602014c07b02d600a40b3416b849e094403d80af075e207c09040298036093c128807b015e0ebc386869302d647ac15c80290202191439d85831e8d02be7898341066a02bc03d82b9000e09441278b0507aa2b5412c828b050a0a1c13f8edc851709441278ed505223ef413fc70d0c2a148a0f8c25103e209fc1458ee483e3094412781f0815f01ec15c8fb5015e3d041a0877d00f6001c128824f066a2b5431b82591d9a0a1478a416b80f60ae400d80290efa0c4c08040af80f60ae400d80291e821df4080406980f609441278f611eea0a0c7bd404380f6094400d8023049e3e047eb81d10766010c40f8819015e419482b83830b4e1aec3e287d7139a272c4619105059202b426b81dd1f4605ac03442c9895613ac8e39046835710bc855405f80f6017c2e34127882a3ed40d5812684a701ec129800705cd035e21d80d6840701ec12980068303060457c8a8904762ce20efc20307c2089c53041d3882602420e2c29b0789035e1d0880103a501ee164801b038a035c296807b109a1a4c39d84850aea11341ae831303d5071622681c504ca0b241ae82d2838b0b2406b8693003609dc24440d7889a0b242bf80d70e9601ec42680d705921134612835b003600a4080867081af01ec22680d70afe02fa06bc44d0c7211340e280d705920d740ef42c9817e01ea0efc44d01de01ec42681de81af11340aa80c70e4201ec42686a10d26094400d824f00521d14164810106aa0d7443c8bcf01ae0fd40bb87d1082219ac5828ab9159a2b743e584430a5507160e2844d0d421a4c30d874485a702ac0f542658ae603bc17d420387c22c120e2c645226501ee174803304ca21c4226807b02aa12da03dc265089a01ec2be8451038a07aa03dc26500f6080c863407b85d2099403d844d05a6045c18290c3089e083a182c44d089619d2169c265040619ca03dc251049e208403d4203889a006c01484510cf607ac32c82030156040416985eb2359080e226814b0d421a6c00d802904060c148ac81008cf711340e2c81d038919d6101835e8ce7057c226463986ae2d14107426585d21134132815b02aa19f401984b684cb093c1288289103e048413282e9889a21bc31c867102aa0ba46124671a18e18e631c886f089a0d740efc1df03d518e6014844d06b6006c080861a8c6f2aa453c80d315ed186e1ae8879096f431c0f542e984a2093c3d787ab051312dc1748fc3051240622f5c61b218516ae1db85aa80af016c02b85c48bd3164432e84a10f9916ae32181a5214d0f064e383c089b321cc207820a89873b6463e8842812b1c0404a84d887f71bbc2e643eb8c821f8443782770e6e1cac417882307d61c148b7839a872f164c1cb43138fc20f9217cc41b0dd900ae21c834d1eae10e4151831304de1064015846303fe0be2015c41908720a8c1fd910f0055072e42d85ab0fc2072a23cc43908f112f625e87348723130c1c84025909e00922bac6370ae9165642e85948a8319042a045a98c8a1dd229bc6550ed507861f981e0892310b4371437f880a0dfa23cc49108f1144e3288764832b104c0ca450f845a1aba030c57300c21aac10081ff09460544018847f228d050e27f85730285024e20784370125078e3f081e281272184289809284bb217412e4449886e219c2cf41d384a2074a1a0c31f0682094e15c84190a6e094a15cc4190571094e129825500be16ea1a0c31f000e2aa41a0834313fa2afc66b822f15710a361b586a880bf0fa4019844900be3c4c1cc869b0d2602fc0e885470e1e017c019844d04a2093c05383b3051a) (ReplayFast.packedGroup 6 0xbe117801d807a02ec789824314c6048c583801d0456289a00ecf1308ae117422d8bcf218e3d040178f3502ee031c59d8b5716560a142d7896f12ae007428e41239e2602ec01e824314c620940918655056a289c7b983df02590ad6789824314c619540918825179e05dc09687890569090e7898243044e2c1a121cbcf02ee20947898655044a289c7b985fb025b3c4c22b845d08b62cec14282e8805f3c4c59d864908ae117422d812d15762f3c8638f3502ee031c59582850b5e1c940174093831a0be2040c649012500f605d8081007a0e6442d827904862cc21ccc03d1e260e645ae8b3104862c447b9822d1461090e7898b5d04863cd451843999e260e641d983c4873300f40908c250d8e04c47898399168d0ece09083b318490e6657f8b271ee608b4510403d88363c4c22b845d08b6141c1cc803d04f2309409085470e421f4414283b907662d1c59a83b7169509e6439885b162100f61cc8f1307c2216c5ae8b6116a2156401e8b430b221f848d2824114d100f6316845708b609e422b845d12b225b401e43e18732106c7898c250242151c39087d107720ecc1e2c22f168d0ee628382851e26115c22e845b16ba2d0c5b083b78b5a1564420896e87671b1c09843998a0e3c4c22b845d08b61b3c18983e500d221bc3908063050a1f441db85ad12de255c28a83b3168e0e645ae43b7966a0e645a143b38aa2154c1d980a316a10ece1cc8d8b163d0e663ab8098869f08bc53d4061822e0182197c747022e050a05dc34f14f63c4c54b822907ae28da040c081065e29ec1eb80ba865f3c4c040832e869f3c4c197c22f152d079e2fd8a7a81271984049408181763c4c0f38081065e289c1a78f4105090d3e7898b2b05a61924789845708b6048c4c590cf167605dc1cc80c712de0d3c4ab855d0a3a2d5c39083b287333c4c22b845d02ee06742d78b3a865f02ec0f38081045a28641978bcf02ee067450e8f3d069d0cbe3248559145608bc509898b06a642cc867887709ce05dc4ff8a0b018e30941e58a050e42312c507408181763d040404303924a255428e42859e260e8459d86311655020605d81e7050a0c0c1d0845708ba431c5e7806302ee083c2d7808112d10a161cc81e701760c0c1d081dd08ae116c19790c7179e018c063820f0102255428b851d0ab21c8414283b390ee3092040c65308ba116422d8971124a02042ec439983ce02ec1818399074318ac3168b24873302ec0f3830303ba0e644b4845708ba2f3c0bb85af073708bc14a43998ca6117422c845b12e224942ec90c7179e083c031808188ae116404043038ca63c4c22b845d08b2116c59d8b2b218e2f3c0318631041e05dc2d7896912e224942ec80819d12085c0408df283cf3cd405d8f1303ce2134076839907ae0c0c1168a1286072134076841b01ae215442980a316c1079e05d830303cd0e0e22b845d08b618ac17443038f12048c5e781770606192c22b845d08b20e0c31585af12d225c42ec822d03860f2c5074383845a2872181cf13056a289a0f3cf1303ce289c169c22b160d079e05d81dd045e284c14a862b03ce2c4416984af16190b4e32585630cde0e0c4c941e78c56192c20d845708ba097458685630cde265442d896b05a6048205dcf1303ce298c51b80bb0c5618b452e8a570bf6293479a839a817702ec5348f1314c619243308093060502ee7898a630c96209405d887306050e6e12189f48177106c22b845d08b604842a387d114ba02ec2d64303845e29320f3c22903ce3c4c59d8f13044e17ec583402f805e1472031c41b0c920c0c0f6805900c6122436482f8859305dc0f642799e7a145a0f3c2270ca609e44b9896b0592079a1ccc12f144d079e789845704522d7454b8b07179e21840bb81210fa2079a164c1b91e260b2411482250c622a5c5138f3516550d3e22b845d08b60d3a1c1c45d08b6209432889248593209432882c8869f18c41a0c517005e16ba197cb250246295a164c45d08b20b22182c86510be3292180c4ff11b6164410081ff060207342518b8a860301e4011847f0b8101ee3de87d900f50bee4348f8a85e3195449242e9817616ba173d0c70dde11c20b8c131039618a42cd8171179d0b4e3e885ac859309444b985d885731fac0d44295949a2bec7a08a7a8523125c1dc832e85171ffc8d54287950a120454542859682067454e427f814e057a13cc45d08b206e42ec41e78b66181c2db4047808e079a12ac2a3069e13b2129c73d10ba3092003c5e90cba190c0fe85910bc2128c46d85030a0a001a128c45b08ba2422127c795137a2eba11dcbb9045a34f2107c19101cd082e3fa8010840710043c6418f8836063a0f8c721109a30920f5c73d0f7907961f890c483bf2d1479a868d1849074618082f883971b1c0e3c7170051001e00385aa8367001c26c41a9800e0faa0d2c0070395024e003809280c3001c0304017800e005a04fc007013d068e00381c6832b001c2604181800e132a0bfc0070a1905ae00381b282a3001c2634149800e1332098c0070261039e00380e6828b001c0a8413f800e065208ec0070239032e00380ca824f001c1784103800e09e206bc007041502fe0038486815f001c0a440ad800e0512044c007011102a600381a280e3001c03840a5800e040a03dc007027d01e600384ba80d3001c25c405f800e)) (q (ReplayFast.packedGroup 6 0x203c1cd439d8bfa17e46c3439b861a0be2079c3a70a5101b60e6806c81c7038c079438f86ea16ea1a5c8130241003e007866305ab159c1eb87da801f0b5400783bd069610d402042d587ae105c10880f7045a12c416b822f17962f145e185590c922f3c86380630322038c16a816d004620bc409824685ab198c16a801085e3128c2f342d58b160b520b6c023102e091a0b0c553225d01b60e48022804308a45bc400f80da0194036841705e2197443985fb0c922f3c86385cd184a048423a85bd02a200848c4859902da204c0b0800e85e30f5c03642d58bee0e3a036c3bd05aa08bc25883bd045a0b5c20b821101ee01b45e08bcf218e018c0c880e30046027c123849f103213d216ac2d7179e431c0c880e30046073406ac7ff01aa179a13ac1cd0a1101b65d18bcd17962f14326884f004a157c87d912e809709e41eb864904f2012c3c4835305cd012e13c80650bf61734324878f219e012c377852510e60a1411691a1025d012e13c840f10e60f3432490cf0f1e01940368bcf0bf600840908285114a0b5440f804b05e209d41d74399824201a440f875b0f7d00860108015035d02be32480ae858b319c2fc8d9482df009c0b782c48717163403682f884f33c4c13c438390ea08321bccca50cf90dde20c854685d30ba417c425590de106439e8255095907a63ae81e9233a028c2ca83e90fee01c402f838a869f11d4038434582ee0c52173c31305cd0c0e3ec80ac84f30a1413c822b1add03ce079802284f308b414241ed860635c44278d7283a31bf440d81d0834f198413c40af869e10f420d81fd08e6216c1a28121184a1f643ef868d015e069c88a806706f21bbc0f643458836216c090852f01ae1f641a24171883616e40b8434f90b611d40a885bd068b02bc3fe878684bf216c12f432b883611cc2dc81ae861b1d043998028860721544298d9c86031be440642f186560d1468742e98fa216d216bc4170bb90b3642682c98e9206aa0bdc2c90599007600e817a85a7007444942cd803a24aa165c01d0d150b2600e888e856b14141ce41578802055a14ac63d1e210a463a38478850b3c4c1424017979e005c863428b886e100a142cbdd050a08bc5e34285850a2f72143c64906a50a161eb822916e90226330808884f3216c23a8089908e1fdc044425f8146054202bc25f0dc2015a0b5c2591fad05860b581950bc1007600e822302c109461bb8466848306a439b872b047f200c3fc802883cf15cc8ac419d82ee15020b0cf13033a0584583419d803a3c4c1eb821d14c50636439806a82c3088400e414990ba0b2c0f4412d8e8220ca017c63f060100760178f13152e00742578f35144e04bc43982d2803b3c4c017812d16762a5c00e845708ba116422d8b2b050a018c0c68b470be2194c531816116ba216c0908c2502921f643ef89251d12065488a8aeb0386389c0fa8bce82c33c4c017812d167600740c68b470be2298c329828516562a5c22e845b104a0584491814913da213406d83cf15d506360968285005e3c4c54b864903fa117422d818d109a21bc42d887316ae2d7458388250caa248c12889ed11a619745dd8baf01f22b3c3a387eb033a04140f3830d0a92089c11584a3218e2f3c531820f144d079e32e8f13005e2a5c2f285e70586166425180e709c9067632e8f13005e2a5c29b8227045606d48638bcf14c6289c2f2851f041d06360968285005e3c4c5958b3b152e05240b0817116b9058622e845b104a0bc20a4cc250e4204843e8845708ba116c4aa89690a3a16d406382c8825b3c4c01785fb160e04b41138a62825b00bc7898f41152d02ee2b68160812742ec18a402f812600bc1eb834e805f024c00e8a370bfa17e42fa8a8115162a442c8802f05162a8a017c093146e04b404989f901761934412801d0bf22a2c2fa8a910b2217f4540845d08b6197424b857923562e2c3f58805036a29dc215802f13ce27a448c90af14ea1f94143862d121104b6049823f146d02ee049801d0bf22a2c42981e6812708b4049812d003a02ec13c8149031a1934412845d08b6431c5a28f35018e0e841208a57147a06744378a670e4a15641664279943a17e44fa418d95f617e45264149968a431c0638bcf02ee106c324878f00ca21cc39088b1079a05242fc8adb15ce2acc6258ac8829329045228a49189628f205dc12d003a08bc0a483d701750526117814907ae284a0a4c6492166431c5e781dd025a007422b8459168a3cd4107806307ae184c14a8ad7155617dc12c8af3093e3f62049c12d003a05245a185f70bda2c7c5a88497012608bc13c4149825a05c206ac85b01323094379841b10b6026406b80690e2a0522049cc2508ae1164863818d0521016620d805901aa024c0f642918cd641b2121c1cd218e07ee07280f50045039e07390c6838f20fc0b541718cc219240fe885b0242309405187d90fbe05c2096c59d0bf608a41cd4007883644b432181fd0b22001c2f488db1f261fe40e3405580aa45ea05dcaff0bda2bea01ec09b03f500be41c883b0fd61d1c148401d805e00f400e80bb025a19344128bcf02ee08a41c185fb14b9067686380c708ae117422d8c250e420c0a096c01d045e04b202cc05905ae278c17c412d805e00741148a4c805f02ec5e780bb005e00f400e864d104a05dc0ce83d707062bea091c5511345) (q (ReplayFast.packedGroup 6 0x122c6358c4118ae302c392823916ee045c3ea842510a2106c8638649179e031c0bb8373186612dc25c813f040624bc8518baf01b61d1c63183170a3e197425180830bc512e686380c7179e192479d865518821c942128851184e0dac10186a9125e24c463190a3128a19740038f2118ba17348c587eb0722050427d854b027512de61980c718821094428833d02b218241018c27125e04fc8518baf01b61d1c4d18c6286e707f4212885106e6127e4bb893104050dce19e84e3185e0a641b98c2689170acc19543e184722dda195cc1d1882302c2008c6918ae1c943ea832b18d62144245432b981631046348c570e4a307420084730836431c79d8bcf10b630940908c27018e0cac0bb854d0fa23d8c1f088f70876243c18a8c328917195479e82d889130b4c3f787ed0595121e47e84e8890b106441984df09d90e3e1518439071d120638884c90b110a2606d81bb051111fe20688b0878f0c841e3447ba1a60bfa0a4cfaf174a3e4202fc41b0c9221743ae81490afe20c48ce87c700be1bac37b87bf0a92052e0a590c6826f04dc50043bfa336000209fd0c701ba04fa0f0d12d0d1a3e4c0f04395850e0b9a144c7f10cb5014e2bf886f00d20b9436790c71e76014c3828759072a05541df828888f315fc43780690e0a11763ac87be8777045423c404f809e0eec114822f1875115e20083ff198111462af8d50885711c45e543fb87f621544278c4487f731b44298c42809f08a4027822f08ae0fec426842b1886213c7c28c448857213402788a512a6114401f43fb809e3e5422b822f0452013c1dd83bd001611746228c43168a192479d8bcf218e300c06380dd0e4a045c0038063187a11ec3aa842b0af2125c8c584f1013a04fa1ddc3bb001e0fec01f447b8c9e18b4337818b132a27b44a28baf0a321d1c234824d0021115e02784e708ae002a23cc09d02c9119e2cb8466817b1d1c05e4451883619248638f3b179e151c228447190a621545f3446f9726214c5d043fb8bf60f4c1fd437388720dca201c40300d109c63b080bd86aa045c05e4213883619241aa806910de1d6c3828271062e1efc0a6821288db043c0898022889f0d54034886f08071d6c382857f0f7d01462bc8050849b045c12643bb9eca013a05ec57f09b500ae08b802a8093058c0b280490201013e05e8449009d0d9639283038ab2062c47d8f6284f7109c1358364809f02f4114804f04460c0a027c0bd009e08a411183bb17d5008633191790041062e316895b125a3e1a027c04f077602f2027c04f017a08a4231818b109e1a520c5c22908c600fc331822317fa15645dd874913d6226422782ad06ae21cc1e68bef04f60cb40c5404f817a013c16e887707690b76114822317d507ae2bf8000809f198c027800f05ce159a027c0bd10f60f4c02781eb0022154c11483bb06ba21ec20786210cc60ab419082dd0cd6100c235c22317d9100e12c8fca85c308b45b242dd8642100a009c35d10ee103c256873d05c2004c16e446384462ffa230c3270c11117e2bf80ad0f790c0e1dd8bf483d70d742bf84ad08ea0c0c0f54453885e209436a444b84b23d82215c57909b9104e3a3824c880715fc82840298fb200a21cec39d18a217dc63043eb8cc61e742fe83ea877721cc1da404f8aee013a1a3c4190805038e22980e2812b158404a4137868e047c09b43b98d3a112a1c5c3bb04f5014e029838a869f216c1a740af828e02ba0e2c3270389090e0e48242847f10ac11f42c78c7a1e6a12ac2c704a907a642e81e884a31fec12842ab885e19fa11fc1bb0c3d053e18984708263216c09840bd845e053a027c4970e1a13bc11f83b909121b2402782ab10de20ac3e080bd0825053e0058457029e08a422ecc3b0ab2310a11fc5910cba125c2bb870d2356175c277847b047e02b484e41318fbe04c20bdc46d08d605ea0f5c86f03d509362bc824c88b7216c04c445986463032227c725089d09061208276829f08bc0a7445790de0ed222ac4010ab5053e114800b077a30ec60a864f08aa2d141da8c0310b621bc622814f1885115642683b58cba001c3248bcf1e76309409084e9035e462c36387d90b320e4428181cb047e0ed2228c4e90dde06ba15ac2b510060142140c40906d60a02227c3270f2511366b1884f1ac90d1e1a38d01067e32e21a3c333064a334a09bc347026e0cec65f444ba2ee06521fdc3fb218d102e40b85e486b31f0c1f9835908161682221c3cf04f50eee1b889d90776179a141c28300010ad624b86ab092e1974126841313b60ad221ec7150dd21e643b842838ea24084141904e875f179c2f091b10b220eba20ac64111b500be32e802e8827125c85a4047808e3f2c811828320a5100e3fc88031026100a027c4ef009e13da103c625040d013e027873088070c3441642eb839a0baa1f5c5f91b090f860ff88e4878b278c89942b58e361dc203ed18900fa0bc2071c02301c60bf2152c2a50569081e2cb85a3040e00a21dcc4ef009e13da042c5910bc202148e241738b22190420c87e10a8244b40b98680876f18bc3158c9483ef07dc2f3439b8c82140c282802d00f2170a1c8c1ff08dd04b620c87df0259085620b802301c6066410a41518c92200c1cd815080df185c037423d9a4e0e4411e9066876710942178752875f185c2cc845e87431284319439b8ff2) (ReplayFast.packedGroup 6 0xd3415190c105b601340ae41098caa070c34288eb13d2041444b810881e700ac1a6817d0e8e045c18b80f3024a35ba0bec02b069a0a8c5a28c9908322ebc4f381251ade0f540b78d690c82150424281730326067c65082db01be05b41bb416f921a232c69e8d1d080e0dac17b81890b4904961ea810b9a7a0a3468e41098fe2163c2ed85ef01ce355a05ccd7519fe0cb43a4805f168a326420c80b9109a0ddc6b483cf1a7a09ac0848d6f07aa3474203836b031204941c487d1105e0d1c037810b039a072401941258922242a085c44319fe34f413583771ad2106441a88251a3a101c3b3836b03120e1414c838904ae1f44171882f104601bc21e81f51ef1042632a842f03861fc4342857113d60f8c4bf40d98792347205cc6551aea33fc1968749085e017c5a28c990c6a10645818bbb13ce27ac4658905079e34f413582a105ea0bcc082810b02120f741f180b90e421c8c8968d6901b2082410b818702fa12242e940d9865a1d2406385110146093c3808d56817335d467f832d0e9210bc5dd89eb120a34f413582f307c60bd40828655106a0aac2a885551aae0ad42938d6e80bf017c6ba8cd106721c9421881250172326406983cf1a7a03644f38917035620dc1ea8d3d1a3a0dac0b783ab038635ba0d5c6851ade0c340b7c609031205ba05cc3cf017234f2092cd7519a20ce439283cf1a7a02e464c80d3081206ac3a381d11ade049406d41d18c6a09346ab85550e021e5c4df88cb128a08240d3816e83571c945d7812593ce03664bb8c2f061902e68638bcf0636031c0bb84e080bf20d4668835f1aea33fc3a4829b085e0ce439288250caa017c42680b91932034c31a84091ec60c3c47d889b07aa082468e8177070206241be8d690fc2151c7e98125040902e61af8d7519a20ce4863831b184a077c8cd8d1d231e09647e8405f85361d2419c8725055606ac2a88555020a0adc6ab405d803a004c02e8b450432017406c8b45044200ac4288343191e02e4658834d022e017c0cec74701e60c5a05cc6a907b602e2079c9c7074e19741e080f280bf214402f8bae81cf15e415b40d980ba2d14428822118fe2eec02fc9ef113a0f54140405d884a017402f821881731094356405f99d60cd420090c7179e0c6c06381771a66189c1e78d4d0c120dac3908385184a2434426872880bb017c02e822101720884167834310a21094223892f1266428c44c8baf0e8e0f3c64780db19620934651855501b1017602f8851084a431c5e78f410636018c0c880e7018e026c08983cf033a097c08981650aa20d0c11c8851084a080c6738cc719b2017438084691266411c821889903a1080e32a8851084a1c9410189b712661d1c44c83170f2e271c00886fd0e0d097e063831f02b2214412f8cc706d61aa467484a305d5097e42884250e4a080c4978931214625dc5d780db057e1d1c4d182591a5d0676664849f199234543928c2e80bf0d7c1a188510caa088402f82cf18fe092405c874901620a6c16c8551133606aa02fc65510a210948638bcf0636031c0bb805f07fe0f3c0ce825f06d624bc49890a3121a2eec1c28259197907661108c8f190a0a34658405f998e017c678419d999233dc0ec8d1482df06746b4401d802605bc00e80291aed00766bb82b31aee099c69e82e7109a33fc6ba8cd10e4a2c0c0b88c9901a618d42048f6311e623ec468889b0412026442b8d6f13e20c240858109003a0c361ea8d1c85cf099c69e8cd11aea33fc193866106be09ac42d84c320550a06211822100ba321213fc1590001097e1018447066232f20b7c16f00522d14122c221196906562f3806f032a20c2014c85b005108e62bc83ba82df05bc6cf817104330884659416f82de004c11082b3196a33b432490c7179e42cc19e8725018e05dc69a8609079e353a0b7c221002605bc65a8d1319da431c5e78f4100c61c94063820f1b2e1f2c04d88fb125a069c6c680398af200e20d3c555043105be009826702e20f54647801302de21343308c7f04920cf420080b9084632141b5824905360d7c261825904d6396c301416f98fe092414d885b02de06861ea8c8482df0cf4200842306d6080c497800d06be3a12098c7210fa21f2c7a18314814715e413f40998b3e1ffc04c813107d2208c90a882c805311d420c80a3034e097c1f8816f224a00a4416416f8c2e1ccc1868829069e1f3a069ccd101a63262009c013139e04a20b5c1c317dd04a6094801282af1a742cd4129a3ce1dec0944083a3ce004a02fc72508020b62029c05308b2310a029c331064e300a009c0530026159c1ca80828027014c041835d01920fcc009805301060d741458c6b104a03242198c33083a139c60e811f08821dcc62b8c0b0536017c2fd83d310b2317461389f105022374122405f98160d7443b84e7183a103c1e98c270c4208ca029c08300a608e4258813280a731040298445109a302c04187d5218e2f3c6128121018e05dc39082e5184e017c48888f90341017e61387d102ae302a029c08300a60b9c099405380a6017c041835508061f5202fc86f0105014e6208c0b183a0c8c041886f00be014c741816b0faa10fc20d8c25179e053c395816e82d7302c1e487d5184e106c369816a80a7020c02987d480bf017c3ea4083810621cc1e9806a81070f840418239968a1f52041cc690656))))) (q (q (q (ReplayFast.packedGroup 6 0xecc0748d3d19fe0dac14d83d881d308840748c7e807b101406983d702de00f46b48d611a7a0dac084812519310426069800707ae34f4098813f021100f60b780d307ae07740268d47006a034c0038131007a04520b7c3cf01a505761eb81dd009a00d20a6c00701a60f5c0a684af0a6a09146bb414d800e07a4094413f800e1b3c5e790c70e4205dc0638c4a8253034c1eb81dd1aee01346c8412386ea064c0ba4109800e042467f40d381a604fc15640d3827e0e1c003812306ba04fc2fd81ad0f12004c20788771ee2034c3108321025104fe0918007019b21dc1ae812100d2207c066413d8ca208fc3f881bb08f5048e3ea8007089e048a03dc86f06aa191439d85830a5e01ec41541298aca112a091c12319a2347412c8cff0642310414d8007080a1b3c1f283130e421f446b482bd03063db2091c7d5000e12bc1138128819b15fc22e40078246001c06683d31ae9048e00380cd031a35d2089d19b0ad20572085c4ff04c50186322857a800f01841e9800681a7087463f408b867226da030c18d000f01841ea800680c3034c0668d1d000e077400e864519a2044c6bb83cf00c21d1c08b84ff0ae6050c6b7810b04b21dfc1df812280c3347469e836b1e6a3264668808b1ad20184068c43103861fc48bf86848117096419c836b0caa10c44128409160606241c2890b1222244c46890a3001a23bc44c889b107a0a7c14e82f70fde1fb406380d10562022c082821b037e06f41d282d305261bfc165408b8362355c38082970f22022c2a8815e8247071c36b411381a605bc00340d3819a334467f8d1d01a635dc08986011a79044e1e7800681b30d7c0b140d3800e07740e8409d99a2034c1874007819a310466887d30c92106c86380911ac21c940a68d770caa036469e8007025604fc3818d6900c61a34274884d0356048c42680c702261d1c5d789e7128a069c6ab809d0a79044e251865d0226147c4d185e302b21252091cd770caa1c9467f918f024604f20d5cd69188235bc07d858f0511001e6208d3d036e35dc32a841b1a3a06bc6b780071882106c68e81af1ade2f3c79d81aa835f1fc411f8545123a21344ba854705fe35a206cc3c9019a31043e980d91e762f3c00381ab8cba0ed40d7918b0b32102a06cc0cd18821f4c0a38d1d01b205346bb8cd1083602446b08725218e03740638f3b179e19246b781b90356010c2a3884d185e23cc8518baf0e8e045c13784390a3e0c7412881e0835734748c580fb04b23e4206cc0cd029a35dc32a8cd118821f4c20d80911ac233fc06c8d770e4a431c063841b0c9231042028f6305b223dc426896d0a8e20bc1da8d690fa235bc31885d4829b03340a68c408343344c1358d4e82df07740d0801c80c301846b740cd819a05bc6c78f350431033606681ab08820922016c5730059061e3148597017d033606681ab030d071e0868ba50a6506c6053858102bd05fe27f817e819b110400e833d03560b3c21181e7019a088465a88510caa06c449a8851065e20ea0d8c1ab044232d422087d507aa21440ec8441079e1f520bfc3910cba15cc0a191990772128c0d840cd83ce108c19e81ab059e088465a8c7f10a219540e740098cbe191427f857322b246641c884bf0946051429880cd030205fc2cb80090d6900b62d486610c8a456425f8769038e060401683f9072d068633081170341079e22081d1819600720d8c145119106ae113841b0882024400e41a18ede079a0c3c4410fa505f62aa84d282df11042838227003905360b887d2828f106c36940bd90de11d402fc4ad0fb2117a026c01d0026017c0268221026221bc2438c84809b088402640a191120624279404d8026007402f813118f20884026805f003a004c0a3837b06aa04c412c8335017a090405081170299028665780a1014e15a42418ca308d23f120a6c15d02ca466c2c38ed71f96328c1c6825a817b323c65887f1038642f448c89e9017a1a120a3c147048a04c643783550c92106c85090c700d20e64107875b029a09cc18c405f803a004c02f804d021104964448189119a243c602410999ee042408accbd0c92106c85090c706361b3c0bb80c719e21c846534109844231fa02fc013003a017c11080b90341017e009801d00be02e412440f386d620943b383e7106e24641d4405f809a004c00e81e90442017a02ec05d0629017e02f837b087e03a40fe86490836428486386cf07ca06442a684d481d3209414d832307fe323c06fc36b190502e62bf8649083642848638069094a083a02fc3ff196a353c324841b2142431c0bb80c700ba0c543e883e480bb0a6c1918911121a23e449882c103e21152026c3cf002500f6324841b2142431c063817707fe21bc61281210e421f4429587ca803b00746b08d8f0026108c01e8d9110a200d45e78b45063605dc6708d2b08ae0cf41e78d4706d6111c498890d180900f601482b3003a33846b080131a1a099c6a3885b006a431c5e7831b184a04840638177026234aa019c1150045007600e801300ba35d402f841901720a8c1a6802b01e621341bb84751ad20eb40198747106e1de43c0811709b60c5c2bc89c71aae0d24234882f20862044822403386ee35a42188655005634f41a682a3168a326420c81091ade0f540b789e7107a1fac08b804d01d2037c036813501d200cc0d8803c809b) (ReplayFast.packedGroup 6 0x1bec254403b800a1df4001402f8b720fa4044402d98f604a464e40038cc609241178223193600bc2108725005a19a4002812b0076000c008403b83a2198c01d82488007190425585f302061f842c885e90a8216fc0cf89dd000609d40e7402f805e00b61178223193604ac0e88663049210143278005005a108431687250ab219bc4ca8977007a31ec193829b04b20af201ec2231936156431682b30c9e19bc4c990a30446327407c87eb007a040c32e80850b9212840e7820100f2150201ec223079e0402016c22f0446001401e8045193a19842b99159005a0fbc1cb818108fa1cfc08540458cc60924117822318f60a6c2168c9b064e04ac0e884050c9e00143a480250966028c4f5836b0aa2157c4828c8b01b2004417981a300e2029c1348044807b08bc1118c9b02560014070863f03a2198c124857309fe074c36c82590abe00440538477017613c427c8e490d7e00f430e8126814704ac3a4802513d6226409f81ea80a3062c47d8c2e805f19a4095800503c200442f9802e807b134424d80788077028c2bc919b0f0500be0178102800b00ec117812b0cc609240e88223192a001433485f700221c340538202800b08bc01e822318f6198c1248c950c9e0014210812b03a2101401d857f04b2079c47d895b02c20044051919b10de404201ec005022600ea002c12b03a2198c124803b045e160c0ed8669007a09648088051044631ec1908fcb0f4a1ed40a18549000a0dc420840518cd23cfc2c1835502ca058c00281c921c900ee1118051045e10c464d8c950c9a04ac0e8866304920edc01d84210e4a15640d885f70bda00440df81028363326c2ac87250cde26544cb897711320ce46178797018e1c040518010807708bc64a812b03e208bc64d8c9500a204ac0e88663049215cc0ec855f0db2004412c81b100763cfc081821701d63e440d18c8a80a304ac0e88663049208bc1db864f0446325464d8c9d041231ec2168219084208742fb85ed00220144081421d8ab20a6c193840506ca19bc0638995014605f40084219845e088c105c0cb19390826117822305663272102c35506e1080e2c380d1021a1e0a028c7ff00a107c62fb866903d70784008417d8e4a25ac4a2817c83cf0c8414d83c7057a031c288815f0ad20002089c12b03a2198c1248355013a082c12c811303d505f60be84690c1e18441bf85ac813b029c04e41e18b02074a0edc58303a5076609581d383a2198c3c2824883a308bc1118c808207088c1178c968113216c3f0810301121b242e241cf8b220e6c20a41c7880a0c0a080cc9d01b6322a00ac0150e7243d4080412b825611cc09581c703270dec43083d107ea002c4a9803e825708bc11483d3039e064c18d812b188a013c61e83c902fe03ac61641cf87a6071a075c1c301d5071e33183d50fa906fe19c8413136d061e32e81870a3506f66338853187d045608a82c4837710c42148c36821f13fc05484a10cba02fc2a740e18552043c28080e105f902ee27f80ba83071c4424084c9097a220202dc4f709f2271c02d85388247048c622400b83060f4c0054175a27a03ac5b5400b8452198c1de817500160b942398b4507f608bc02941b9986a213c61b40539876014c62241b7845206d61118bf881630f4c058416382ca058c04d8144835f1e2402741a5864a464a058c0b1034a08bc11182e5192d06ae1148c54834b06ac0d241ad8c8e099407783c483570b44058419b84463272058c19b016208bc6b840b18336060c0d6822f0c9e06ac3f1831b08e60be4114817f18ce1c840588c54835b066c11781930357088c64b41a78446326a0c9c1d30325066e0cd81a587aa013a0cdc66303260f540ba4193877a066c1fb417f845230fa004c65d0c8a00240bf41898ab211420c1c189045e33bc1eb81828313060c1e98188831b06d42674189845e088c18d8c7a8307060c1148c108307060c114822300ca2faa0c1c229045e30520bac1d30fa905be1148c2882bb347c4278d20829b213c644413f865a1c043ca4129885e326c6388c930213213c1938108824b17b42f98d5280a7300c2178c4300a60422091c0db185904562fa85ed18c1042632687490e4a2dba078c22907f502c62ac80b081d71fc406d871d016d03a6157905f174a173a069c36b084e174424640d18b0e13e205ec58709ed01c60d18123028900f62c186d88067070c2478308803315cc088803302bd005600c801503b5007643184bf00e24672003c01d07a6001c00e835710e611d401e818c80bf15e415a403d8e7a017a00ec01d007a1f4a00ec007003a020e1ad873d01790076003806101060f5c00e406181e21d0c030403d968a001e003803d05a200f41e980d103ba001c01e82e50fa9034601e83d5010502762c38164810f019c38c404d86aa1d84253403d800e034c1eb803d009a12bc124404d81a60f5c01e8cd103ba0134670403d800e00f404e801b8e7621bc322882b0fb21df42978583010e3d1c05680eb00361ee204ec0d307ae34740ee804d1a5500f601e800701a606a413b87210efa0694094886f0a8e0fb41f483cf04823d041eb80e91ac235bc69e836b013a33fc1aa80d10e8e09b204ec36b08622094202829b08a6144c04e88d305da0c22074c15d01a500f6202800710de034c1eb814d104a00f432284af0e7601ec41587d102de)) (q (ReplayFast.packedGroup 6 0x4843e8841b0c9208a423f83fb1e6a08448638bcf089a202c36d80c702ee083c01c8085024a016403cc58f0b6200444b7846905bd01666b5884f1ad9014e79a8042809b002c235404380860134028c8610102103c01582290446064c4a9828b17da2fac18f83570c4201cc202829b04b2395c06f8af517dd01360218f65009a010c015804f0452014402988730bf6016403c8c59186203ac629407980fe06ec0058079218e30940638721011630ac6368c0f022a071a045c64f01161564155408b986a03ac62f407f9842304c0758c1880f3088c34a807317fe04245f540598056013c0ea8223009a010c1148b4506ae1a545f5816b13ad014e015822900a206ec026804f183601e40db8c6718ca2d140848c0880a30f34021404d80860d7401582290446139c005804d08f22fb2026c04306ba00ac027804d08f206da026c04306ba21dc064843307e600ac273800b0516103c11480590c4201341468c1304663002026cc210466303a021c02b0cc61f540b8822f005608a461d80531886156433187d5009e2d14863812b1806031c6118725009a010c07d8050809b308c5a2808b1805010e331802b0faa106c0cb90c701ba2f3c021822f045230ec0298c43168a300c3928c45018e3cec2ac804d00fe08e409d85f3031627b40918291175d014e026802b045208bc622802b045e01fc33187d50452106c109886f0a8e30b40758c3c809b00ac114822f0cc61f5460a8b4500a600ac11782291876198c3ea841b218e2f3c063817710de151c23c8069187a018c0aa804d0932249a045c259218e051c13f40858312358c2a98d588057088c015405f8766340c2138d3e808b0ffc194914e80670dac019402b8056020c001402b87ae000c5a2802b0052000a015c003045e01142108c9b01163274327802b192e021463d8025083227b44ad88d706f610c40488579014e125c02f82a7079e13dc082843f0e121b0c10d820703190216001834d022e039c218808500060246008816102e63252042c003010a264a045c22f01130f54640402b993a15643168003005631ec01289ed12b619bc2f68c95083244b439082aa805715643168003069a045c015866f0be6039c648402b9326428c0158100810b428c015811700060d340ce8492805b227401640458006141c07b8044806710a4019407f809e05fa016c3ff005901e602781aa800b108c002407583fe0e3a038c7f908cd002e1bd800a80b70dec058405988321682022c00300c2108201ec22d04462df200bc747001b1414272400387ae0034117822d1726005c66680031e822f3c863805b199d0076053870d017a161c00e400d80e208bc00b80031e822f3c863806302ee031c0068045045a2f140268011007a01a4386849d096900f600190c700e20034117822d0c9e0114324841b002e03fc061818f0cc62f2c3928559007a2f3421884e50e8e022a022c003001a3d040958147045e09e41168bad178a17b40228bcb10de096480840458006431c0638071001a08bc7a0812b045a2f142f68bad0e4a1564028400d8006431c0638bcf02ee3cec7a0812b028e01c4117801701ba083c02c83cf00da035402280110aa6013468d8d6d1a7610141b5882508620964000838502b20a3c48590a3001a124c07c829b0e8e1fac67e824b062d016602c8003179e431c1078177002e3d040318071045e031c01c8011009a0f3c69d405980062f3c863820f0136031c0bb80171e82018c0958071045e0164367806902621c8438280d10022013468d8c4b19f901660018bcf218e083c0638177002e3d04031812b00e208bc02c817100e9016603c80591acd01e607580db1a3635ac4f3872512ee30ba03ac0591ad901c6117801700e208b45e1407180062f3c863820f013603740bb8017045e3d046ae80630db604ac0a38d19080a193c1e78d3906d601c4022825900220e142fb89131fba3b6c4ad84c50cdd01c600b822f1aba357c1178017000603ac0b88d6480b7018c0bb80c7041e016602680110073026c01c404d8c5a154c23485f700922654337860d0c160d02024c94512d61612022cbcf03223cec123816d069500f622d885b0d7100ee049802d883e111a00ec01d040a104200fc41b04b900660a085e700b2128c0fd90cc802f006400b822f045a2e4a00bc017095e000a00bc22f003208b40168ba3053610b41b181370006431c5e7819103f6031c0958147175a10145e5864f0cc6007c12c8105002e01d403f83c71c7e0b2413e88f3001a037c5e68369047610ec40c83c2805b000c5e78191003208bc116812b028e2eb45e585df0152007e5e783670672096479b821703ea3e2200cc00301220fb418881910bbe03bc05a85730222006404f81ac800b10c42168d028007088c1fb800503d208bc64e822f18e2000c08b8c7b053620940958c81080a0c8406f83cf19150016001822f000a007c6498c9b0ab231c4392812b1902216c12c833901d2054c8458ba50001007e08b802c800b006c002401d8e1a0f3c02d4005845e000c63881050c9e045c63d8c9b064e0a6c164820a80070fdc0028003003a00ec1178003000a04ac331824903a21084202801f044631ec64e857f04b2079c47990a3057203e200ec57f0eba03142ff8863003a1c2c7c987b8803f000c1aa803b013a0d542bf804d0ec201242a4801f0a0a) (q (ReplayFast.packedGroup 6 0x45241e68009000200ac0058027008608a45f78beb01b601844f3845300e5000e01f83cd17020004001800f050a03ac3c54025802a006c010c0010cc62e0c01587d4803700941eb802f004200dc142800f079a006c000812b007a00a200dc02f000204ac326822900362da45b38b6b080a0e7a01bc3d7005e172c00082290bf60f340ba8b72804b00bc1de802f17961934000800321de03dc0078bc50cee2f0c02585ed0ab219bc4c990a3004a036c5d180371771007614388770006007200ac22d0002011c00a8bcd07ae14ea023c02b002a00bc02b403d8cba13fc2068647036621cc29783910d2e200c250810f01ea0eba01cc86f003900de3248001000604b408c86490546105c0fe843900ea443c2dd8215017e09bc08d81e480130004021802b17fa2fe40128061001227ac5f48105120a071201ac4b1000500560b880150002198c3ea802b0fb500be000805280530004027800f0005009e114846a8037000400182e0802b08a40408223002a0f5c1168b62802b0144000c22d00360004013801508e22f2c4278bcc800308b40f48027002a000417283f68003009c0008015175a214c5db402787a60f5c1168001002a08a45b440018036009c00a800110aa213c1168bcc800308b4013800100360054215402784520f5c1168001003600545bc884f16f5000600a884d004e0074116802700d21c141bd8f3b096221346128689002a03b40c790c7179e00a4336866b003611bc12c80010f6207e40fa86b3006e2052014c027002a21341eb801d803a0832013c01507ee009c1bd8015109a0d6401e4027845a10140138229002a0f5c5b88b63079a17ec5b5805516e5009e3c4801507ed0076013814e8037006c00a817107ed006e014884d21ce00540f4840f06c2271200ac01b002a0074027884d07a6103c2fd808d0c8a1884417881f005e011c4a9838a805f00e402c803500360f4c00a801d009e3dcc01783510099011e00a804f007200d40238667050616041f5884f0739016600d884d12a6103c00a801d009e1914417837b011a14bc130866b0cda207c1c58047103e0e2c208815b074500e600d801507ae06ba00ac039006a0054114801d18ce213c6324039803600541eb8229019a06d201ac01b0892005400e8081036d00761eb801b845e006c4268039003a05741fa8058803b007406580348073006c02d80f100b6006c01c8059844601644278c9c8073006c02d801d109a07f43248121184a3cec8638bcf03be1f7c3ec81cb0322083c1e7803908da061a02dc01d00b6032c027405b803a21342cf83e90ffe116c7ca837b0036017c0e481cd00b6051404680d7224e1bd437986e903ee075c310835f02ce14840c18d5904fa332a02fc59f07e201c41f487ff08b6065403787df105d016e00e8035909a00a404c401d803600540f681710205006e00d807b003a013c1e78270803700d400e801b009d00d61178083109a07a41e78039002a016c0e8884d079e07a401c8035109a0f3c0f48039144621340f483cf0072017c03c8223191501e6202829b03360c84079405584b201e201cc1fd0836048461290c7179e10fc043401d83d2005411481bd0172040a00ac84d002a254c00e8855109e00e402a819a803b00e400e80550446016665b8853193501560bc8014805f05346434015805e005402a884f0072015c11a8039005e005402a884f08c5015e1148bfe80ab00e400e802f0d2900560f98015005e002c01c804d04522fb2026c23500990056017803905ba213400a8437060e00e4017828b06ae0154111822917dd015600a802f0072103c426800b0c4219ac039826b04b23eea017c3d7002b015c1178039109a0054017884f15ea066a01ac22318f500be00e8039034d005633686650cd6007401c884d0446326c4278c9d0052088c044808f0446326c3318c8b019600d439281c306f6005401781f500aa052200ac22319160dac63d842d0cc2070c64a80150e8e210c3f580b712f2236448f830905de0ec200ac08f080a322c1b58c7b19360c9c14d85cb00b215e47528fab012e005408280d880b332543318035064e0a6c648817d120209ea00ec01d07a6020c00e84e70afe213401c801d07ae08a4207862100b101e61b580a080b319b40398783009900761118039003a0164429822907aa2fc202cc03903d208bc64e401d845e007402bc66300721f5200ec84d003a190423283cf00b2161c38680a709ee015c4e3866b0821016600e884d0c8211942e581e9079e06a43be82770fc21a3c2c9830100ae1cac30e87370a8e0fbc311811d0e0a19ac336857f0745007600d80590b0e1c3405384f90616020c335801c80b3088c3368039109a15fc0418c9100aa0004086919b0ad218145d2815f047a150c3dc405598e209646404039909a01fc3248c250e42022c01c8081168a433c4c58229018e05dc02a800b079a06e402c884f184230ac2308c0e80b3002c0b78c0d1896307a02ac3d70073022c01c817101e100e6045884d184a1c8409087d108363cd47a090c7179e01540638177041e05c401c822f089a016436d8085024a01e2045c0cd045e2134324846500fe02e4005814701da08a461281210d8e308c6018c3b00d21f642bf8479015a052c1c982590f3e30e202ec3ff218e2f3c063817700b901fe42690e7045e113c4268c250e42) (ReplayFast.packedGroup 5 0xffc01d40038636000a002c87106f1000e0018c4710e2000e000800307ae0012001c3d7000600441e7822b00022ef400481c30fe20f9485e87d1122e2f3c4868344801300045de8be306d6070c0c2400380022f2400883cf1a7a000c6688015109a002461280ed0e4235840678bcf02ee003a00ac001051a34f2001c001079e34f45e4801100060954097884d0519004600180110002000c057822b17c9004600080af1aed000e3bd83d700060c6c00080059a3a00041158bb28007000c11580048007000400a8003000a11041bd8ba905f621d48638bcf184a15340084015802a39140014015800a08ac0008003000a00545f2882509622e741e78bbd03861fc406940158002094c42e8b9d02421f440f7805d1779000e00280030ef600041158ba880071dec0028015000219441158be310a2000c09c4015800a0004115817117c900161eb8004801f0cdc304400b90e6002a002c0050ca2003c25780f70156000409b8bc919fe33440048d75020e0a6c166400f800a003c7a088790029004643a8121083607f43ec83cf002100560008bcf02ee431c06386490ca220945818d61179233fc6b48431020e163c318886f0242309410684650fa21c840598cd1080a0c9414d830f05820dbc1b688f311ee234447f892512da086c0d284fd0b6a07043a6817a801f00143bd800e802305a4358400f800219444128d61179233fc0048d7508623d045e7800f109a0ccc2ae8d6902ee279c4f689ad0b1e18c44b589230e42142c174400f800200246ba884d177500161eb8001000a191c2e581fd0836003c6bb8f410ad62f3c0728191070600046bb84ff0cb215bc314815700ed003e00f830510b60022005c00100d50026000812f179100160028009001610340fe90c7179e3cec43b80fd02420f2c060806707fa10dc43f800117ca344c0d08d4f020e00ca005c001001621e46bb400b85f6002a004c2870002336c1298d76800b0f5c00280011e8235a414a8d6c800b0014000859d06c604dc031818f00122f346818d771aca0b1c0838d5b08d23d2a004c295001500160028009000243bc3248bf711e2365a004d0ef02e235b2002c00907ae003c5e78177218e031c329800b058e00442f781711a7e340c0028d651af2070c08386310aba11a410d804911a5003e8638bcf018e05dc00582c7006200446b28d790aae11a42f786310092254404a400b800205c46bb400987ae00045e48295179900061178000800727bc44e80448003088c11680030012000400587890452010c1eb8b628017000c0108009800200bc00e802f000200d41de4003802a006c01280031eca005411480010056)))) (q (q (ReplayFast.packedGroup 4 0xaea009c0f70265000e0018c870442347c00c821f13522ed2000c001002500b6000812e80570004605402980022ef2013c001175100960008be2804700045e440218002310200fc0011ae900760008bb2803700046134019800234ca00bc001186500560008bfa802300045ce400f80022dda001c0011a6618f40018d310cae19e443e800e800700446148015000234cc31e80111852274c0014011800234cc31e8225176a15f48d080011a66089c008400f9a3e003c1138c28802b0004699887d001d004643e8d1e801f003c0028bb4801f000453f8d32800f0004003400d80020014001804b001e192420d853f176600341218014801b0004001804b0c9214fc00c8be5179e2e7400d8be310a20cf420d818f01fe00343a38baf079e27bc0168bbc800b005c0008003009600142578011025d005e000822b0006012c007864908362f3c00c818f0a7e03fc6bb801b000219542188d6119a204bc6ba884d0aba0cfc3928017136d006e03481f50741006622d80d510b6090c7cc86b8802b0e8406b80118486078c323865d09fe0e841c880a5101e209c00c400f8006012c0a880030096003c16b8119026a01b41788022801f000c02581510006012c007807d218d003e001804b05ae105c152806d0bce0b0c03790a1094606640c880e28013) (ReplayFast.packedGroup 3 0x3c1eb8018801f0074012800707ae003a012c007003a003c0018007004621bc3ed83f50019007e0038038803b077400e801f000e08942b383f50015007e00381dd046100764378003803a007c003822b0005007600386c10005006608f80050a1d000e00189cf0049000e8ab8bcb00322de4001837b0019006600c82271795006600c8285000617ec012886d17ce2f6c09e83cd177d006630c80248007000c3d68024802321cc016400b803a00a40058027086a431c0638bcf02ee19243c7887300821c84452831f0c120042005d0c7018e2f3c0bb8649005200741b5801900220d4c0054019880a0a6c19082590da2)) (q (ReplayFast.packedGroup 2 0xb54032800385aa000c011800d0461000e1e68002800300243b988790001002643c83cd00120f3c00f4009800e1f6a001c00b05a90006001801d001e006400082d100021e24010811f00120cec009802a801300043c480210036005c39d8025002a03b417c884d0fa20f7c004402580021e2411b80208033) (q (ReplayFast.packedGroup 1 0x632c8000800f21c400040058cf20002001c63b0003001c0008011023e000c28780030462047c0024007800e000e00182d50c92002485982308013) (ReplayFast.packedGroup 0 0x1c00080030009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33782 : (runProg 6 (evenMask 217) (s33782,get4 s33782 0) p33782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h79 h80 h92 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3032 124),Z7543,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3992,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z4954,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2266 u60 60),Z6158,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z3317,(R Z7781 u108 108),(R u65 Z127 65)⟩,⟨(R u20 Z992 20),Z4151,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1759,Z5116,Z1759,Z1759⟩,⟨(R u49 Z2490 49),Z6486,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z298,Z3538,Z298,Z298⟩,⟨Z1181,Z4532,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z5538,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u20 Z2647 20),Z6857,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z472,Z3730,Z472,Z472⟩,⟨Z1317,Z4756,Z1317,Z1317⟩,⟨Z2069,Z5768,Z2069,Z2069⟩,⟨Z2849,Z7237,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 (R u92 Z3096 92) 124),Z7570,(R u65 Z25 65)⟩,⟨(R u16 (R u15 Z780 15) 16),Z4027,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1555 29),Z4978,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6242,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z178,Z3352,Z178,Z178⟩,⟨(R u29 Z1057 29),Z4186,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),Z5151,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),Z6582,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z3589,Z354,Z354⟩,⟨(R u20 Z1202 20),Z4588,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1962,Z5607,Z1962,Z1962⟩,⟨Z2734,Z6955,Z2734,Z2734⟩⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,⟨Z1374,Z4812,Z1374,Z1374⟩,⟨Z2145,Z5919,Z2145,Z2145⟩,⟨Z2872,Z7341,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3246,(R Z7645 u108 108),(R u1 Z42 1)⟩,⟨(R u16 Z796 16),Z4067,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1606,Z5007,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6362,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z226 65),Z3417,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,Z4356,Z1119,Z1119⟩,⟨Z1829,Z5434,Z1829,Z1829⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3639,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u20 Z1218 20),Z4659,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2013 103),Z5666,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2778 126),Z7089,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u15 Z530 15),Z3829,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1406,Z4849,Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z6022,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2892,Z7499,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3294 126),Z7684,(R u1 Z89 1)⟩,⟨(R Z931 u84 84),Z4102,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5041,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6418,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z277,Z3491,Z277,Z277⟩,⟨Z1145,Z4466,Z1145,Z1145⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6806,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z402,Z3689,Z402,Z402⟩,⟨(R Z1250 u84 84),Z4719,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2049,Z5720,Z2049,Z2049⟩,⟨(R u103 Z2823 103),Z7203,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z567,Z3875,Z567,Z567⟩,⟨(R u29 Z1474 29),Z4893,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2236 u108 108),Z6094,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7526,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3042,(R Z7547 u108 108),(R u1 Z11 1)⟩,⟨(R Z696 u13 13),Z3998,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1508 29),Z4960,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z6186,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z139,Z3321,Z7810,Z139⟩,⟨(R u20 Z999 20),Z4162,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1763,Z5126,Z1763,Z1763⟩,⟨(R u49 Z2498 49),Z6535,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3553,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1186,Z4536,Z1186,Z1186⟩,⟨Z1925,Z5550,Z1925,Z1925⟩,⟨(R u124 Z2662 124),(R Z6866 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z478,Z3737,Z478,Z478⟩,⟨(R Z1330 u28 28),Z4761,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2076,Z5774,Z2076,Z2076⟩,⟨Z2855,Z7308,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3201 126),Z7575,(R u65 Z29 65)⟩,⟨(R u16 (R u15 Z784 15) 16),Z4032,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4987,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6258,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z3372,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1082 93),Z4326,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5158,Z1815,Z1815⟩,⟨Z2522,Z6610,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z358 16),Z3595,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u20 Z1206 20),Z4602,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1969,Z5618,Z1969,Z1969⟩,⟨Z2757,(R Z6994 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z506,Z3795,Z506,Z506⟩,⟨(R Z1382 u28 28),Z4821,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2154,Z5966,Z2154,Z2154⟩,⟨Z2878,Z7364,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3261 u125 125),(R Z7653 u108 108),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4075,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1637 92),Z5014,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6374 u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z255,Z3430,Z255,Z255⟩,⟨Z1127,Z4395,Z1127,Z1127⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6682,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3645,Z380,Z380⟩,⟨Z1225,Z4676,Z1225,Z1225⟩,⟨(R u103 Z2026 103),Z5693,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2796,Z7094,Z2796,Z2796⟩⟩,⟨⟨Z542,Z3847,Z542,Z542⟩,⟨(R u124 (R u92 Z1443 92) 124),Z4854,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R Z2188 u108 108),Z6038,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2928 113),Z7504,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3298,(R Z7734 u108 108),(R u1 Z99 1)⟩,⟨Z936,Z4119,Z936,Z936⟩,⟨Z1723,Z5047,Z1723,Z1723⟩,⟨(R u16 Z2453 16),Z6434,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z285,Z3503,Z285,Z285⟩,⟨Z1154,Z4494,Z1154,Z1154⟩,⟨Z1857,Z5494,Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6820,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3707,Z406,Z406⟩,⟨Z1254,Z4738,Z1254,Z1254⟩,⟨(R Z2055 u39 39),Z5733,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7208 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,⟨(R u93 Z1484 93),Z4906,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2240 u108 108),Z6114,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z2991 126),Z7530,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3080 124),(R Z7551 u108 108),(R u1 Z16 1)⟩,⟨(R Z720 u80 80),Z4006,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z4966,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2309 45),(R Z6206 u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u20 Z153 20),Z3326,(R Z7820 u108 108),(R u20 Z153 20)⟩,⟨(R u20 Z1008 20),Z4167,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1788 u39 39),Z5138,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2509 113),Z6550,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3568,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,Z4551,Z1193,Z1193⟩,⟨Z1940,Z5577,Z1940,Z1940⟩,⟨Z2681,Z6903,Z2681,Z2681⟩⟩,⟨⟨Z486,Z3756,Z486,Z486⟩,⟨(R u92 Z1344 92),Z4799,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2110 109),Z5810,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2863,(R Z7313 u108 108),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3208 u125 125) 126),(R Z7598 u108 108),(R u65 Z34 65)⟩,⟨(R u16 Z788 16),Z4047,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4993,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2334 45),Z6274,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3380,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1105,Z4336,Z1105,Z1105⟩,⟨Z1821,Z5178,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z6630 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3615,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1210,Z4619,Z1210,Z1210⟩,⟨Z1974,Z5639,Z1974,Z1974⟩,⟨(R u126 Z2768 126),Z7039,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z510,Z3816,Z510,Z510⟩,⟨Z1386,Z4831,Z1386,Z1386⟩,⟨Z2159,Z5990,Z2159,Z2159⟩,⟨Z2882,Z7390,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3273,Z7666,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4082,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1650 92),Z5020,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u45 Z2394 45),Z6390,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z264,Z3460,Z264,Z264⟩,⟨Z1134,Z4404,Z1134,Z1134⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z6757 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z386,Z3653,Z386,Z386⟩,⟨Z1235,Z4691,Z1235,Z1235⟩,⟨Z2030,Z5708,Z2030,Z2030⟩,⟨(R Z2810 u39 39),Z7131,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z559 u79 79),Z3852,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u92 Z1451 92),Z4864,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2197,Z6062,Z2197,Z2197⟩,⟨Z2946,Z7508,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 (R u124 Z3302 124) 126),Z7742,(R u1 Z103 1)⟩,⟨Z980,Z4136,Z980,Z980⟩,⟨Z1735,Z5091,Z1735,Z1735⟩,⟨Z2469,Z6454,Z2469,Z2469⟩⟩,⟨⟨Z289,Z3515,Z289,Z289⟩,⟨Z1169,Z4514,Z1169,Z1169⟩,⟨(R Z1866 u108 108),Z5516,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1278,Z4742,Z1278,Z1278⟩,⟨(R u103 Z2059 103),Z5739,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2835,Z7213,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z583 16),Z3892,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1489 93),Z4910,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2246,Z6130,Z2246,Z2246⟩,⟨Z3018,Z7534,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u92 Z3087 92) 124),Z7556,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4015,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4972,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2315 109),Z6222,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z163,Z3335,Z7846,Z163⟩,⟨Z1042,Z4172,Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z5143,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2513 113),Z6566,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3575,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1198,Z4566,Z1198,Z1198⟩,⟨Z1947,Z5599,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z3762,Z496,Z496⟩,⟨(R u92 Z1349 92),Z4806,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2122 109),Z5853,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7317,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3234,Z7622,(R u1 Z38 1)⟩,⟨(R u16 Z792 16),Z4052,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1590 93),Z5002,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3386,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1114,Z4350,Z1114,Z1114⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨(R u49 Z2530 49),(R Z6646 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3632,Z366,Z366⟩,⟨(R u20 Z1214 20),Z4654,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2008 103),Z5654,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2773,Z7085,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z519 15),Z3823,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u92 Z1392 92),Z4838,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2170,Z6006,Z2170,Z2170⟩,⟨Z2887,Z7493,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3290 u60 60) u62 62),Z7675,(R u65 Z70 65)⟩,⟨(R u20 Z894 20),Z4088,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5028,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6402,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z270,Z3467,Z270,Z270⟩,⟨Z1140,Z4432,Z1140,Z1140⟩,⟨Z1844,Z5468,Z1844,Z1844⟩,⟨(R u49 Z2578 49),Z6798,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z395,Z3674,Z395,Z395⟩,⟨Z1242,Z4696,Z1242,Z1242⟩,⟨Z2044,Z5713,Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z7174,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z563 u79 79),Z3857,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u92 (R Z1460 u84 84) 92),Z4872,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨Z2211,Z6078,Z2211,Z2211⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7522,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3307 124),Z7761,(R u65 Z117 65)⟩,⟨(R Z985 u84 84),Z4146,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,Z5097,Z1751,Z1751⟩,⟨(R (R Z2484 u80 80) u108 108),Z6470,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z294,Z3531,Z294,Z294⟩,⟨Z1173,Z4526,Z1173,Z1173⟩,⟨(R Z1870 u108 108),Z5532,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2616 113),Z6848,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z462,Z3724,Z462,Z462⟩,⟨Z1304,Z4747,Z1304,Z1304⟩,⟨(R u103 Z2063 103),Z5749,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2845,Z7223,Z2845,Z2845⟩⟩,⟨⟨(R u92 Z605 92),Z3979,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1494 93),Z4915,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2255,(R Z6142 u108 108),Z2255,Z2255⟩,⟨(R u124 Z3028 124),(R Z7539 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3033 124),Z7544,(R u1 Z4 1)⟩,⟨Z671,Z3994,Z671,Z671⟩,⟨(R u29 Z1503 29),Z4955,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2267 u60 60),Z6170,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z3318,Z7786,(R u65 Z128 65)⟩,⟨(R u20 Z993 20),Z4152,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1760,Z5117,Z1760,Z1760⟩,⟨(R u49 Z2491 49),Z6490,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z299,Z3539,Z299,Z299⟩,⟨Z1182,Z4533,Z1182,Z1182⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5541,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2649 u60 60),(R Z6863 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z475,Z3732,Z475,Z475⟩,⟨Z1327,Z4757,Z1327,Z1327⟩,⟨Z2072,Z5769,Z2072,Z2072⟩,⟨Z2850,(R Z7272 u108 108),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 (R Z3099 u108 108) 124),(R Z7571 u108 108),(R u65 Z26 65)⟩,⟨(R u16 (R u15 Z781 15) 16),Z4028,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4980,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2322 109),Z6246,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3353,Z180,Z180⟩,⟨(R u93 Z1070 93),Z4187,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z5152,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),(R Z6602 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3591,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1203,Z4593,Z1203,Z1203⟩,⟨Z1963,Z5608,Z1963,Z1963⟩,⟨Z2746,(R Z6975 u108 108),Z2746,Z2746⟩⟩,⟨⟨Z502,Z3774,Z502,Z502⟩,⟨Z1377,Z4815,Z1377,Z1377⟩,⟨Z2150,Z5954,Z2150,Z2150⟩,⟨Z2873,Z7342,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3258 u125 125),Z7646,(R u1 Z43 1)⟩,⟨(R u16 Z797 16),Z4070,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1622 16),Z5008,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u109 Z2362 109),Z6366,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3420,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,Z4366,Z1121,Z1121⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6670,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3641,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u20 Z1219 20),Z4671,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2022 103),Z5667,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2780 126),Z7090,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z4850,Z1412,Z1412⟩,⟨(R Z2185 u108 108),Z6026,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2893,Z7500,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3295 124),Z7686,(R u1 Z90 1)⟩,⟨(R Z932 u84 84),Z4103,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5042,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z6422 u108 108),Z2435,Z2435⟩⟩,⟨⟨Z281,Z3495,Z281,Z281⟩,⟨Z1146,Z4470,Z1146,Z1146⟩,⟨Z1851,Z5477,Z1851,Z1851⟩,⟨(R u49 Z2589 49),(R Z6811 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3690,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1251,Z4733,Z1251,Z1251⟩,⟨Z2050,Z5721,Z2050,Z2050⟩,⟨(R u103 Z2827 103),Z7205,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z569,Z3880,Z569,Z569⟩,⟨(R u29 Z1477 29),Z4894,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u108 108),Z6098,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7527,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3044,(R Z7548 u108 108),(R u1 Z12 1)⟩,⟨Z714,Z3999,Z714,Z714⟩,⟨(R u93 Z1528 93),Z4961,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),Z6194,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z141,Z3323,Z7811,Z141⟩,⟨(R u20 Z1001 20),Z4163,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1765,Z5127,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6538,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3563,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1187,Z4538,Z1187,Z1187⟩,⟨Z1930,Z5552,Z1930,Z1930⟩,⟨(R u124 Z2665 124),Z6873,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z481,Z3738,Z481,Z481⟩,⟨(R Z1333 u28 28),Z4762,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2082,Z5779,Z2082,Z2082⟩,⟨Z2857,Z7310,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R Z3205 u125 125) 126),Z7577,(R u65 Z30 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z4035,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1566 29),Z4990,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z6262,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3373,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1083 93),Z4327,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5160,Z1818,Z1818⟩,⟨(R u49 Z2523 49),Z6614,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3596,Z359,Z359⟩,⟨(R u20 Z1207 20),Z4603,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1971,Z5620,Z1971,Z1971⟩,⟨(R u126 Z2762 126),(R Z7002 u108 108),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z507,Z3797,Z507,Z507⟩,⟨(R Z1383 u28 28),Z4822,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2156,Z5974,Z2156,Z2156⟩,⟨Z2879,(R Z7370 u108 108),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3263 u125 125),Z7654,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4078,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1641,Z5015,Z1641,Z1641⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z261,Z3452,Z261,Z261⟩,⟨Z1131,Z4396,Z1131,Z1131⟩,⟨Z1834,Z5454,Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z6694,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,Z3647,Z382,Z382⟩,⟨Z1229,Z4679,Z1229,Z1229⟩,⟨(R u103 Z2027 103),Z5697,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,Z7108,Z2802,Z2802⟩⟩,⟨⟨Z546,Z3848,Z546,Z546⟩,⟨(R u92 Z1445 92),Z4855,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z7505 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3299,Z7735,(R u1 Z100 1)⟩,⟨(R u20 Z941 20),Z4130,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1729,Z5050,Z1729,Z1729⟩,⟨(R u16 Z2454 16),Z6438,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z286,Z3505,Z286,Z286⟩,⟨Z1155,Z4495,Z1155,Z1155⟩,⟨Z1860,Z5499,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z6822 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3708,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z4739,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2056,Z5734,Z2056,Z2056⟩,⟨Z2831,Z7209,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z576 16),Z3884,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),Z4907,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z6115,Z2241,Z2241⟩,⟨Z2999,Z7531,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u92 Z3082 92) 124),Z7553,(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4007,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z4967,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6210,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u20 Z158 20),Z3327,(R Z7825 u108 108),(R u20 Z158 20)⟩,⟨(R (R u20 Z1011 20) u28 28),Z4168,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1789,Z5139,Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z332,Z3569,Z332,Z332⟩,⟨Z1195,Z4553,Z1195,Z1195⟩,⟨Z1943,Z5580,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6918,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z3758,Z489,Z489⟩,⟨(R u92 Z1345 92),Z4802,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2115 109),Z5838,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2864,Z7314,Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3209 u125 125) 126),(R Z7605 u108 108),Z35⟩,⟨(R u16 Z789 16),Z4048,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1580 93),Z4997,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z6278,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3382,Z194,Z194⟩,⟨Z1107,Z4343,Z1107,Z1107⟩,⟨Z1822,Z5183,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z6634 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z363,Z3617,Z363,Z363⟩,⟨Z1211,Z4649,Z1211,Z1211⟩,⟨Z1975,Z5643,Z1975,Z1975⟩,⟨(R u126 Z2769 126),Z7054,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z511,Z3817,Z511,Z511⟩,⟨(R u92 Z1388 92),Z4833,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2160,Z5994,Z2160,Z2160⟩,⟨Z2883,Z7489,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3274,(R Z7667 u108 108),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4083,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),Z5022,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6394,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z267,Z3462,Z267,Z267⟩,⟨Z1135,Z4418,Z1135,Z1135⟩,⟨Z1838,Z5460,Z1838,Z1838⟩,⟨Z2575,(R Z6772 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z389,Z3660,Z389,Z389⟩,⟨Z1236,Z4692,Z1236,Z1236⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨(R u103 Z2816 103),Z7139,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z560 u79 79),Z3854,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4867,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2198,Z6066,Z2198,Z2198⟩,⟨(R (R Z2967 u60 60) u62 62),Z7509,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 (R u124 Z3303 124) 126),(R Z7748 u108 108),(R u1 Z104 1)⟩,⟨Z981,Z4138,Z981,Z981⟩,⟨Z1736,Z5092,Z1736,Z1736⟩,⟨Z2475,Z6458,Z2475,Z2475⟩⟩,⟨⟨Z290,Z3527,Z290,Z290⟩,⟨Z1170,Z4515,Z1170,Z1170⟩,⟨Z1867,Z5521,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z4744,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2060 103),Z5742,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2840,Z7214,Z2840,Z2840⟩⟩,⟨⟨Z593,Z3974,Z593,Z593⟩,⟨(R u93 Z1490 93),Z4911,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,Z6131,Z2247,Z2247⟩,⟨(R Z3020 u60 60),Z7535,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3089 124),Z7558,(R u65 Z22 65)⟩,⟨(R u15 (R Z750 u13 13) 15),Z4016,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4973,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2317 109),Z6226,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z172,Z3337,Z7848,Z172⟩,⟨(R u29 Z1044 29),Z4174,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z5144,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2514 113),Z6570,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3577,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1199,Z4568,Z1199,Z1199⟩,⟨Z1948,Z5601,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6951,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,⟨Z1353,Z4807,Z1353,Z1353⟩,⟨Z2133,Z5856,Z2133,Z2133⟩,⟨Z2868,Z7318,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3235,Z7625,(R u1 Z39 1)⟩,⟨(R u16 Z793 16),Z4062,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1592 93),Z5003,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6351,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3390,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1116,Z4351,Z1116,Z1116⟩,⟨Z1826,Z5422,Z1826,Z1826⟩,⟨(R u49 Z2531 49),Z6654,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3633,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1215,Z4655,Z1215,Z1215⟩,⟨(R u103 Z2009 103),Z5656,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2774 126),Z7086,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z522,Z3825,Z522,Z522⟩,⟨(R u92 Z1394 92),Z4839,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2179,Z6010,Z2179,Z2179⟩,⟨Z2889,(R Z7494 u108 108),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R u124 Z3291 124) 126),Z7677,(R u65 Z71 65)⟩,⟨Z908,Z4094,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z6403,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z273,Z3471,Z273,Z273⟩,⟨Z1142,Z4443,Z1142,Z1142⟩,⟨Z1845,Z5469,Z1845,Z1845⟩,⟨(R u49 Z2579 49),(R Z6799 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z398,Z3675,Z398,Z398⟩,⟨Z1243,Z4706,Z1243,Z1243⟩,⟨Z2045,Z5716,Z2045,Z2045⟩,⟨Z2820,Z7175,Z2820,Z2820⟩⟩,⟨⟨(R Z564 u79 79),Z3861,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1469 29),Z4885,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨(R u124 Z2975 124),Z7523,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3308 124),(R Z7769 u108 108),(R u65 Z118 65)⟩,⟨(R Z986 u84 84),Z4147,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1752,Z5104,Z1752,Z1752⟩,⟨(R Z2485 u80 80),Z6474,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z295,Z3533,Z295,Z295⟩,⟨Z1175,Z4527,Z1175,Z1175⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z6849 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z465,Z3725,Z465,Z465⟩,⟨Z1307,Z4750,Z1307,Z1307⟩,⟨(R u103 Z2064 103),Z5754,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,Z7232,Z2846,Z2846⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3980,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z4916,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,Z6146,Z2257,Z2257⟩,⟨(R u124 Z3029 124),Z7540,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3035 124),Z7545,(R u1 Z5 1)⟩,⟨(R u16 Z682 16),Z3995,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1505 29),Z4956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2268 u60 60),Z6178,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3319,Z7789,(R u65 Z129 65)⟩,⟨(R u20 Z995 20),Z4155,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1761,Z5122,Z1761,Z1761⟩,⟨(R u49 Z2492 49),Z6491,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3540,Z300,Z300⟩,⟨Z1183,Z4534,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5546,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2659 124),(R Z6864 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z476,Z3733,Z476,Z476⟩,⟨(R Z1328 u28 28),Z4758,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2074,Z5770,Z2074,Z2074⟩,⟨Z2851,Z7285,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3121 29) 45),Z7572,(R u65 Z27 65)⟩,⟨(R u16 (R u15 Z782 15) 16),Z4030,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1557 29),Z4981,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z6254,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3355,Z182,Z182⟩,⟨(R u93 Z1076 93),Z4314,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1810 103),Z5153,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2519 113),(R Z6603 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z356,Z3593,Z356,Z356⟩,⟨Z1204,Z4595,Z1204,Z1204⟩,⟨Z1966,Z5610,Z1966,Z1966⟩,⟨Z2750,Z6979,Z2750,Z2750⟩⟩,⟨⟨Z503,Z3793,Z503,Z503⟩,⟨Z1380,Z4816,Z1380,Z1380⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨Z2875,Z7353,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3259 u125 125),Z7650,(R u1 Z44 1)⟩,⟨(R u16 Z803 16),Z4071,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u16 Z1626 16),Z5011,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6370,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z244,Z3422,Z244,Z244⟩,⟨Z1122,Z4378,Z1122,Z1122⟩,⟨Z1831,Z5437,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3642,Z372,Z372⟩,⟨(R u20 Z1220 20),Z4674,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2024 103),Z5671,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2783,Z7091,Z2783,Z2783⟩⟩,⟨⟨Z536,Z3842,Z536,Z536⟩,⟨(R u92 Z1440 92),Z4852,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2186 u108 108),Z6030,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2895 49),Z7502,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3296 124),Z7687,(R u1 Z91 1)⟩,⟨(R Z933 u84 84),Z4104,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5043,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2451 16),Z6426,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z282,Z3496,Z282,Z282⟩,⟨Z1147,Z4476,Z1147,Z1147⟩,⟨Z1854,Z5488,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6817,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3691,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1252 u84 84),Z4736,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R Z2052 u39 39),Z5724,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2828,Z7206,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z570 16),Z3881,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1481 29),Z4897,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2238 u108 108),Z6102,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2988 124),Z7528,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3051,(R Z7549 u108 108),(R u1 Z13 1)⟩,⟨(R Z718 u80 80),Z4002,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z4962,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z6198,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u20 Z147 20),Z3324,(R Z7818 u108 108),(R u20 Z147 20)⟩,⟨(R u20 Z1002 20),Z4164,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1786 u39 39),Z5128,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),(R Z6542 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3564,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1191,Z4539,Z1191,Z1191⟩,⟨Z1936,Z5554,Z1936,Z1936⟩,⟨(R u124 Z2671 124),Z6876,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z483,Z3739,Z483,Z483⟩,⟨(R u92 Z1335 92),Z4763,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨Z2859,Z7311,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3206 u125 125) 126),(R Z7590 u108 108),(R u65 Z31 65)⟩,⟨(R u16 (R u15 Z786 15) 16),Z4036,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4991,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2331 45),(R Z6266 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3375,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1091,Z4332,Z1091,Z1091⟩,⟨Z1819,Z5172,Z1819,Z1819⟩,⟨(R u49 Z2524 49),Z6618,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3613,Z360,Z360⟩,⟨(R u20 Z1208 20),Z4604,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1972,Z5632,Z1972,Z1972⟩,⟨Z2763,(R Z7016 u108 108),Z2763,Z2763⟩⟩,⟨⟨Z508,Z3799,Z508,Z508⟩,⟨(R Z1384 u28 28),Z4827,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2157,Z5978,Z2157,Z2157⟩,⟨Z2880,(R Z7377 u108 108),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3264,(R Z7660 u108 108),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4079,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1643 92),Z5016,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u45 Z2385 45),Z6382,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z262,Z3454,Z262,Z262⟩,⟨Z1132,Z4402,Z1132,Z1132⟩,⟨Z1835,Z5455,Z1835,Z1835⟩,⟨(R u113 Z2556 113),Z6717,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z383,Z3649,Z383,Z383⟩,⟨Z1230,Z4680,Z1230,Z1230⟩,⟨(R u103 Z2028 103),Z5698,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2805,Z7114,Z2805,Z2805⟩⟩,⟨⟨Z547,Z3849,Z547,Z547⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4858,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨(R u113 Z2939 113),Z7506,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3300,Z7740,(R u1 Z101 1)⟩,⟨Z962,Z4132,Z962,Z962⟩,⟨Z1730,Z5053,Z1730,Z1730⟩,⟨(R u16 Z2455 16),Z6442,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z287,Z3506,Z287,Z287⟩,⟨Z1158,Z4496,Z1158,Z1158⟩,⟨Z1863,Z5502,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),Z4740,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2057 103),Z5737,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),Z7210,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z578 16),Z3885,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1486 93),Z4908,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨Z3012,(R Z7532 u108 108),Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3083 124),Z7554,(R u65 Z19 65)⟩,⟨Z722,Z4008,Z722,Z722⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4968,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3328,Z7835,(R u20 Z160 20)⟩,⟨(R (R u20 Z1013 20) u28 28),Z4170,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨(R Z1791 u39 39),Z5141,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),Z6558,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3572,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,Z4554,Z1196,Z1196⟩,⟨Z1945,Z5593,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6946,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z3759,Z491,Z491⟩,⟨(R u92 Z1347 92),Z4803,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2116 109),Z5842,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2865,Z7315,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z7606,(R u1 Z36 1)⟩,⟨(R u16 Z790 16),Z4050,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1581 93),Z4998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6282,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3384,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z4345,Z1108,Z1108⟩,⟨Z1823,Z5186,Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R Z6638 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3619,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u20 Z1212 20),Z4651,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1976,Z5646,Z1976,Z1976⟩,⟨Z2770,Z7082,Z2770,Z2770⟩⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨(R u92 Z1389 92),Z4834,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2161,Z5998,Z2161,Z2161⟩,⟨Z2884,Z7491,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3284,(R Z7668 u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4084,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z5023,Z1659,Z1659⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6398,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨Z268,Z3463,Z268,Z268⟩,⟨Z1137,Z4426,Z1137,Z1137⟩,⟨Z1841,Z5464,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z6793,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z391,Z3671,Z391,Z391⟩,⟨Z1237,Z4694,Z1237,Z1237⟩,⟨Z2042,Z5711,Z2042,Z2042⟩,⟨Z2817,(R Z7152 u108 108),Z2817,Z2817⟩⟩,⟨⟨(R Z561 u79 79),Z3855,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z4869,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2199,Z6070,Z2199,Z2199⟩,⟨(R (R Z2968 u60 60) u62 62),Z7510,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z3304 126),(R Z7749 u108 108),(R u65 Z115 65)⟩,⟨(R Z983 u84 84),Z4139,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,Z5093,Z1737,Z1737⟩,⟨(R Z2482 u108 108),Z6462,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z291,Z3528,Z291,Z291⟩,⟨Z1171,Z4516,Z1171,Z1171⟩,⟨(R Z1868 u108 108),Z5526,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2614 113),(R Z6841 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3719,Z455,Z455⟩,⟨(R u93 Z1292 93),Z4745,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2061 103),Z5743,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2841,Z7215,Z2841,Z2841⟩⟩,⟨⟨(R u92 Z594 92),Z3975,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1491 93),Z4912,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2249,Z6134,Z2249,Z2249⟩,⟨(R Z3023 u60 60),Z7536,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u92 Z3091 92) 124),Z7559,(R u65 Z23 65)⟩,⟨(R u16 (R u15 Z778 15) 16),Z4023,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1553,Z4974,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z174,Z3339,Z174,Z174⟩,⟨(R u29 Z1050 29),Z4175,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1799,Z5147,Z1799,Z1799⟩,⟨(R u113 Z2515 113),(R Z6574 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3578,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1200,Z4572,Z1200,Z1200⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z6952 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z498,Z3765,Z498,Z498⟩,⟨Z1358,Z4808,Z1358,Z1358⟩,⟨Z2136,Z5859,Z2136,Z2136⟩,⟨Z2869,Z7319,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3237,Z7631,(R u1 Z40 1)⟩,⟨(R u16 Z794 16),Z4063,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1594 93),Z5005,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),Z6354,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3412,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1117,Z4352,Z1117,Z1117⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3635,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1216,Z4656,Z1216,Z1216⟩,⟨(R u103 Z2010 103),Z5658,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2775 126),Z7087,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u15 Z524 15),Z3826,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u92 Z1395 92),Z4844,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z2890,Z7495,Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z87,(R u126 Z3292 126),Z7680,Z87⟩,⟨Z926,Z4095,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5037,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6410,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z275,Z3475,Z275,Z275⟩,⟨Z1143,Z4450,Z1143,Z1143⟩,⟨Z1847,Z5474,Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z6800,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3677,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1247,Z4707,Z1247,Z1247⟩,⟨Z2046,Z5718,Z2046,Z2046⟩,⟨(R u103 Z2821 103),(R Z7181 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨(R u29 Z1470 29),Z4889,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨(R u126 Z2978 126),(R Z7524 u108 108),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3309 124),Z7770,(R u65 Z125 65)⟩,⟨Z988,Z4148,Z988,Z988⟩,⟨Z1755,Z5105,Z1755,Z1755⟩,⟨(R (R Z2486 u80 80) u108 108),Z6478,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z296,Z3534,Z296,Z296⟩,⟨Z1179,Z4528,Z1179,Z1179⟩,⟨(R u45 Z1879 45),Z5535,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2628,Z6850,Z2628,Z2628⟩⟩,⟨⟨Z466,Z3726,Z466,Z466⟩,⟨Z1315,Z4753,Z1315,Z1315⟩,⟨(R u103 Z2065 103),Z5756,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2847,Z7234,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3990,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4917,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2260,Z6150,Z2260,Z2260⟩,⟨(R u124 Z3030 124),Z7541,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3037,(R Z7546 u108 108),(R u1 Z8 1)⟩,⟨Z688,Z3996,Z688,Z688⟩,⟨(R u29 Z1506 29),Z4957,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2298 45),Z6182,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3320,(R Z7797 u108 108),(R u65 Z130 65)⟩,⟨(R u20 Z996 20),Z4156,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1762,Z5123,Z1762,Z1762⟩,⟨(R u49 Z2494 49),Z6534,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3547,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1184,Z4535,Z1184,Z1184⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,⟨Z2660,(R Z6865 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z477,Z3735,Z477,Z477⟩,⟨(R Z1329 u28 28),Z4759,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2075,Z5773,Z2075,Z2075⟩,⟨Z2852,Z7307,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3195 126),Z7574,(R u65 Z28 65)⟩,⟨(R u16 (R u15 Z783 15) 16),Z4031,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1564 29),Z4986,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),Z6255,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3359,Z185,Z185⟩,⟨(R u93 Z1077 93),Z4316,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5156,Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6606,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3594,Z357,Z357⟩,⟨Z1205,Z4599,Z1205,Z1205⟩,⟨Z1967,Z5612,Z1967,Z1967⟩,⟨(R Z2756 u62 62),Z6992,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z504,Z3794,Z504,Z504⟩,⟨(R Z1381 u28 28),Z4819,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2152,Z5962,Z2152,Z2152⟩,⟨Z2877,Z7356,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3260 u125 125),Z7651,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4074,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u28 28),Z5012,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u109 Z2364 109),Z6371,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3427,Z247,Z247⟩,⟨Z1124,Z4384,Z1124,Z1124⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨(R u113 Z2553 113),Z6678,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3644,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1221,Z4675,Z1221,Z1221⟩,⟨(R u103 Z2025 103),Z5675,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2787,Z7093,Z2787,Z2787⟩⟩,⟨⟨Z541,Z3843,Z541,Z541⟩,⟨(R u92 Z1442 92),Z4853,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2187,Z6034,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z7503,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3297 124),Z7733,(R u1 Z92 1)⟩,⟨Z934,Z4107,Z934,Z934⟩,⟨Z1712,Z5046,Z1712,Z1712⟩,⟨Z2452,Z6430,Z2452,Z2452⟩⟩,⟨⟨Z284,Z3498,Z284,Z284⟩,⟨Z1148,Z4487,Z1148,Z1148⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6819,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3696,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1253 u84 84),Z4737,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2053 u39 39),Z5732,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2829 103),Z7207,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z572 16),Z3882,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4900,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2239 u108 108),Z6106,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z2989 126),Z7529,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3079 124),(R Z7550 u108 108),(R u1 Z15 1)⟩,⟨(R Z719 u80 80),Z4003,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4965,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2306 45),Z6202,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u20 Z151 20),Z3325,(R Z7819 u108 108),(R u20 Z151 20)⟩,⟨(R u20 Z1005 20),Z4165,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1787 u39 39),Z5133,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z329,Z3566,Z329,Z329⟩,⟨Z1192,Z4550,Z1192,Z1192⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨(R Z2677 u84 84),Z6887,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z485,Z3741,Z485,Z485⟩,⟨Z1343,Z4764,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5807,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2860,Z7312,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3207 u125 125) 126),Z7597,(R u65 Z32 65)⟩,⟨(R u16 (R u15 Z787 15) 16),Z4046,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1568 29),Z4992,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),Z6270,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3378,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,Z4334,Z1095,Z1095⟩,⟨Z1820,Z5173,Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6622,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3614,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1209,Z4608,Z1209,Z1209⟩,⟨Z1973,Z5638,Z1973,Z1973⟩,⟨Z2764,Z7029,Z2764,Z2764⟩⟩,⟨⟨Z509,Z3810,Z509,Z509⟩,⟨(R Z1385 u28 28),Z4828,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2158,Z5982,Z2158,Z2158⟩,⟨Z2881,(R Z7378 u108 108),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3272,Z7661,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4080,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1647,Z5017,Z1647,Z1647⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6386,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z263,Z3456,Z263,Z263⟩,⟨Z1133,Z4403,Z1133,Z1133⟩,⟨Z1836,Z5457,Z1836,Z1836⟩,⟨(R u113 Z2557 113),Z6748,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z385,Z3651,Z385,Z385⟩,⟨Z1231,Z4689,Z1231,Z1231⟩,⟨(R u103 Z2029 103),Z5701,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2808 u39 39),Z7128,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z548,Z3850,Z548,Z548⟩,⟨(R u124 (R u92 Z1449 92) 124),Z4863,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2196,Z6054,Z2196,Z2196⟩,⟨(R Z2942 u125 125),Z7507,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R u124 Z3301 124) 126),(R Z7741 u108 108),(R u1 Z102 1)⟩,⟨Z979,Z4134,Z979,Z979⟩,⟨Z1734,Z5088,Z1734,Z1734⟩,⟨Z2456,Z6446,Z2456,Z2456⟩⟩,⟨⟨Z288,Z3512,Z288,Z288⟩,⟨Z1167,Z4510,Z1167,Z1167⟩,⟨(R Z1865 u108 108),Z5510,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2605 113),Z6828,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3712,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),Z4741,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2058 103),Z5738,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2833 103),Z7212,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z580,Z3886,Z580,Z580⟩,⟨(R u93 Z1487 93),Z4909,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,Z6122,Z2244,Z2244⟩,⟨Z3017,Z7533,Z3017,Z3017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u92 Z3085 92) 124),Z7555,(R u65 Z20 65)⟩,⟨(R u16 (R u15 Z729 15) 16),Z4009,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1534 93),Z4969,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3333,Z7844,(R u20 Z161 20)⟩,⟨(R (R u20 Z1015 20) u28 28),Z4171,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R u103 Z1796 103),Z5142,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3574,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1197,Z4556,Z1197,Z1197⟩,⟨Z1946,Z5598,Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6949,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z3761,Z492,Z492⟩,⟨(R u92 Z1348 92),Z4804,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2121 109),Z5846,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2866,Z7316,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3216,(R Z7612 u108 108),(R u1 Z37 1)⟩,⟨(R u16 Z791 16),Z4051,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1583 93),Z5001,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z6286,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3385,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z4348,Z1111,Z1111⟩,⟨Z1824,Z5189,Z1824,Z1824⟩,⟨(R u49 Z2529 49),(R Z6642 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z365,Z3620,Z365,Z365⟩,⟨(R u20 Z1213 20),Z4652,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2004 103),Z5653,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 Z2771 126),Z7083,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u15 Z518 15),Z3820,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 Z1391 92),Z4837,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2162,(R Z6002 u108 108),Z2162,Z2162⟩,⟨Z2885,Z7492,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3287 u60 60) u62 62),(R Z7672 u108 108),(R u65 Z69 65)⟩,⟨Z883,Z4087,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6399,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z269,Z3465,Z269,Z269⟩,⟨Z1138,Z4427,Z1138,Z1138⟩,⟨Z1843,Z5467,Z1843,Z1843⟩,⟨(R u49 Z2577 49),Z6794,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z392,Z3672,Z392,Z392⟩,⟨Z1241,Z4695,Z1241,Z1241⟩,⟨Z2043,Z5712,Z2043,Z2043⟩,⟨Z2818,Z7165,Z2818,Z2818⟩⟩,⟨⟨Z562,Z3856,Z562,Z562⟩,⟨(R u124 (R u92 Z1458 92) 124),Z4870,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2209,(R Z6074 u108 108),Z2209,Z2209⟩,⟨(R Z2970 u60 60),Z7511,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 Z3305 126),Z7758,(R u65 Z116 65)⟩,⟨(R Z984 u84 84),Z4143,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1749,Z5096,Z1749,Z1749⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6466 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z293,Z3530,Z293,Z293⟩,⟨Z1172,Z4518,Z1172,Z1172⟩,⟨(R Z1869 u108 108),Z5527,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨(R u93 Z1293 93),Z4746,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2062 103),Z5746,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2844,(R Z7220 u108 108),Z2844,Z2844⟩⟩,⟨⟨(R u92 Z599 92),Z3976,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1493 93),Z4914,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,Z6138,Z2253,Z2253⟩,⟨(R u124 Z3026 124),Z7537,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u92 Z3093 92) 124),Z7565,(R u65 Z24 65)⟩,⟨(R u16 (R u15 Z779 15) 16),Z4024,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1554 29),Z4975,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z6239,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z176,Z3351,Z176,Z176⟩,⟨(R u29 Z1051 29),Z4176,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z5148,Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z6578,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z3579,Z353,Z353⟩,⟨Z1201,Z4587,Z1201,Z1201⟩,⟨Z1950,Z5604,Z1950,Z1950⟩,⟨(R Z2731 u125 125),Z6953,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z500,Z3767,Z500,Z500⟩,⟨Z1360,Z4809,Z1360,Z1360⟩,⟨Z2139,Z5865,Z2139,Z2139⟩,⟨Z2870,Z7320,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3242,Z7643,(R u1 Z41 1)⟩,⟨(R u16 Z795 16),Z4066,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1604 u79 79),Z5006,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2360 109),Z6355,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3413,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1118,Z4354,Z1118,Z1118⟩,⟨Z1828,Z5427,Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z6662,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z369,Z3637,Z369,Z369⟩,⟨Z1217,Z4658,Z1217,Z1217⟩,⟨(R u103 Z2011 103),Z5662,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2777 126),(R Z7088 u108 108),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u15 Z529 15),Z3827,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u92 Z1396 92),Z4845,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R Z2183 u108 108),Z6018,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2891,Z7496,Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3293 126),Z7681,Z88⟩,⟨(R Z930 u84 84),Z4096,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5038,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z6414,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z276,Z3488,Z276,Z276⟩,⟨Z1144,Z4452,Z1144,Z1144⟩,⟨Z1848,Z5475,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z6805,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3679,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1249 u84 84),Z4718,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2047,Z5719,Z2047,Z2047⟩,⟨Z2822,Z7202,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z566 16),Z3868,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1473 29),Z4890,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z6090,Z2235,Z2235⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7525,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3310,(R Z7776 u108 108),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),Z4150,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1756,Z5110,Z1756,Z1756⟩,⟨(R (R Z2487 u80 80) u108 108),Z6482,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z297,Z3536,Z297,Z297⟩,⟨Z1180,Z4531,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5537,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u20 Z2641 20),(R Z6856 u108 108),(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨Z471,Z3729,Z471,Z471⟩,⟨Z1316,Z4754,Z1316,Z1316⟩,⟨(R u103 Z2066 103),Z5757,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2848,Z7235,Z2848,Z2848⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3991,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z4920,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2263 u60 60),Z6154,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3031 124),Z7542,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33782 ok33782)
