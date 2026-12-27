import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939749420) (lf 57349) (lf 57349)) (node (lf 1908903) (lf 8855446061760190873654) (lf 1908903) (lf 1908903)) (node (lf 16040648847) (lf 972886377069412422) (lf 16040648847) (lf 16040648847)) (lf 16175194345)) (node (node (lf 9740205143287027277830) (lf 123156242071648) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 31339638464533) (lf 16107143280) (lf 31339638464533) (lf 31339638464533)) (lf 53332287332425) (lf 3482023)) (node (node (lf 10134659219) (lf 8264925057125391384604) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 8707836055084459556872) (lf 8389140541) (lf 8389140541)) (lf 15101321375) (lf 3293509)) (node (node (lf 119307280507029) (lf 8265060173910305767468) (lf 119307280507029) (lf 119307280507029)) (node (lf 1646665) (lf 891795194960723990) (lf 1646665) (lf 1646665)) (lf 16577847527) (lf 1080971122617221136))) (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059428) (lf 117660629778496) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 5839167571) (lf 134705476960436)) (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 138001057972280) (lf 31339772698647) (lf 31339772698647)) (lf 1008925627905540248) (lf 3391773)) (node (node (lf 99516339658901) (lf 963856090486456348) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592287) (lf 129751768203276) (lf 4362592287) (lf 4362592287)) (lf 843877) (lf 3473749)) (node (node (lf 1269907) (lf 1144008871808827436) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 13153992772) (lf 57729259970569) (lf 57729259970569)) (lf 16175145161) (lf 954846689523949592))) (node (node (node (lf 10000375941) (lf 1080973874818842696) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 9371954905720602493000) (lf 131403384971407) (lf 131403384971407)) (lf 134704738771141) (lf 1040507)) (node (node (lf 7527046280383705464964) (lf 9664692240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772813337) (lf 675614716265152520) (lf 31339772813337) (lf 31339772813337)) (lf 1827027) (lf 3326245)) (node (node (lf 47832447000599) (lf 98966650126366) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 135249460641806) (lf 1581121) (lf 1581121)) (lf 1925283) (lf 3162467)) (node (node (lf 10551960982613777399822) (lf 117659421818926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044945627757707400) (lf 16509747280) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057823949) (lf 918820090991370268))) (node (node (node (lf 9597689991) (lf 1144026463994478659) (lf 9597689991) (lf 9597689991)) (node (lf 1974417) (lf 123159530176596) (lf 1974417) (lf 1974417)) (lf 119311441748167) (lf 8523849793)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (node (lf 499755) (lf 828737103596027912) (lf 499755) (lf 499755)) (lf 6241755165) (lf 3408183)) (node (node (lf 7896026202252887867526) (lf 1008893186271871006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125907840344261) (lf 1098959680724140052) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445) (lf 3187075)) (node (node (lf 10773348927598900822020) (lf 954862085371232308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344237589254090412032012) (lf 8560181064089500958776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114734831) (lf 900806791725080606)))) (node (node (node (node (lf 1106053) (lf 11678277678) (lf 1106053) (lf 1106053)) (node (lf 1908901) (lf 131953610063926) (lf 1908901) (lf 1908901)) (node (lf 130856783528078) (lf 1062968266563715152) (lf 130856783528078) (lf 130856783528078)) (lf 16443662547)) (node (node (lf 110511187370119) (lf 131949717749827) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987297813) (lf 1130533257969762312) (lf 64324987297813) (lf 64324987297813)) (lf 12691760790363645214744) (lf 3293449)) (node (node (lf 29139004465171) (lf 98966515908636) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 8781713103371979554824) (lf 4094009373) (lf 4094009373)) (lf 2089183) (lf 3293511)) (node (node (lf 119309428007061) (lf 117659287601196) (lf 119309428007061) (lf 119309428007061)) (node (lf 40136939708425) (lf 8707908120375079010326) (lf 40136939708425) (lf 40136939708425)) (lf 16577781927) (lf 89619862355984))) (node (node (node (lf 872488965) (lf 1008911880586788928) (lf 872488965) (lf 872488965)) (node (lf 11611185293) (lf 1008911877969543232) (lf 11611185293) (lf 11611185293)) (lf 14430134419) (lf 13798732086116386258998)) (node (node (lf 42334217805837) (lf 95667175669776) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 76974940848136) (lf 65424633159703) (lf 65424633159703)) (lf 1007709) (lf 3522845)) (node (node (lf 117110136316053) (lf 1008892086760243228) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341879) (lf 828739302619283468) (lf 8523341879) (lf 8523341879)) (lf 106994141370981130044981282) (lf 3424599)) (node (node (lf 10478164980977407000588) (lf 7822239238048180518958) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745161) (lf 135253084520516) (lf 57730333745161) (lf 57730333745161)) (lf 15906726059) (lf 83571205759000))) (node (node (node (lf 13221666949) (lf 109959484866627) (lf 13221666949) (lf 13221666949)) (node (lf 1974447) (lf 13422788680) (lf 1974447) (lf 1974447)) (lf 8117540287063797563540) (lf 2056435)) (node (node (lf 1171471) (lf 7084252369413516525592) (lf 1171471) (lf 1171471)) (node (lf 106115288719541) (lf 101164197019656) (lf 106115288719541) (lf 106115288719541)) (lf 1728715) (lf 3260711)) (node (node (lf 100615582834835) (lf 819742001921966110) (lf 100615582834835) (lf 100615582834835)) (node (lf 565315) (lf 101165002326036) (lf 565315) (lf 565315)) (lf 1876069) (lf 3309929)) (node (node (lf 8191210140077751713934) (lf 1008901982364893230) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772262603) (lf 135255500439656) (lf 15772262603) (lf 15772262603)) (lf 1080994218402152620) (lf 954870333855924252))) (node (node (node (lf 11208351879) (lf 116556554731587) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (lf 135804250415255) (lf 8389533793)) (node (node (lf 44531361882121) (lf 9371954879332323426328) (lf 44531361882121) (lf 44531361882121)) (node (lf 417835) (lf 7969876220142187741192) (lf 417835) (lf 417835)) (lf 15101304989) (lf 3277113)) (node (node (lf 13745439023113) (lf 139648580960286) (lf 13745439023113) (lf 13745439023113)) (node (lf 7822338331541218279556) (lf 107762206408726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547813) (lf 3441021)) (node (node (lf 125906229436549) (lf 131953475846196) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886871693) (lf 1098979471933440056) (lf 130305886871693) (lf 130305886871693)) (lf 17114718439) (lf 1080950779504255006)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 1044936279761125512) (lf 8265042170506912530496) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62127843418185) (lf 1099008059235991632) (lf 62127843418185) (lf 62127843418185)) (lf 68727329169461)) (node (node (lf 10268844169) (lf 1597564) (lf 10268844169) (lf 10268844169)) (node (lf 6936804533563976614036) (lf 1269840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622509769) (lf 3457297)) (node (node (lf 46732801187861) (lf 8265006121918684200988) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 9002677717688710758412) (lf 12953559213) (lf 12953559213)) (lf 6510288977) (lf 3457353)) (node (node (lf 972878684850667668) (lf 123156845821996) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57730333745223) (lf 11140726822) (lf 57730333745223) (lf 57730333745223)) (lf 1621357445551800420) (lf 878287699444989976))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 12885917760) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 140204310323415)) (node (node (lf 112711552835723) (lf 109960827043856) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 8707502788712033533960) (lf 135801968320663) (lf 135801968320663)) (lf 680011) (lf 3473695)) (node (node (lf 7822122132367603810436) (lf 10469998620) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575607) (lf 972854491232206860) (lf 12953575607) (lf 12953575607)) (lf 1876163) (lf 3391835)) (node (node (lf 846763051944411276) (lf 8265006131814288850990) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 110514274869385) (lf 129755660517446) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930637) (lf 774708756574732316))) (node (node (node (lf 1543577607) (lf 1080976068271767619) (lf 1543577607) (lf 1543577607)) (node (lf 1581229) (lf 116561923440716) (lf 1581229) (lf 1581229)) (lf 48934106488855) (lf 2089087)) (node (node (lf 25840603750411) (lf 7084360455804573614104) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639129) (lf 118756383326216) (lf 12416639129) (lf 12416639129)) (lf 6510321749) (lf 3391789)) (node (node (lf 118207768879239) (lf 109961766567966) (lf 118207768879239) (lf 118207768879239)) (node (lf 1614019) (lf 127553281785876) (lf 1614019) (lf 1614019)) (lf 7047258149) (lf 3285391)) (node (node (lf 1351843) (lf 139649654702126) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 135256305746036) (lf 44535388921925) (lf 44535388921925)) (lf 1080994217999302828) (lf 1080971123422527516))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 14362312790) (lf 16308936883) (lf 16308936883)) (lf 9076798001593970114710) (lf 1729451534465105984)) (node (node (lf 1225023080250834952) (lf 10201563160) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564851) (lf 891787498379329544) (lf 1564851) (lf 1564851)) (lf 6510338135) (lf 3473723)) (node (node (lf 31337759285257) (lf 100067101294636) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 127553416003606) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 8265006136212335362102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464516) (lf 9002902928456405270596) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856946257) (lf 86869740642334)))) (node (node (node (node (lf 1597575) (lf 900819985864613942) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 112163071557696) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418129) (lf 8781713156148537688168) (lf 62127843418129) (lf 62127843418129)) (lf 13724936101521842143284)) (node (node (lf 11476770955) (lf 139646433460291) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 16510050422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622493337) (lf 3277079)) (node (node (lf 117108257235091) (lf 8265060165114212745244) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992669) (lf 101164465455116) (lf 12684992669) (lf 12684992669)) (lf 123709958095064) (lf 3457357)) (node (node (lf 253979) (lf 1080958476891324460) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 118759604551736) (lf 57729796874309) (lf 57729796874309)) (lf 1621357445551784008) (lf 819738699561877528))) (node (node (node (lf 4630814725) (lf 107215269625920) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 8855401035659521736776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 119311307530437) (lf 1144050111280234678)) (node (node (lf 112710479093893) (lf 123154966773776) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 82472499068936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810643) (lf 3195173)) (node (node (lf 7822230220957885309060) (lf 7895990176750040891422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17114325175) (lf 8560262104693537964044) (lf 17114325175) (lf 17114325175)) (lf 1892547) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 109962840309806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668906181) (lf 15570108496) (lf 128107668906181) (lf 128107668906181)) (lf 68726792233005) (lf 864776894858919964))) (node (node (node (lf 4764852231) (lf 13691805772) (lf 4764852231) (lf 4764852231)) (node (lf 16174817453) (lf 131955086458956) (lf 16174817453) (lf 16174817453)) (lf 103367511432038939215151126) (lf 1148555359906676926)) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953526425) (lf 135249057988616) (lf 12953526425) (lf 12953526425)) (lf 6241820749) (lf 3408175)) (node (node (lf 118209782210711) (lf 8855401012569777553438) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 828743700665794580) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 3309941)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1098969576328790054) (lf 44535388872717) (lf 44535388872717)) (lf 69826438291503) (lf 1144000075715338268))) (node (node (node (lf 9739988966106397196292) (lf 1080987068958376032) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638579237) (lf 9372026976508780085344) (lf 31339638579237) (lf 31339638579237)) (lf 48934106603545) (lf 3293443)) (node (node (lf 9731940489) (lf 86871887822876) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150015983770) (lf 1044909887320621064) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8523603999) (lf 3408193)) (node (node (lf 10330573011789929414664) (lf 105564659515436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15503794375) (lf 828744800177422358) (lf 15503794375) (lf 15503794375)) (lf 6912794663) (lf 819734301515366416)) (node (node (lf 12416508069) (lf 109963377180726) (lf 12416508069) (lf 12416508069)) (node (lf 16040681671) (lf 1098986069003206724) (lf 16040681671) (lf 16040681671)) (lf 7584194641) (lf 918841537910636588))))) (node (node (node (node (node (lf 286727) (lf 94566322036780) (lf 286727) (lf 286727)) (node (lf 15637880999) (lf 123157516910646) (lf 15637880999) (lf 15637880999)) (node (lf 130856783528134) (lf 1062958370958999622) (lf 130856783528134) (lf 130856783528134)) (lf 16175177961)) (node (node (lf 9740205143287027277828) (lf 16107462768) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64325255864357) (lf 139654083887216) (lf 64325255864357) (lf 64325255864357)) (lf 53332287332377) (lf 3514795)) (node (node (lf 12013723795) (lf 95667980976156) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 9002983960264349253640) (lf 4094074925) (lf 4094074925)) (lf 1827031) (lf 3162439)) (node (node (lf 119307280507017) (lf 112161729380396) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535120453701) (lf 1044917583902015510) (lf 44535120453701) (lf 44535120453701)) (lf 16040911047) (lf 10939924496))) (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059404) (lf 963875881695756352) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 14430150867) (lf 2023543)) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 1130533261996294212) (lf 65424767508519) (lf 65424767508519)) (lf 778333) (lf 3440925)) (node (node (lf 117108525703317) (lf 9371909845535072895004) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (lf 942181) (lf 3539285)) (node (node (lf 1269899) (lf 8264952088618760306734) (lf 1269899) (lf 1269899)) (node (lf 57730333810761) (lf 118760409858116) (lf 57730333810761) (lf 57730333810761)) (lf 1080992019110461640) (lf 1080971123154092056))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (node (lf 12953444525) (lf 131954818023496) (lf 12953444525) (lf 12953444525)) (lf 119311307415701) (lf 1007731)) (node (node (lf 7527046286980976582794) (lf 139647641436176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737953558553) (lf 8559964864919107715080) (lf 35737953558553) (lf 35737953558553)) (lf 1827019) (lf 3162407)) (node (node (lf 47832447049751) (lf 7527091324072197799966) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702584) (lf 828740402130911246) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990851) (lf 3309923)) (node (node (lf 999886538786652302) (lf 963865986091106350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1044953874296258696) (lf 127557845188696) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057627309) (lf 918841536836894748))) (node (node (node (lf 10134560903) (lf 1080980471888609364) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 1008922873085821012) (lf 16174817425) (lf 16174817425)) (lf 122610110881991) (lf 8523751521)) (node (node (lf 9346855575561) (lf 8855446045267516456984) (lf 9346855575561) (lf 9346855575561)) (node (lf 1007677) (lf 8560117987306438590472) (lf 1007677) (lf 1007677)) (lf 8389369885) (lf 3424567)) (node (node (lf 7896026205551489900678) (lf 9371954882630858309662) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125908377215173) (lf 9002983966861419020308) (lf 125908377215173) (lf 125908377215173)) (lf 16443613413) (lf 3219847)) (node (node (lf 12148121765) (lf 117659824472116) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947084) (lf 972878680488017976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203907735727) (lf 918821190502998046)))) (node (node (node (node (lf 1138821) (lf 900818886352986164) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 12214829110) (lf 1515657) (lf 1515657)) (node (lf 130856783495310) (lf 1098997064119550032) (lf 130856783495310) (lf 130856783495310)) (lf 16577880275)) (node (node (lf 13490004103) (lf 131954482577520) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 9933119508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123709622509781) (lf 3326217)) (node (node (lf 29139004497941) (lf 810733703155580956) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 9003074032256896827400) (lf 8389107757) (lf 8389107757)) (lf 1826975) (lf 3375433)) (node (node (lf 119309428007049) (lf 963864886579478572) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933703852103) (lf 108862657576996) (lf 48933703852103) (lf 48933703852103)) (lf 15503777959) (lf 1143993478645571600))) (node (node (node (lf 1409359877) (lf 1008911876090257472) (lf 1409359877) (lf 1409359877)) (node (lf 15906218149) (lf 9371954901322555981888) (lf 15906218149) (lf 15906218149)) (lf 8929188018558074372242) (lf 13798732086115580952630)) (node (node (lf 86321394720907) (lf 98965710602256) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855638) (lf 630578719991365640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778323) (lf 3359007)) (node (node (lf 117108525670533) (lf 9371954881531346681884) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243487) (lf 882782498147827724) (lf 4228243487) (lf 4228243487)) (lf 1892581) (lf 3539287)) (node (node (lf 10478164998020038606868) (lf 8264961095818015064110) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135164195684672269221896) (lf 13288210502) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943787) (lf 1143997876692082712))) (node (node (node (lf 13221798021) (lf 1144024264971190339) (lf 13221798021) (lf 13221798021)) (node (lf 12953444497) (lf 139651399532616) (lf 12953444497) (lf 12953444497)) (lf 9003002018649834406036) (lf 2056427)) (node (node (lf 25839664226315) (lf 85772107743256) (lf 25839664226315) (lf 25839664226315)) (node (lf 12416639157) (lf 107761266884616) (lf 12416639157) (lf 12416639157)) (lf 1663131) (lf 3309863)) (node (node (lf 118207768879251) (lf 7896071241543333707806) (lf 118207768879251) (lf 118207768879251)) (node (lf 581699) (lf 108861583835156) (lf 581699) (lf 581699)) (lf 7315726437) (lf 3342697)) (node (node (lf 303139) (lf 9371954891426951331886) (lf 303139) (lf 303139)) (node (lf 1925323) (lf 134156257230956) (lf 1925323) (lf 1925323)) (lf 8855504637150434525356) (lf 963856087936163868))) (node (node (node (lf 13355835527) (lf 1144030862041055299) (lf 13355835527) (lf 13355835527)) (node (lf 7717969971) (lf 8855446079352376918102) (lf 7717969971) (lf 7717969971)) (lf 135804116066455) (lf 8389533761)) (node (node (lf 1224988445433233416) (lf 131951596797976) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558540946620442) (lf 8560172030501967134728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 14832804045) (lf 3359035)) (node (node (lf 31337759301653) (lf 7895990184446622285868) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412634141899923931268) (lf 108861718052886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369543845) (lf 3473789)) (node (node (lf 8412526040113556504708) (lf 12080611380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306960629957) (lf 1107986671322398776) (lf 130306960629957) (lf 130306960629957)) (lf 17114718383) (lf 1080971123556745246)))) (node (node (node (node (lf 1138823) (lf 12080144436) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 109964048269376) (lf 3154485291) (lf 3154485291)) (node (lf 44535388905489) (lf 1108019656671526992) (lf 44535388905489) (lf 44535388905489)) (lf 13724936101522781798452)) (node (node (lf 13490135177) (lf 17046986878) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759972) (lf 15570526312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622509721) (lf 3358995)) (node (node (lf 83418980840614172431630340) (lf 105563585773596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559197) (lf 82472767504396) (lf 12953559197) (lf 12953559197)) (lf 12986944728738600517712) (lf 3375437)) (node (node (lf 972878684850667656) (lf 1008900882853265452) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933166964745) (lf 135251071254566) (lf 48933166964745) (lf 48933166964745)) (lf 13282160193960349040712) (lf 711652308504789016))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 139650862661696) (lf 61026049777679) (lf 61026049777679)) (lf 102762974726248130400632900) (lf 140204310192311)) (node (node (lf 86321394720901) (lf 112159850332176) (lf 86321394720901) (lf 86321394720901)) (node (lf 7010591510958326464662) (lf 81372987424776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1007699) (lf 3490079)) (node (node (lf 7822230220957885309074) (lf 139648446742556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953575583) (lf 1044912086343876620) (lf 12953575583) (lf 12953575583)) (lf 1876131) (lf 3440987)) (node (node (lf 990878240020267148) (lf 105564793733166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107668906183) (lf 134153707094086) (lf 128107668906183) (lf 128107668906183)) (lf 68727060930605) (lf 774704902311346204))) (node (node (node (lf 2617319431) (lf 1080976073842098252) (lf 2617319431) (lf 2617319431)) (node (lf 1417361) (lf 117661435084876) (lf 1417361) (lf 1417361)) (lf 65426780905495) (lf 1148555360443678942)) (node (node (lf 25840603750407) (lf 100065759117336) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953526453) (lf 127552476479496) (lf 12953526453) (lf 12953526453)) (lf 6510321741) (lf 3457325)) (node (node (lf 118209782161559) (lf 7896125284738862252062) (lf 118209782161559) (lf 118209782161559)) (node (lf 1630403) (lf 129752305074196) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 3342703)) (node (node (lf 1368227) (lf 8264961099116549947444) (lf 1368227) (lf 1368227)) (node (lf 44535388921869) (lf 8707908128071660404772) (lf 44535388921869) (lf 44535388921869)) (lf 1957999) (lf 10940022812))) (node (node (node (lf 1122313) (lf 117656066375747) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (lf 1777753) (lf 3187075)) (node (node (lf 79724190736521) (lf 139648178307096) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564843) (lf 7969885227341442498568) (lf 1564843) (lf 1564843)) (lf 6510338079) (lf 3506491)) (node (node (lf 48929945329673) (lf 7527136367765052981292) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736542807803314182) (lf 129752439291926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449927751) (lf 3244417)) (node (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 972885277557784644) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856913489) (lf 1144003926154002462)))) (node (node (node (node (lf 1204363) (lf 918834384642531382) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 918839885421969472) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 9003074085033454960744) (lf 53331750363153) (lf 53331750363153)) (lf 134706416615636)) (node (node (lf 13624254603) (lf 5756068777307456864272) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 16509788278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709622395033) (lf 3408153)) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 107761535320076) (lf 1564735) (lf 1564735)) (lf 15101313244) (lf 3375445)) (node (node (lf 221203) (lf 9372026947921477763116) (lf 221203) (lf 221203)) (node (lf 44535120437257) (lf 134152767569976) (lf 44535120437257) (lf 44535120437257)) (lf 15638257865) (lf 900803493190197272))) (node (node (node (lf 9463472261) (lf 918844280247222339) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 117661166649416) (lf 11745452175) (lf 11745452175)) (lf 119311307530389) (lf 1112522164304265398)) (node (node (lf 112711552966797) (lf 131951059927056) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 6124994647185017716744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810635) (lf 3227941)) (node (node (lf 1237015) (lf 8264925058224903012382) (lf 1237015) (lf 1237015)) (node (lf 12819226783) (lf 81373390077966) (lf 12819226783) (lf 12819226783)) (lf 1892515) (lf 3375457)) (node (node (lf 10551816850382935736334) (lf 8265060175009817395246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 119310502109321) (lf 15838576720) (lf 119310502109321) (lf 119310502109321)) (lf 110016382146554406048989228) (lf 900805692213452828))) (node (node (node (lf 2617434119) (lf 112161125793868) (lf 2617434119) (lf 2617434119)) (node (lf 16174653585) (lf 13691224140) (lf 16174653585) (lf 16174653585)) (lf 103367511405016791359471638) (lf 9408965512754617893054)) (node (node (lf 10671497359) (lf 109961363914776) (lf 10671497359) (lf 10671497359)) (node (lf 864792845495992472) (lf 8707601867903835865096) (lf 864792845495992472) (lf 864792845495992472)) (lf 8389369941) (lf 3457327)) (node (node (lf 6715326495144419672198) (lf 117658348077086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681079912863791333380) (lf 7305793440084505690132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906709733) (lf 3252619)) (node (node (lf 29140078338053) (lf 105565196386356) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162573) (lf 8707908129171172032550) (lf 59928820162573) (lf 59928820162573)) (lf 13503584177088541573222) (lf 783715955963707422))) (node (node (node (lf 79791760533807327459983364) (lf 15033720928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339638579221) (lf 15033401440) (lf 31339638579221) (lf 31339638579221)) (lf 53332287348809) (lf 3318163)) (node (node (lf 79724123619464) (lf 7895981168451274506268) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362575925) (lf 1062924286098538504) (lf 4362575925) (lf 4362575925)) (lf 15101321431) (lf 3506497)) (node (node (lf 10330573028832560988180) (lf 109962706092076) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15503909063) (lf 7305793441184017317910) (lf 15503909063) (lf 15503909063)) (lf 16040927463) (lf 918813493921603600)) (node (node (lf 11208532105) (lf 7896125297933001785398) (lf 11208532105) (lf 11208532105)) (node (lf 13624729743) (lf 8560262135479863541828) (lf 13624729743) (lf 13624729743)) (lf 7584161873) (lf 954857684640227372))))) (node (node (node (node (node (lf 548871) (lf 107213927448620) (lf 548871) (lf 548871)) (node (lf 1515685) (lf 1008906380411404342) (lf 1515685) (lf 1515685)) (node (lf 122059348295822) (lf 1098987168514834502) (lf 122059348295822) (lf 122059348295822)) (lf 132507124990184)) (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325255864341) (lf 17046683772) (lf 64325255864341) (lf 64325255864341)) (lf 48933972287513) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 7084360458003596869660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 8707908112678497615880) (lf 4094074909) (lf 4094074909)) (lf 17114587351) (lf 3211591)) (node (node (lf 119309428007063) (lf 8855392013067104190508) (lf 119309428007063) (lf 119309428007063)) (node (lf 48933166964805) (lf 1062931982679932950) (lf 48933166964805) (lf 48933166964805)) (lf 16040911015) (lf 9664225296))) (node (node (node (lf 7158066364012550996100) (lf 100063880175670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 8855446067257749012544) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 16309199059) (lf 69826975260759)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 1107993268392067099) (lf 65424767508503) (lf 65424767508503)) (lf 761939) (lf 3473693)) (node (node (lf 99516071190661) (lf 8855446047466539712540) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309039) (lf 134149814779916) (lf 4228309039) (lf 4228309039)) (lf 942183) (lf 3359063)) (node (node (lf 1286173) (lf 98967723868206) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 127556503011396) (lf 48933703852041) (lf 48933703852041)) (lf 7449976939) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (node (lf 1581231) (lf 1080973870054113352) (lf 1581231) (lf 1581231)) (lf 134704470204565) (lf 1007723)) (node (node (lf 7527046286980775231620) (lf 1143993478646038544) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953542169) (lf 8781325793804024987656) (lf 35737953542169) (lf 35737953542169)) (lf 2056415) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 8264961087021922041886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 8707908115977032499214) (lf 12953575609) (lf 12953575609)) (lf 1990819) (lf 3178857)) (node (node (lf 999903581552459926) (lf 8855446057362144362542) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044953874296242312) (lf 134154915053656) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 130307497500845) (lf 954852741669879836))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475363537040) (lf 131955623329876) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 135804250415303) (lf 8523751489)) (node (node (lf 44531361898509) (lf 123155503644696) (lf 44531361898509) (lf 44531361898509)) (node (lf 516139) (lf 7305793433487435923464) (lf 516139) (lf 516139)) (lf 15101305045) (lf 3178809)) (node (node (lf 7896026205551422750854) (lf 131951999451166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289221) (lf 8707908119275567382548) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933) (lf 3391869)) (node (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 130305886871749) (lf 1044936275599687736) (lf 130305886871749) (lf 130305886871749)) (lf 16175194287) (lf 954849988058832926)))) (node (node (node (node (lf 1204357) (lf 954862087988478004) (lf 1204357) (lf 1204357)) (node (lf 1908921) (lf 139650191573046) (lf 1908921) (lf 1908921)) (node (lf 1071978770662473870) (lf 1062977062656868432) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577880243)) (node (node (lf 110510650499205) (lf 1335420) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716973625493) (lf 10403102742) (lf 101716973625493) (lf 101716973625493)) (lf 119311441764553) (lf 3375377)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 78074720927756) (lf 8389107741) (lf 8389107741)) (lf 17114587295) (lf 3408201)) (node (node (lf 828746454143238280) (lf 9371909854331165917228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729796874311) (lf 11006509092) (lf 57729796874311) (lf 57729796874311)) (lf 1908841) (lf 734172511369134104))) (node (node (node (lf 2483101701) (lf 1080969474624847936) (lf 2483101701) (lf 2483101701)) (node (lf 15906218125) (lf 131954281152576) (lf 15906218125) (lf 15906218125)) (lf 1744981) (lf 140204310421719)) (node (node (lf 112709673787531) (lf 100065222246416) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107859607) (lf 5534662808028219293704) (lf 101717107859607) (lf 101717107859607)) (lf 778315) (lf 3408159)) (node (node (lf 117110136348821) (lf 131951865233436) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341871) (lf 7969876222341210996748) (lf 8523341871) (lf 8523341871)) (lf 1925349) (lf 3178841)) (node (node (lf 10478164998020038606860) (lf 100067235512366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 119310502125765) (lf 118760544075846) (lf 119310502125765) (lf 119310502125765)) (lf 9224444023324234301610) (lf 711654507528044572))) (node (node (node (lf 1105927) (lf 954875276826345539) (lf 1105927) (lf 1105927)) (node (lf 16174817455) (lf 1144024264971616328) (lf 16174817455) (lf 16174817455)) (lf 9003002017000365523092) (lf 8389566573)) (node (node (lf 25839664226311) (lf 94568200896536) (lf 25839664226311) (lf 25839664226311)) (node (lf 12953526455) (lf 108860778528776) (lf 12953526455) (lf 12953526455)) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 100615985504407) (lf 8265006123018195828766) (lf 100615985504407) (lf 100615985504407)) (node (lf 614467) (lf 9932767252) (lf 614467) (lf 614467)) (lf 7852597349) (lf 3244397)) (node (node (lf 319523) (lf 131953073193006) (lf 319523) (lf 319523)) (node (lf 1663115) (lf 135255768875116) (lf 1663115) (lf 1663115)) (lf 1080994218401956012) (lf 963877533110681628))) (node (node (node (lf 11208417415) (lf 1080981565829988419) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (lf 9076798002144061571270) (lf 8389402689)) (node (node (lf 1225023080250851340) (lf 1080947481775046680) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564861) (lf 8707745983091911983112) (lf 1564861) (lf 1564861)) (lf 14832803997) (lf 3391803)) (node (node (lf 31337759301641) (lf 8264925065921484406828) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670170696942895236) (lf 10066984982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944167) (lf 3506557)) (node (node (lf 56628540203047) (lf 139650057355316) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793800333) (lf 891820483728162884) (lf 121509793800333) (lf 121509793800333)) (lf 9372026984762366017710) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 98964368547892) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8265060184905422045248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 8707908156658962727000) (lf 62128917192781) (lf 62128917192781)) (lf 13724936101522781667380)) (node (node (lf 7379382255801213173892) (lf 17046683715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9002857885867424759956) (lf 15838961772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441666201) (lf 3277077)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058221) (lf 90169349013516) (lf 12685058221) (lf 12685058221)) (lf 123709958095064) (lf 3391821)) (node (node (lf 972878684850651272) (lf 9371954890327439704108) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259986953) (lf 108863999754296) (lf 57729259986953) (lf 57729259986953)) (lf 1621353597059760200) (lf 810737553325326360))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 112163608428616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 102762089264516544363790356) (lf 1144050111280365782)) (node (node (lf 112709673787525) (lf 116557896908816) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651925158) (lf 666607517010395144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 104576584825608356753915930) (lf 3522847)) (node (node (lf 7822230218758660702340) (lf 8264916051025648255006) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114341567) (lf 1062926485121794060) (lf 17114341567) (lf 17114341567)) (lf 1925351) (lf 3473755)) (node (node (lf 990895282651873428) (lf 9371810776238875213870) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119310502125705) (lf 135253218738246) (lf 119310502125705) (lf 119310502125705)) (lf 62129722466349) (lf 810737553593761820))) (node (node (node (lf 4764803079) (lf 13691543628) (lf 4764803079) (lf 4764803079)) (node (lf 1974445) (lf 123158993305676) (lf 1974445) (lf 1974445)) (lf 103367511432038939215151174) (lf 1148555360443678910)) (node (node (lf 9731956875) (lf 7822284261949826400280) (lf 9731956875) (lf 9731956875)) (node (lf 106115288703129) (lf 129751499767816) (lf 106115288703129) (lf 106115288703129)) (lf 8389402717) (lf 3506477)) (node (node (lf 118208171532435) (lf 8265060166213724373022) (lf 118208171532435) (lf 118208171532435)) (node (lf 1663171) (lf 134150351650836) (lf 1663171) (lf 1663171)) (lf 7852564549) (lf 3482023)) (node (node (lf 1400995) (lf 7822284277342989189172) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 828753596270444582) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574767) (lf 10469531676))) (node (node (node (lf 40133315338247) (lf 1144031961552699459) (lf 40133315338247) (lf 40133315338247)) (node (lf 8929043885775664726162) (lf 131956428636256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287348821) (lf 3195139)) (node (node (lf 9731956877) (lf 1143997876692549656) (lf 9731956877) (lf 9731956877)) (node (lf 1564827) (lf 9002902895471056437256) (lf 1564827) (lf 1564827)) (lf 8523604055) (lf 3350935)) (node (node (lf 48932092846101) (lf 8265006130714777223212) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 130851950936086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449927719) (lf 702640711203520528)) (node (node (lf 8486322024707295297670) (lf 864791192335286326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 1044942872669454404) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584194665) (lf 1144001175226966046)))) (node (node (node (node (lf 1335435) (lf 954863182198366262) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 8265096213702441074752) (lf 59926403915789) (lf 59926403915789)) (lf 62127843385361) (lf 134706416615604)) (node (node (lf 11476787339) (lf 6346364587667236257808) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 16846340214) (lf 1499191) (lf 1499191)) (lf 1008925627905638552) (lf 3424537)) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592311) (lf 9395896332) (lf 4362592311) (lf 4362592311)) (lf 15101313240) (lf 3391829)) (node (node (lf 1286299) (lf 11543740460) (lf 1286299) (lf 1286299)) (node (lf 57730333745221) (lf 135252279214136) (lf 57730333745221) (lf 57730333745221)) (lf 16175145189) (lf 918817891968114712))) (node (node (node (lf 10000343173) (lf 954873077803057219) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 123158724870216) (lf 11745419407) (lf 11745419407)) (lf 121510599237829) (lf 1144050110474928310)) (node (node (lf 6346382602072256233604) (lf 1080943083728535568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515577) (lf 7231799291609604079624) (lf 1515577) (lf 1515577)) (lf 2056413) (lf 3260709)) (node (node (lf 30238650343447) (lf 95668115193886) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 101164599672846) (lf 17114325167) (lf 17114325167)) (lf 1990891) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 116559910174766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044953874296258756) (lf 15972810832) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057873101) (lf 900827138327379996))) (node (node (node (lf 4764917767) (lf 112158508154947) (lf 4764917767) (lf 4764917767)) (node (lf 1581201) (lf 139651667968076) (lf 1581201) (lf 1581201)) (lf 103367511432038939215052822) (lf 8523849841)) (node (node (lf 11745353871) (lf 112160387203096) (lf 11745353871) (lf 11745353871)) (node (lf 516157) (lf 8707610875103090622472) (lf 516157) (lf 516157)) (lf 6241820701) (lf 3506479)) (node (node (lf 7895918115861830975622) (lf 8855446048566051340318) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681115941660810297348) (lf 882786896194338836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443580645) (lf 3342711)) (node (node (lf 55528894341157) (lf 109963242962996) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551661581) (lf 882806687403638840) (lf 59928551661581) (lf 59928551661581)) (lf 13503584176538450182190) (lf 810734798842003486))) (node (node (node (lf 9740205138888510980100) (lf 15033172035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (lf 53332287348761) (lf 3350935)) (node (node (lf 1543675923) (lf 8264916049926136627228) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 1098953083654373384) (lf 4362575917) (lf 4362575917)) (lf 1843423) (lf 3547567)) (node (node (lf 10330573028832560971784) (lf 7822338316140471222316) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14430036103) (lf 882787995705966614) (lf 14430036103) (lf 14430036103)) (lf 16577798375) (lf 963849490866397200)) (node (node (lf 1515687) (lf 112162400469046) (lf 1515687) (lf 1515687)) (node (lf 16040845511) (lf 8707836088069808390212) (lf 16040845511) (lf 16040845511)) (lf 132507192107241) (lf 1080971124496269356))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 9371954895824997842998) (lf 1351817) (lf 1351817)) (node (lf 130855441318030) (lf 1044953867785797712) (lf 130855441318030) (lf 130855441318030)) (lf 16577896691)) (node (node (lf 10268778631) (lf 16107724912) (lf 10268778631) (lf 10268778631)) (node (lf 64325524299813) (lf 10402988040) (lf 64325524299813) (lf 64325524299813)) (lf 53332287234073) (lf 3211529)) (node (node (lf 1220629) (lf 8264952078723155656732) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 9003056017858387312648) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3227975)) (node (node (lf 119307280490633) (lf 116559775957036) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259987013) (lf 1098960780235767830) (lf 57729259987013) (lf 57729259987013)) (lf 16577781959) (lf 13087408144))) (node (node (node (lf 1089541) (lf 1144014369366499382) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 123158187999296) (lf 15906218155) (lf 15906218155)) (lf 14295916691) (lf 69826975031351)) (node (node (lf 42334217707533) (lf 94567664025616) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 1130533264412213352) (lf 30239992635415) (lf 30239992635415)) (lf 761931) (lf 3490077)) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309023) (lf 135249326424076) (lf 4228309023) (lf 4228309023)) (lf 843843) (lf 3408215)) (node (node (lf 10478020865789331144716) (lf 7084369475098456277038) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874249) (lf 129755526299716) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 89620399226904))) (node (node (node (lf 11074183301) (lf 109962102538312) (lf 11074183301) (lf 11074183301)) (node (lf 1433745) (lf 9372026963314640552008) (lf 1433745) (lf 1433745)) (lf 9003002018649834406084) (lf 2089211)) (node (node (lf 7527046286980976582788) (lf 6346382606463792283672) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1405154423445291032) (lf 91268592222216) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1826971) (lf 3227943)) (node (node (lf 84023517546404981246148614) (lf 100066161770526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115624304824) (lf 82473304375316) (lf 106115624304824) (lf 106115624304824)) (lf 8929278100447367282850) (lf 3211625)) (node (node (lf 999903581552459918) (lf 123156980039726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1679563) (lf 135254426697816) (lf 1679563) (lf 1679563)) (lf 1080994218402152652) (lf 954848888547205148))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 14228095060) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 8523620417)) (node (node (lf 44531361898505) (lf 1008889887736987672) (lf 44531361898505) (lf 44531361898505)) (node (lf 1007679) (lf 882780299124572168) (lf 1007679) (lf 1007679)) (lf 15101305037) (lf 3211577)) (node (node (lf 1253401) (lf 10604216350) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 101165136543766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547845) (lf 3416479)) (node (node (lf 15369412773) (lf 9371954894725486215220) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 1062950674377605176) (lf 112713566560397) (lf 112713566560397)) (lf 17114718443) (lf 963857187447791646)))) (node (node (node (node (lf 1335429) (lf 963869282075697204) (lf 1335429) (lf 1335429)) (node (lf 1908873) (lf 7896107289032050409536) (lf 1908873) (lf 1908873)) (node (lf 53331750395977) (lf 1099005860212703312) (lf 53331750395977) (lf 53331750395977)) (lf 2007157)) (node (node (lf 13490004101) (lf 1015875) (lf 13490004101) (lf 13490004101)) (node (lf 134702322458773) (lf 10067337238) (lf 134702322458773) (lf 134702322458773)) (lf 119311441764505) (lf 3408145)) (node (node (lf 46732801155093) (lf 7822284264148849655836) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559221) (lf 81373255860236) (lf 12953559221) (lf 12953559221)) (lf 1843297) (lf 3424585)) (node (node (lf 972861642219094152) (lf 8855446056262632734764) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535120453641) (lf 135250937036836) (lf 44535120453641) (lf 44535120453641)) (lf 13282160193960349040712) (lf 702645109250031640))) (node (node (node (lf 4630585349) (lf 1080971125838446656) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1080969472007602240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972254741) (lf 140204310421687)) (node (node (lf 112710479093899) (lf 105562780467216) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669463) (lf 78074452492296) (lf 135802102669463) (lf 135802102669463)) (lf 1007711) (lf 3440927)) (node (node (lf 6641530511650192507012) (lf 1080949680798302236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523341855) (lf 8560172032700990390284) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3359067)) (node (node (lf 85837127663780156267462668) (lf 9371765740242601426990) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147973) (lf 127556637229126) (lf 128106595147973) (lf 128106595147973)) (lf 1941613) (lf 878288799225069596))) (node (node (node (lf 1006706695) (lf 963882476215304259) (lf 1006706695) (lf 1006706695)) (node (lf 16174669969) (lf 8855392030659290234956) (lf 16174669969) (lf 16174669969)) (lf 1761367) (lf 114852565098911132447113276)) (node (node (lf 25840603766799) (lf 95667712540696) (lf 25840603766799) (lf 25840603766799)) (node (lf 106115288719513) (lf 9127460872) (lf 106115288719513) (lf 106115288719513)) (lf 1810525) (lf 3375405)) (node (node (lf 118208171548823) (lf 105563719991326) (lf 118208171548823) (lf 118208171548823)) (node (lf 680003) (lf 118757188632596) (lf 680003) (lf 680003)) (lf 7047258181) (lf 3244399)) (node (node (lf 417827) (lf 11677958190) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 135255903092846) (lf 1679437) (lf 1679437)) (lf 1067481769849749676) (lf 1080949679992627228))) (node (node (node (lf 13355901063) (lf 1080981571400237142) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 7584096321)) (node (node (lf 1225023080250851336) (lf 9372026936926361485336) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548467) (lf 9002893888271801679880) (lf 1548467) (lf 1548467)) (lf 14832738461) (lf 3440955)) (node (node (lf 48929945346057) (lf 98967589650476) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172895966150788) (lf 118757322850326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274567) (lf 3539325)) (node (node (lf 10846928735012479320070) (lf 7896071254737473241142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886822541) (lf 7969885260326791331908) (lf 130305886822541) (lf 130305886822541)) (lf 1974385) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 1144013269854871604) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8855355995265201438784) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 9003056061838852423768) (lf 53331750395921) (lf 53331750395921)) (lf 13724904574675183108148)) (node (node (lf 9597722763) (lf 17047249022) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 16509747227) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123709622493385) (lf 3162391)) (node (node (lf 99516071190675) (lf 7896125283639350624284) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058205) (lf 91268860657676) (lf 12685058205) (lf 12685058205)) (lf 123709958095064) (lf 3440973)) (node (node (lf 237595) (lf 131952938975276) (lf 237595) (lf 237595)) (node (lf 48933703852101) (lf 12348686392) (lf 48933703852101) (lf 48933703852101)) (lf 1621357445551800392) (lf 810731500307120152))) (node (node (node (lf 4630683653) (lf 105564056027200) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 116561655005256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 102762974726248130400632852) (lf 1144050111280365750)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 8707529810309797806088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827037) (lf 3178789)) (node (node (lf 7822230220957683957892) (lf 94568603549726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292319) (lf 1098955282677628940) (lf 12819292319) (lf 12819292319)) (lf 1990887) (lf 3539291)) (node (node (lf 990895282651873420) (lf 8265042160611307880494) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595147913) (lf 14496235600) (lf 128106595147913) (lf 128106595147913)) (lf 68726792429613) (lf 810733699330375708))) (node (node (node (lf 2617368583) (lf 13690830915) (lf 2617368583) (lf 2617368583)) (node (lf 12953428113) (lf 1008918475039309900) (lf 12953428113) (lf 12953428113)) (lf 103366625961301253300994070) (lf 1148555360443547838)) (node (node (lf 9731956871) (lf 8265006119719660945432) (lf 9731956871) (lf 9731956871)) (node (lf 12416622745) (lf 130851011411976) (lf 12416622745) (lf 12416622745)) (lf 6510321693) (lf 3359023)) (node (node (lf 118208171532423) (lf 116558836432926) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 135249863294996) (lf 1728707) (lf 1728707)) (lf 7852564517) (lf 3277173)) (node (node (lf 1466531) (lf 7896071253637961613364) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 1062940778772955174) (lf 59928820162629) (lf 59928820162629)) (lf 69826438324271) (lf 85770229014556))) (node (node (node (lf 40133852274697) (lf 1080987066810892384) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 1080987064193646688) (lf 1482805) (lf 1482805)) (lf 48934106603593) (lf 3219847)) (node (node (lf 9731956873) (lf 8264852999531353325596) (lf 9731956873) (lf 9731956873)) (node (lf 1466539) (lf 972852292208951304) (lf 1466539) (lf 1466539)) (lf 6376054815) (lf 3375425)) (node (node (lf 48932092846089) (lf 8855301941074556616748) (lf 48932092846089) (lf 48932092846089)) (node (lf 14430052551) (lf 135249997512726) (lf 14430052551) (lf 14430052551)) (lf 7986798631) (lf 878287698908119056)) (node (node (lf 1368229) (lf 9371810780636921724982) (lf 1368229) (lf 1368229)) (node (lf 8707854107422429315212) (lf 1062957271447371844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695761) (lf 918828892922937388)))) (node (node (node (node (lf 1597579) (lf 1080963973643788342) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 116561118134336) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 62128917192721) (lf 134706416484532)) (node (node (lf 13624270987) (lf 7379382255796850196496) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 101165472284728) (lf 31339772796967) (lf 31339772796967)) (lf 977398781112287384) (lf 3375389)) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592303) (lf 127552744914956) (lf 4362592303) (lf 4362592303)) (lf 15101296856) (lf 3424597)) (node (node (lf 1302683) (lf 139649520484396) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 108864805060676) (lf 48933166948361) (lf 48933166948361)) (lf 15638241481) (lf 954852741401444376))) (node (node (node (lf 13221568645) (lf 963880277192015939) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 1008916276016054344) (lf 16040452263) (lf 16040452263)) (lf 121510599237781) (lf 1024123)) (node (node (lf 7526974222789667537028) (lf 9372026932528314974224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737953558581) (lf 7305586267904576503816) (lf 35737953558581) (lf 35737953558581)) (lf 1810587) (lf 3309861)) (node (node (lf 47830836387863) (lf 8264952079822667284510) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 9530114062) (lf 17114325151) (lf 17114325151)) (lf 1925315) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 8855401021365870575662) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 972888033719779464) (lf 16375513168) (lf 972888033719779464) (lf 972888033719779464)) (lf 130307900154029) (lf 918823944650850332))) (node (node (node (lf 4765048839) (lf 112163273277516) (lf 4765048839) (lf 4765048839)) (node (lf 1974465) (lf 117661971955796) (lf 1974465) (lf 1974465)) (lf 103367511432038389123694614) (lf 8523849825)) (node (node (lf 6420178585566483398790) (lf 116558433779736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499763) (lf 7305739390291907379208) (lf 499763) (lf 499763)) (lf 8389369933) (lf 3424565)) (node (node (lf 7896026205551489900690) (lf 123155906297886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 117111747322053) (lf 891794095449096212) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3449251)) (node (node (lf 10773348923200854310916) (lf 112162266251316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947140) (lf 891813886658396216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203907735787) (lf 819741998096760862))) (node (node (node (lf 9740205143286557491204) (lf 15033983072) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412517) (lf 1144037459111149664) (lf 64324987412517) (lf 64324987412517)) (lf 48934106505241) (lf 3449251)) (node (node (lf 82814444134824463330082835) (lf 94568469331996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362575901) (lf 8560262102494514708488) (lf 4362575901) (lf 4362575901)) (lf 17114603743) (lf 3195205)) (node (node (lf 84122774184073) (lf 7896125292435443646508) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466154191170060422) (lf 8560172038198548529174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638257863) (lf 1080943082922860560)) (node (node (lf 1368201) (lf 117659958689846) (lf 1368201) (lf 1368201)) (node (lf 14966907023) (lf 9003074065242245660740) (lf 14966907023) (lf 14966907023)) (lf 16175194349) (lf 11544059948))))))
set_option maxRecDepth 524288 in
private def p19406 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74c1588cbc99e715bc1b94cf1805605cc03f4cef88a20dd2662c54d19991a2e3458cc50b251d6e662868a876701bc1d9443b887613321ffc3ff099911ae1a9806f08d60dfa14dc05b0535102e1e384cc880f101c261840a8e9f1d6c3a747638abe1d8a676c4ff0a351d8e22187628dd71dc437582ea8cf715fc33d4761862a0a62365c4510d95172e2ad85a70bfa172a365c34b0af21b2c1508cec8e5b061c01e809489131c0c3b0872d09110db61a8836c8d971b2c1ba4ceb89da06ca34bc7610d2d31ee15081f28e030d4402287008ea30f1c20441c5838a330a1d9c57f06a60ecc3a846cb8d961c22380c3ef06d519ee2af8cea854711a40b0423b86a615f41d98c7a844f08ec113809d0429020e33d8700810307340298577054500060408001010533ae1d785a28ec70d4467546ff8d421ab2315c7630dfd18a631585250c510aa60e68577055207ca675c04919d533b60e6857903e533ae1dc836c8e970cfc2868c7c8dcb1d242ca46998e961b32142c2a1050a1b9434c4ce9801200642b3844106d9339e31c863b0b022ef2365c7390d9517b629e85ec99cb08b41f780c099c7152c2ca4ce18b2a337e64a874499bb172429e861a99330d4c1d88c9899b7181c2b3854699b3159c2208c9a986f0d4461b474b8dea1d2c2c84cd7999a01543a48cd580fe1a2639c86888577161c032837e85730ae417882ba99a700ec079863c9913072c6444699839a1a623a8c46706fd1b26006800902b51a662b8805b03e50a6e0e680fd02d60a840f981470d921d4434c429785360bbc14b4cd189ca13ec28b4ccf824613b42254c5d89fa146a61dc5090bc2194a5a7c33d18b9058e0b18b4902e62e620b1c17102ee2d3a0afc163002a057a310c3c70809187e080812e8ba31884297861e8b9b006c0578c3a8a5b174429685cc8ed71dac369c7550da5027e2058403013e037a666c56f0b29332e1098238999315ac0f5433b812e02f20fac337067607d2663c10102b924660538918998b1bd43a54c4f8aca313a0efc1cb006208740ef4cc3812e037a660c503099918f604b80c08c7318e429b863c8237046c65b4cbf83a632f62c481f49977139c6454cb9896e12ec201451f86a21394273836e838b142c0e2451d8a3e12dc28e46e38ebe1b8a65bc4ed1841037619d80dc836f06740db4cb5812e02fa651c05519450a8e15181f28ce71a14339870306e532ce00b8546996315e41b9c34b06e532be1a5805f06e91d5e3a88756995b074c2c28546995730cc3424ca989fa1012653c43919351ae635c87638ec61a1a652cc330e89328e1a5837300fa328638187610d09327e3b4871f8ebe1c7a64ec5eb01be101264dc3510776326601f836c992f151c324860b09990d6e1a4835a992b1d843814c93897e132c1f94c918396077a647c063012918263248608991b0d242a7839906b5322e27e85168c1318242664c898502154401a81e08dcb0b1c36187610dc9321e0808130818f143419f86588187030c00580c6990b105c076414d866e0532641c4eb06be0fca640c6470a0a18cc32b4c7f83320c9c09e81be98fb067c0e24bbd89fe23a632383350cb1238e22c867f0d5d1a7653a865d14f919de4b1865d12b919d647188e70cba23a209cc1391456289432e8a28827304e453c866114ed04e6332866b14fd04ce099800d02710ab60248368847b001c33b867480eb1d7c34e404d8abe0d9a001c05501d2000c5d540058aa2077a001c0e900a22db40748055009e000c59f81c71779000e074807500a6013c026800300022cfc5c8823d0402316c5dc82ad03ee15b45cb8b8d0aa200142ca8ba10e8e19dc35c81e104ee0a041418b4d177e11142b3862098f711941bf4c7984da0ad2373cc6b0dcd31de3b0874498eb308c48d80a711fd196e323865a8dd31d443744c738aca0fac1b34c718aca0fac1b74c6f89d613323accc6f0b2919ee33d875898df31ac3a34c6d8ad6012c1b54c6b8ec61ae2360c047051e04d2002c56d0a9e000c00080050b2a029c3a581df0cfb19f43604c6389ce317a4ccc6630cbe2662355cc630d5531a60e981f498cf04040ad4c65863206d2631c7710e7504ae095811b0049049e08c8127004906d627681b498c313ac2244c5f878e0fca0e3c40117550376285819f01ba071a62ac19d18a9317632385090bd6196262dc1d30b1607d2002c56d0009314e0ce8c528d2b1d4434a474d8eb61d323b9c75b0ee531663b186fe8e4b1dc43924c578d421cf2368c7670da11ca62d083c48cff19fc3944c5589de314e18981b6817713bc05d46df8dbe1d7c35146558c8e1952002c0050002153c1ad859518a31bfc3b18746989f169c2e44c4d8afa168a625c52b0c6d312616f82aa8d031a0434880ec988f1be4350c7670d4131161aa83570999310e2108458988316cc1114c3f832e138c0d54c3d862e04846104c3b836e06cc18b813498730b440c9414d833e05340e24c378ace0db261ac6b718671d8436147418ce61d0429446db8eaa1b6a36bc7710dad30c60808024985f067c0e34c2d83ca08423b2c7670ec930ae37b8c298ee21aaa359c73f0d6502ee0ce80bb063206da341c6830d4d309e0cb80a3035a3096076868f8d421d9c3474c239846260c05288a69847028c05488b2836b067409181b4984306740da4c1f8126065260ec3cb0805) (ReplayFast.packedGroup 6 0xb541a347699b361da26e0c153056d36fe27f85189b7b14144744dbb824206c26dcc3091aea1844354876f1b4117b629b85ec9b6f13a46454db589d233b26d9c30f068d36c637586cf044136b66d682389b5f14244744dad8d661b726d5c30f1acd36a62738cec996f0c4c65b46d58daa1a0c0d74da78dae08e262ac0b718a93696239851c9b47084c1114da18b72137c3274d9f878e0fc26cec4fb0a35366e38f84369b33078c1484d978aca0db26cac1890a31364e37186ae9b23159c1b54d8f8d521c8a6c6c1210529362e0f182929b13108c2374d878926322a6c2c4e50932322a6b6c52f1ad9360e2748c5c9b0314040a64d7f8c4e29ba6bec10b035535ee0968c20925f16e44974d7989d2344a6bbc2690dd5089613f82248de71bcc1ef4d75860613640548d73822206ba6b8c49909ca14626b7c7190d491a6e350869a9adb14f42e34d6b89d2314a6b4c4e9036d359e19882cf068d321605380cf038232146b2c6910d610dd602983930af201fc65083749a170edc6854d639a860a0c34a4c3180ce30c2678c551005a1a1c3428c6b186600140f08cf10606084c6b0400380fe000c0004d618ae2014c6788c7b04d20c94349c2390db61a4a6a7c4ff0cad149e344874906bb15c42ca414580560e7c1ae40d18d0a1a5c6198687039a34f415080fd0a4e07bc06881448ad715ac6a746b98d72078237ac5590de9357e0208351088a00941b780af026d357639384549ab701141b44d598a9a355e01581710e6935562b5804b06dd16ae2d582149aa700bc03f4d5188ce0eb42c54d4f80960db26a6c0290ada03a42f9868b8d1601f2231c46308c21332089c11303c11b9634486e49a97110c1564cdf8ada337a686c0491a191bce38c86f29a93157c6a043ff87f60ffa6a1c2831a85351e2ae85a29a8b15641ad4d438aae0782683c5591a0d10ae2b9802901d2328a1e4c3c908551b9e13682b68d2b1b9c16341138d2a044a655c57500a6039c119807d195607c26a0c3af06d5323e0c18c8e9a7f163c1ad4037806e0a040f04d3d80b60a8463d4cc18e3e1cba28bcd370e8d04160a581048983108c660442f8982145a1aec42f06b9122602e8451091134ee2b88d39991215443ac4d3798d6078269ac50b18f91a5634a86bc9a670484698c31709de3082669c0390aa2164c3a38c5918d60d6c64883cf042e334a682c5711a391bd601c835d03c210b437a4cf18ae207c2370c6790dc20aaa677c05319e110fe6828c40887710fc21d414581fa05ac0a2405d80ba33ba697c6d30d2534b626384cb080934ae222836e9a5316ac04cc099042931461e886ee8b1f31442c74d2786661ce2646c3d71919349627385149a470ce417c45a980b616a266fc3730be6337a690cc9518e5347e305863a99c315bc1b9854f19c134762a785949a3717ec2cb4d1989ce0fc208ec11d020931060198c409a2f00fc68ac55f06d5130e261851a9a270c4c6104d1188120f1c04dc09b017d166627781b28b2f166429085969a1f159467f4d0d888a30da685c0650479072628681c89a13142c0e14d0787b20d6a682cc5119ad336e66b854f006e1d1c62c835c99af153c2c94cc58b060dfa620c3d91919309e2b2836a815702ac01247718a0230ba3b3c4e903651d7e64584fd1a051d562728c5c8e8713f4310473f8a160cfc61747398a1630ba2c5c58b06fd08f62bf837e81a3034411e4737991613f439f4735872a335a399c309184d1b2e02f86ca8e630c2c62046fd872233120e5c35119b500160e580048357065c0d541bb833206ea0e0c1990381193e31f864e83c3072c0f041ad832e06b20d7c197035d069e0cb81a68353065c0d441bf833206fa0dec199037907be0e681ee86eb0d2c1ba41f1839a07c235ac6fd0d691aa637e86a8800f1ce400347098e721c2238cc7550e311c463aa87108d231d54348470f8ebe1c3a377c7670ddd19e63b386788e2b1d9c38a46f18ee21bc207fc77101fd14a63a18528896b1cdc25a472f8e6612d2379c73509691bc639784b48ddf1cc425a42eb8de60baa376c6ef05d51a4e37882ea8cf31bb417540ff8d2603fa003c679000d33762b18cdc99d706746754cc98916334215dc353057507d60e981f49963074466441df8aa6077a61dc647187531ce02f8cb0855b0d441564c7186a231ca32cc35118e101361a8804c820b0684082421583aa0852329c6470ca5195e32386568b5b191c32c41b1833a06c20d9c19d036506e60ce81b883d707440f5436986a20da21b7c35106dd10ae32585ac86ff0d4c1bf427583ae09d21abc3570855070e0cf81c28393067c0e4436b86a20daa1b3c35106cd11ae2c3846a844f07541134c8186723202063c647018d316e0388c5a98db0d44636413589da04d20f9c571039a33f40f94d0389761022680c12f003602f21dac3b506a6119415d4c77896e1cfe25d84048d8715bc3618c7719991c062b287008d4f1a9c175873f0de51bd613b81348d9b1bd43664703897211b2361c1cd06961b0c38181f306ea0a74227816099ff0f1c1fa4ca5994a164a67ecca50b29337e66f859299f70f1c20145cd89de173238ec7670e391d6e02985950eb633c267ccc47068533be1a58cee99ef073411981f086bb0d241ae4cf58a9a165263dc1cd03e516a60e6857118f5089e2d482268ce715bc3394cbd80da)) (q (ReplayFast.packedGroup 6 0x87c36786d71c161baa480c121062e031c18086f90da203847308509078e13bc73940899406038413b8651011209540638c3b1cbe0c040708e4312da26dc49d89010146138c71787330d3e1a842098c290df226ec0dd83430a120f1c3a882a11c1a32fc58b4e439c860c0431f895f1322249c0cc8e2f0d3e1a0c36b82ea9c87397c18086f71852390c72c89269cef25b471789009cb339544af86f70df230a435081bb03563594284813b020e29540c8818d078e0ed42014ccf891e108c6674e438946138c0e088f69b630cac0e04d1f819e0cac721408986f218fc4f28a7d0602392c6bd8e6f1cbe39dc70b85090bc239642d08e550b5a347c4e38a0312be264417882ed0b5e084c0cc8e7d124e0484044829103b208846d886cf0dae382a73ec0a31c5e37566ea8e5b8da61a92044c6f71852397c0444e5984aa392a044ce5b01120ddc72c4089813e02241e14e779af629f47258e6f1cee39ee72f8c3b0c46271c50188e512be04f46248e3e9cf3330c004863c9cef29f473ace171c9533fe2778cfe9ce738340dc4e718a1a0532737c3391cd71784734c5090b59393e23c8a6087d3084c1f48e2e9c9b186c14b4dfd94060b0c4724da789d639326bdcb4f14f921e626d864e90ef21dc43c854686f30de45134d1f8b4218121f4cda70d3d0a9e11a82a703750de653e89e51c9e095415e864706020de45a7860305960b5c1058e5f06861be43508cff1bfa067418b84ef1af606dc1f483ef07820f14231849c99ff0c0473444cb878e38321bcc30114fa27947278255057a17845a78e6b09960b2c72f83430df21a841bc84ef1bf90de628483c708060de41bb864719fe1334706833f1a3e196a736c4c9080539ae18082bd059639a672f83431ccf1be43688e609ccb161c31d4dfd932238bc49344cb897e132c6fe83f49cc70c8418e89449cc3271c4c88a550426381272fc31f063a26aa138c27105f1397606781c09cb71bdc61484951cb3257c5018a6d1caf050c0dd4e55938e033c4af474d8a5e14ac31d46bb8e9a1aea6efc3551bbd394e2f08604985730ac1a1436f808a0dba305c60b0a8d394628486529c9f392c5134e4d86be0fc2725c66b14e939260508cfe9c8f143419f865a825b04b40dc4e4589d638e2702c5b91c09390e27b81c09c8303246174e3f819e38f609e81ba9c770cdc17c4e3986be367a71bc3171af538c60a184f7037d38be2718de29c0b029c1114dff8b722c826fac5030811034602d80d0990b0cac6424d5f8ace357a6f9ce2f1c6135361c68e04894f15c46a643d1894e0f426f7c0531be5373e1c98df49b8300c46f74cdf871a337a670c38719c1173600585cc9a1f0f1c6874d419bfe3502144c5570511363619c8dc08ae70c1c2b94d8b8846373a0dec4f7037935f618b8d8c9a0f0c146be40038052000a677c3151b1533961d48cee850b00c4683419b808a339207fc19b01fd05ae0b582849c6b0c246f44e15861a3852719c4e719fd351601c8d449b430c2c6d04d7b89da35ea6a8c06f1aa11dc61998770836b0c4c0da4d0b8ace342a6ffc3531bfd162e038858a9963012c6584e318a1a031c70c814d0b0218ea717c3331bc937a62708de89c5b138467c8de89c57140424c85189c53136c086830d0355389e27f83390cad389617e83429c1f13746f14d6589c2383a687cd0f07e5238e47181be81df07046b280ee9c47102425d85149c4313dc09f81be989330a437b86af0dc60b0c62483429c3f140428d4e1d8a16386e06d8c2e9c33143419f86569c2f17840634e1589c606b2709c41901d932fe0348cbe9c1b38342044e1189de06da707c0a503593836661806b0805195619e85e30ca9072619f81c89c170ba418e829f06850bae18e821306860bac14fc29f046938261f283eb099934ae0fa8c7c9a2f00b42a887348deb316463586f49a17012469543b79a16140c1db855f1932345c2758423081535062af83af1a8201c41b6823d1c0f13ac1e384c085130a240f04e0580be337a6f5cdeb03c1329665281f099ab0a840f94cb38c5a151a2acc0390ab2324234bc019196500de01b817119aa1afa01bc559006d051e35b8697028d380e2a7835a995b111465641138aae0a240894e0182da0a846b14dff8342068c0e98071004937f6265819d097e068c06180bd008a0fc26fdc16d000110fe2ba85f3073210fa6fcc4f9038137de2c3837e9a9b152c2c94c23874e15446a644519846228a215c38f08550dd60b7845106e9377e1a984028ae7043c6ef41eb8ae6328a023c04703d532b614781368b4f169c6564df580aa37ce0bb807e9be327ac33089ec9bdf077c35f8689000537b62b78ca29bd731ac3a38590837b04fc0de4de9815206b26f3c5bd0b82151a0abc4d71af905560aa81570049141e211848d089107ae14781ea82b30cdc283815918f9070e26b8de2829f141c0a781c29bcb141c0a78c7c9b9f123c6e74de38612028c0d64de181ae0df42034ddf89b618443278c9f1bb5377623184049bb7108423c84369bb30ce46ebc5090cad375617e8da283d715a40f543d189620f4421a4dd3824633aa6ddc3171b753746035837e9b97178c6e54dc18c6637026e7c1230891373619c863a9b970cf42d64dc989d230f26e3c0b70365371619a8d9a9b8718441454d9589d20c4c610833509fe36541a34d9b861e) (ReplayFast.packedGroup 6 0x73c13242359c96289a0e7c4cb011209dc2f781cf062e06c414681fd041a082c1bc82350bfe19da1bcc1cf062e132c0db84ef1cfa0de42ec899286f319f40e780891cfa0c5c26581b709de0af473b8cff014e285211acb17163e2aa458a8b230aea1d4a0e7c76b1c2e022433e820b041a17b4265876b1cd630ec18d862311ce39ac18d82f3187639f44e381cf0a12178446b865101120af413b80e106f208d41e383c91bbe181420185c100d6161c06f837f003a32ca11ac5ab155216f411a48d7961a1d442d544cb81c219f473e82650ed6385c33e808901c239f413289c7041607f42f6876b099617847358c3b1cf20c6c31188d711c6239e50288e712c239cc6248a2891c719f404480e11cfa17b43b58651057a09dc1bc82351cee38941808e6691af2abc563823315ad19de58b8b1f15522c5458e8b21005a15440f083a718d61d1c25345ab8cee23f40528980813b02742d5482b9322028c493476b8cfa1d023a9c551005a37aa3a0c5d514f519f616980888cef028c48c45d58baa29f233ac0c91d0917b604482d51d39176e35785d780ea05ea075c60f020e376a044ce7d01d6022407082648113175c70b80eb0bae176c0448e7a899714242f084ca8bbf0cdc15a45db81d6289a2ecc0a714ad175e53e80eb14f617563308a2689631c5438e83e1096210ca2b4c30b04461dac32741e584da38ea075c0eb062e3a040f2429f89ee11e474741e584be03ac18b8e971cfa263c0f289c912c229fc53b82131d4a033c2ea41e581d60c5c74b825f0cee03ac18b825f03ca17644e386751cfa263c14f834683cb03ac18b8e8101d60c5c74b895f03ca39f4075831704be263c0ec8569068d17563a989548ad3033c74b8ea504260cc42eb86b10db608e414f8a7f0baa29da14fce971d4a0cc42eb80cf042606640b380e10c7e0c2c741813d053e2cf45b380671986319c0d841e584be19d40708e7d04be03ac18b8e970242359c0da8d331b76366c73c82f1052215a40f28207018206340ca801300360594233861b0bda101a2eccd7d05e2366a251c4a30c9d175e4aa8e3f140d16de2e98dac854f396c111415b80ce056a135c2a712bd07664e289c881d7249c2ef8e7d01c209942ef80eb138e39dc53d8e7d039e09dc0ec42359422235a0ecc21301460c242f786511c5e3a1434f86a51cd61b5c369831b047208d4111821f0b4a15d42db802d0cfa176a0e7c0c9019e1cfc4a689610a1217843a881d881d7177c73e89291276238c53e80a30612065c13b8975065a1904109869f0d4a1a8434186d70dd61a4436986f9047208d40e780eb0446087c2ec85d700a6154c01681e10d6e30cc63d826b05d620ac3a048e38bbe39f4494893b019e2574064850b185e0cdc47189759c5e29ea471c3091d3a1a8437c88e3144d25764a689610cc2258a49dc9b112ba2722494c975132619844ca473987ae3512346c3330e71177e2ef83331b65177e1878e81127639f47528e7704be249449485df12c229fc53b80cf1bf230a4346493b861e39f41a383351caa24ea500c50b02991ce606487388d9f0cd4735468d86121a3434f86cf01da383c6f18d651b46107453184cf14ae16bc71c8a3e9257084c0518e2f0d3e1a9461486d31a3e1cc453542a7861618fc19580cf0426028c717869f0d4a0a9c3698731140124964c78ea50cee29e4495865d124929e610980a31c5e1a7c3528c290da625543988a78931f264c4ca865d131d0a7e35686b10cf21b6c14f4e779cfa26423b7c6a90edd24ee4e5893b065e39da752c32b065a258a2b1c5630aba18122efc993014624a21e4c5df079139de4e489cb127639dc37f8df89d471a7c1968c2912a937f62868c448afb15ec2be48e39bfa397c1a1469b88421a3e27b88e281e31a3c078417d8d3605f274fc4dd1d3d3a8626e82ff1d3f04340d54e9d8112289a74dc10d1bb53a66008802302613a5e19983469d2b02940d44e93861a359261fc30d187d3a461e38e8c9d1f108447143e388320f8a3b7c76f0c9d103625b84bb0819196e30d82928afb15f432d4e8d86ee140c2014e8b80760252734c5031cd13a2600580de9d0f174c6d74e859c2a1a3c07549c5938a19744e54e83940219745034e7d9cfa09445134a1180ee2842740c335068d39f61a08e7c988711e46214e7f827a0aaa096c4ed0259397628183390c66397273ece7d0cc229ea624c13d189139f653e8b4f1cfa392e7258a7a9cfb022470b8e7b9cde39ea739c8e71392258471f8a049cdb18cc32d4e5d8bc2196a3a9c5d51b5916f64938a5505fe3972170c2e106850f262de83c88cfb078433e87529cd339b42374e61854e12bc0e04e5d99f2359272cc0a5184938361098e0c9c93188c61d4e438a121d42706c0cf054d02260448a7a9af70bfc6b24cbf8b8613ac724408985ae02224ddc5090bc238324dbc18518f925b61bb8406811302243308d7a8bc7178c063495d8cc2272a044c08912690a9e0cc8c290dae0a9c375495589f2397249ac66114f924064ae8731126923de2d98213044102260448e4a8d0319ac4e240898bc2022419c8e688113031c72a808883b3033c49a88f712aa16e473e408984aa022450181d91875079e34086b083b3031c4808e5f0602048418b863f12be26444e385090332084c2d682f11afa0a4430381d903ce186c27681b90142))) (q (q (ReplayFast.packedGroup 6 0xe246004b47827e2d1a624c4fd1bbd2bc627e84cc95cb0d4c1a88ae5173e0e345d24ae587060e645d7439387260d4c1a88af115ca0e2c5734af1872e0e145784393873e0e4a623c26d062a3662617c6a30e3e10d259fc3db174d2cf632384ff18890e4e1a98351074a0e4c5f6458f98820e642c74b23809e039c1d3807c962b014458a4b178aa2164a58ac02d02da01fa57fc05314f1016602c8cf295af0154015817100fd2b1e028816d0be12abe0178c8c84f7192c324835304f5010e0218229155303d431e475386a61d4a025c04b195929fe01480e900f917c61d08d528b77282c3308a0c843b17c42d2821d0b7529e62b88ca494ef04342eb8e9e94d7139c62e4a638a020ccc63e4617878e31ba292c5250c2d295e016807c949f15e4657446b85da0bbc235858b056526164c285b9149d111e272842f088d28ae61f86ff037d28a668386ff1c4128962708e94943700b46e745cd833a173250ac3271cad28461898e96940f13947154289806a0a220abc30502ad1b760168b8c85d71b7417546c380be1b0a4d3c5031bb90ca619489a6940b119c4c749af86460c7c18e89ae93a72ba41cc8afe939310241e680c4938b0c240d649b1802600240624105822e04124d5c3211c41268e0368cc69327033c6d8446f8a0611ba4c7c06f06fd0fbe0098009017909ce1f78272930314ac1bf43dd87ba2c721b0c3c106a20d842a3412d862e04b208ec427023907960cf81e48853015467041058852041214bcc6d06ce0ab42b3829692eb157c1b64963861238b22c4c589197a34aa05ac0b5004909be136833905650476137811c92c314cc2a085ce820b09bc082495d8016002406f49558a12391c19f846b18f924fe50c89791c6a244a1b7c56506cd09ce2b2836e81cb0ce4317827281c724fc0728b1d01c62b3a072c0e501ce2aa24a2c6ab037d24fe59f8b0d01d22aba49dc64704da348a49ac05b19a9237e48088e108ea237a29bc37f0a6e0d5a495c4d509a6296a494c4d509a6286a32dc1d103ae196a492c0b71c21196e2a285330cb5246646c8483143d0a6e2ba829a920311f42418a5e91fb13c422a48e383561d4637f8730829f036c0a74337866e387236cc3230642258a306c0db0e7d090605485b50481142e28583331c35175609a88b88a7b04d412e88b889470c9c36c42d3866a09aa09ac235026a175409cc3351bad04d609a8b4f0ba904d609a813905b208d2166c4ed1b1500de01780368273175409c8751046904d611a88e30baa094447e82cd05a604d428288e90ba6128a09ac5d5066a04e41898647120206742c0863b0a7a183417c8d29042a06dc0d8800b003604d2480cdaf0ba923f62ea81390ea30c4c74044a39caa128a13ac2cd05a609d234bc7510d2e151a251ca7513ca26444af89c714f60cac25148f780c23a2404a48e791ae056a471c2350baa04e4286c3131d2e0b4c081ce1906263a5c19f850d18fa0abc39f80c7033a191c08182f904a2027246bc01b002a037a305cc450c16133234bc697003e037a33ec3111d01040e081860d04e909e613483270cf906ce18284dd1ae5047e277811f036509ae1698db2835f065c1358279035d20ae05280f11ac91dbe1998d348edb033c077476b865a2552145c269051506ce05c81b28ea7161c64b46d98d5e1b8c36c430384260c0c33c46d984d20b0473f46b3860e193a349c331059a0d1a110c6d10cf209fc11044a38b66084c185863f03321a4c11c86d90dba1b443b286b311ee070413f84a285170c1414581aa8ea3007400b80de86f32b240748b96827304e412a837904691b7e16082aa8d4f0c946bb42e9860a06ac36f8750856b289c1748a0284e709cc15a44b7896e340a30ac61514051a7600d80be8bab1a7453d428b82220a2a1bcc25102710ba615f89e482130c741918a0681ff042407f427d867239b213dc57f0a8d09e6140827b1a5e087a135c30306f109066d18e5b1bd1076613e821e827329ec493899105d2022471786a10df204e449a81d91cc638941208b4f1c5e1a7c186863f011209ac4d18e0d13a509ae71786a10df2389435286d301460c3413c4241927e0afc4a241d9827224d419c8e6b1c9504e617481d9027209043678a26848304e45a7826b138d04e609c825f0ba9076617481d90482097c51342419c5e1a9436980a3061a1a9c51285b31b462d3c12046a799021a9c12289c68d4f38bc35286d30146084c495890083b338bc34f8c2905d204e40ec894d14561764067824913610766174825f027324940ec82450271175e2eb86a285d329ec17485d51cea289a13cc279057e1a9c10989aa8d03010468042418d0226c204ec24101390ba61748a7a86f31a7c35286eb0da609e2174c991048a097c4e3821306f109e61748279043d1a9e185863f032e1a9c71747518222370a0d5c30509ba04440d54731864e38c233ec14309ee0aac6c981be85171b7c14546778eda1a0c683461989c60c343b78e148c2b189c53645238c32148c30a45ed8026002406045e589f20cbc0df45d9865e37e2044c08914f516f61648346811316f404445c1988e3892044c69d169e02222dec249011116ae2f287508ad315842ae8296899714f429a863a86f3249c53a882b1c5e396c398435f8b6615a2146c35f18c109c61e584c0839f1924138408981120b2c73e80e10cfa) (ReplayFast.packedGroup 6 0x8be42d865b0a66151430d885b05d21f4c14582bd092613ec17f879f1a4a1f6c117885512c61ffc3b08787068508be17f8801062a33e4117428b8cb61e5441c88651022224c1458c811041196e2498cd085d3196c42d87d3111a075c41c8893102236344108269057e0ba466488648fb70c6c19083230fb6379443187f28cb7223432d8315100f1f4c330880711251fde05180a50fed216e422879f0a76151461d8dcd1cd5201e3ff800f003a36a442a8961018a02a46ff47db86420c7418f87db1b02201a011c32100451d860eb81d10ec11e262108436845f216c27082ff0a8214cc0ea81d11af606b43c480a1045e096c2e345c1863a170471748019002258c42d465b83ae074432d486f89fe3492431c4ff1b95196e14881290cb5217e248851c901b13cc63f47b58276115a3cfc88d0cd6220a3c0c78110f51e3633788828bbf177c3c6879e8bbf1ed42ef880c8f2b22343ca88108f8b0e6469f47958c2221923c6c79502221e322efc10b0f8905860e980170042075c0ae85df02c12166007802109ca13a409b485384d20ba23dac10d021e1ed23bbc4f7027e1dda3dfc7bf16be0e6c5ad47bf87120e3c5ae47b18f62029c3df4841911a21044184695850232240ba8694908b2234420c661112520e6330888c906b0bb4159482f8fa6028c3ff480590621e06336888c8dbf09a436f4279857e09e2318c6310f010a2e15f828a80df019c0378c76817f004c00480be8ff3140c1bb86208baf175c61f47eb8c7e136c37747d18a0217aa3e6c0db1a111f2604a8ac88f870c4c2748d690d6630823dec6310c5a14c2359ca6300221dc2110c2210d651ebe27989928f47028c15381c28dcf376c3738e2088df0ddc237479189fe0cd432b47878df2041c3508c3e8f03141432947778642176e2ed81be8e7313a46df443789ba044421b429f827e0a7a373c71f0d5d1b962f485e70a6118ee2e385c9045a317a293c54f00a6149c2f84011812e010400840f380c203cc3964635806a164c66d8747021e34da315cbc11682039c56c45eb89ce146a2d3c4f3128a144a2a3c5090796179c20445438c7624ec31a4011802230c229fc0110b4d05560088154824f004409345398022379a095c011025514c60088546804b0044012451787361ce2160c57100a61544016853118f614e403f82c10a2e0d7229cc5510dc914c62b8855119f914961168aa8898b014c67883be897b15342928cf487ef039c65143f38302119c1d68443093d0fc601f836887a308fc62d4285850a18ac53f43bf80a6295a0d4c23300ae29e205ac52b0c6902ce08681a8815b004405680b48157004405980aa87271c7c38b438589fe194a1aac4bd098a146a1a9c3390b5909d6198827485930b2463c435197262f3c1198b4085470c2474f427585921b9a00fc32f1c4100461a9801106aa100c2848275003e21fa13acc490023004412f8835077e17840084215884204341e886f0829b04345a64023985626aa00fc8970cbe224200cc3d907ae2c82008cc97042a1fe41c28353004600641aa8351108a13fc0088275003e1f443e187af082206643de84050936125c24880c90f221f241f9815d0f9a06f426c8a8f16d213dc2108c510d59007e00887f9042a0e1400f8c6f04ba20e200fc5390a62007c42085a315c9007e3f588450046006424d849709223a643d1886302ba21bc0868b4680231fe427f8845042a004400f8c61067e387427284e7017e0a8c0a68e9907261e1c20c88588727214c43187a30f0202940868b0e85471ddc3e1427589ce0fc210ac39305461fe4008835506a2007c10a884504ea34640624215842a20ba1c9c2a30a7e14c42e44215992e08543fc82a30022007c62e84e7018a09d629f85310b92191c27f839309ce09d45dd43938a7e14c42e4835506a231141fb8a9504eb0e4c44588050b6a217a10ac25d0ff2007c29f82a30c8e067419a831304ea0be42f5821484eb1fe4011854304ea2844637482f905e21fa151c2a3110e095c41c42a3910e1fe41c28c971072150c1888509066a195c57983470546298c6374af38926359c6734839993a2bcc41c4c9d8cd6224264bc88710fe19a444843dd97420f745dd47f9910e1fe44484c7d821a2892120c3090481315e0f381c081b3036439f44d789ae315a417cc7d105e19b44454c7d8cd219bc41c4c6f8a120d4c00c8355003e3274201417d9d3e04340be463788fa1aac4d5414d9c32053431b4c61833e3182399c4d70e65315e2898c5702ad1aae35585128edb0cac3b64c618c8e37f2600c31f068510de0d58d8f086d0a5618782948547008c00c82af054518de29c85430c7618dc5f7c33f1bc92cf62778dc6963f0e24569429584da0b2414a43f38f221f3409f87ae87e314fc298835506a20fc41f9822d0b910efe44b866111210e161c285390a620efc2d147778fa210643bb43bf86a60d441df820f07092bce3358834908b06742748b3c8ffb2c842fa8b1e8ff3197444b43938726214c2dc87fc872716c42d987f8870b0e141a98351077a21121c2c39315e60d4c1c2839717552bce1a9835107262e841c58b9e87270e4c1a88bef041e2bca5f7c35317592bce5798bf3070e301a579c38d07062fea574c50509990e4e1c9835306a22fbc5748af307062bda5f7c35306a230041c7839b17dd30061a9835117e6)) (q (ReplayFast.packedGroup 6 0xac6868bd10a9a2a5c54d857104162b64016805300a22f1c1ae81f30e8e1d143a48c6b18661a2400281e103e201fc13f8287064a084c0b786e080a3082c04b802b0092110c6cb80511799025e10583e680a32b640298571005a00ac6868bd10a9a2f0403085f70c561a2a015c05101fa2ed41f68b9d022600ac5e48b5707020eec56c805505350146028811300562f242a8854d171e025c5e8405181fa2ed41f68b9d022600ac5e48b57028e2e3c64486bf0d1201445e88cd915b20e5456b405187da2e740158bc916ae051c5c78c8918d61d1c07e8bb500a21f1467a414781fa2ed41f68b9d00562f245ab8d570f6103f602883ed173a044c0158bc916ae2a6454e83ad01fa2e3c0fb856b1726110421e843917a215340b58b77140a160c1ff8bcf06a22d0402b8bc103e217cc34c40fd82260eb402883ed173a00ac5e48b570aa23224635874701fa2b6466c8bd10b22051c5bb816b043b07fc5c94147940a160c10e40fd87da2e740158bc901fa2e4c1f582c081fb0fb45ce8b5700562f2464486bf0d12044c6a88b7700f62c52028c3ed173a044c0158bc916ae15bc2b8856d176a2e4c5e783ad03ee35442c581ff047e2e3c5bb844f15b2316c644805102d203f414e814687db00ac5e4834504562d5c1028b8f07da082c56c805307ee01145938521098a2f42290c3f7008a2c9c1028b8f07da082c56c8053094e044c220802b179215445ab80350d0e1a246358749000a077c2c98217179a17bc66e44c585121afc34484a794fe2f021fbc205171e00ac5e483ed04162b642a88b5707ee2f443ac828887ef00ac5e48b57006a044c2b3844106da0eb45e08bb500c208645a043ed87d6082c56c43eb805601ec5e443e780f62b620b9c06517820e345da411382e62e74118802b179205cc5ce8345178e044c56c83a916ae15441f3875b17250f9e0b983d183fa2e721a2c571045707f45c9417382e62ed40158bc9178e044c56c83a916ae08ac5c782c11a721a545c9856d053a0f445e7422b80562f245e3811315b20ea45ab81f7172615c467286890e92338c2cb8bcd0bde08ac5e085f3189e2f3a0b9cb57178e044c56c802b17920ea402a8173173a0a6e3398ad682e700ac5e48b57178e044c56c8173046308145c7417382e6345a10ecbcf0be62f02089cbc7040e2e3c089802b17922d5c0ff820b172634ec5ce411380562f24068c3a31781025e220856a80f70e9c5e040799c0e162a015c19b16ae044c03d8bc11682039c015804f041a08241008b9d171e2e4c04b828100f21a1c0688c6b16ee07841d98521176a08661c783f680f701ec0cdc20f15b101ee5e3811316822d5c039804f005605cc1068209173a06545c78281178218ac1d2807b03361a1c5da8c6b075e078444f85530fb603ea0cdc04f00f61a1464a8c730431044e0cd80691726044c10d419b8336086e1048b8e8337066c10cc2011725066e0798bc08227083c56c802d0abe0024033806b16ee2ed41ba8bc707721d8c674836d16ae2f44216816901ef03f408940f380c22f241078ad9041a2e740798381071e0e945da8bc7047a10043b18467089e2f3c5ab829b16ed03ce0308bc9041e2b641068b9d012e00b4029807f0d0e1a146358d4317a203dc5ab8d0d075e03ca07bc061179208345ce820f15b200b4029809700fe1a143438c6b050207842a98bcd0c0619ec079cd211769025e0bb8171178e1d8c5ab406181ee2c9c022809701ea066c5e685f704322b64030838107462f1c1058cd9191e03cc3fb8b9c80c3018407a80450ae215442c987470e8a31ac6198d21176a0ec404a820b173a322469e87fe843303dc59380f5012e066c5e685f7008a15c42a880c9152e2a6454e8a9b00a600b41d382c1094e2bfc5ce87470e8a1d241188c6b18661a2400281e118f601fc10b821b043209a4192863d0dda19e46b083e707da1b8c37c8d4d0dbe0d0c5da813b02de050403581c5178e0d141d68463141d03de0648a97153603dc56c8053074e03a461184c481ef15c42a8806101ee08745da838d07d60eec5e3809304162e743658d3916ee2d5c08086c287d700fc04a820b173a0fac5e38cd9191e1cb43fbcbd116ee05ac5ab43eb8ae21b2c69c87fe843b00fc07b80610ae2154454c8a9d08020ec45e78095043a082c5e68b9d0aca309c1f587f7178e0e8c69c89350fff2d5c0bf8b768fef329c1ff47f388022d023edc70117991f4e1cd8bc08f8b0e345e047bf8ada17cc1cc8cd70e8e31642a787c51a8a00bc5c787b1840e2b6235dc285006e2c9c212c01116ad0f6e2128616843b0f6c2a981df0d760872059c4dd01651bee2798c8485930cc41644059871a01620d7c309035d0bae37d82ea85bf0b7c70547a786163812056ce071a5a068c0d0837d015a00941b28c9288df14143de865683af108c246846e83ab07540eb8647066a0be23cfc4e91b0d1e1e33588308ec31974449465b8f3e20c230dc49b0a3909e6311827885d31244645428b8fee1ec2117c4191cb235ea0f3c7af02fb033c0f34021801e008442d822f0a3a122c098817d0bbe122c3ca85330a8a186c5aa417d83ae14cc42d851d0a8a122c30d822f0042003c09881d105320bb414582bd0ec212441b6847309f61f4c17f884510ca195c23288070f4e211c08687bf02f90a2e299800f004215140e881311c99) (q (ReplayFast.packedGroup 6 0x32245ab402b800600b4000800507820f1456c8029173a2ea45e48ac716ee119c0178bc116462d0403f8a7f02ce05c45938161084900a60018001000a2f045d48ad9005e2f24014802b006e1d1c3a48c590d12380c5578c4100fa0f3c5e68b270832010c3154037800600040148ba91a3a2f22018c04f0fe500b60008ba900062f242a7802d00620d142ca403180622ed401680011752001456c802f00062f243a3874918b21a2470183cf006e2c9c5e08c8d16462f345a08401179e15b42f9804380022ea40018bc90a9e00ac02185250be22e3c020863516ad00de0018bc900022ea43a38c5918822f02018c0011752001456c800308522f22016c00515b2000c5e48001175200c40168429176900c65e080011752001456c802f00062f24343868918b21d247018c41191a165c1e78b27179a17bc116852c805b2f045ce80011752001456c802f00062f242a78b23158e2d045bb8401179e15b42f985950b1e1d1c5938c59005a2f1c0a28def16ae2e4c0e98010805b001456c8003179200045d48467140a162c29d8b930022149c0b88b568057014c115402980060d145e44005843a00141038b8e800b000c5e480050e8e00a2002c001175200e40018bc918b231ac7018005079e085c016802b0a5a2f32015c003179200045d4803918b200aa016c003179200045d4803918b200b42f78003179215c40008ba90a9e17fc5e78bc1087e06a45938cd3168100b65e6802b991a2f02014c0011a0a2ea2001c19b0096086c1008b9300a600045d48003006e2d5c014868718b231ac2ac8217178200045d48d45079e08045c98053005e0a1428b8b27179a01042e58525179e32ac5a0402984022e4c02980011752000c01b8b57057a00bc0398def162a01fc03e8bc716ee059c08083b3176a2f0431586bb001e058437a844f0e0a293a001c0010fa62ea2000c003179200040cd400380562e3c0008ad91782000c5da80290e8a325402c8b4100c20872014c02b171e15440148381000633345da402b8052000456c802b005a2f442228d0b008e0a3c05d8093026500b6014838100062ed42b7800115b20eec5e3802d16ee017438487490df900b60008ad9005a07ec5c9402d80022b64014802b020205fc0168bd10a9a018c1c080030d862ed2016c4450d81000e0008ad915322a741db83b100522f22000c003171e00041048bc8800700ac0008bc90ec62f1c2af804915322a740018031176a0ebc1b6805116ee05bc01640518afe381c4c7402d978200ac024800117922a740188bb51a822e4c02983af1a1a2f440168763178e0e9403f868718d6350c025c20d173900c60188b93000208045e44031978200b4015800117921d8c0188bc6800700b4015800117921d8c5e380491a922ed45e08003172600c61ba857916ee08645a0806701e5000e015800117921d8c5e380491a922ed46858bd10006080c5ce40038aae00b450d82830d7100060008b9300062ed4014838100e62f040258b8f006207e4034806d173a2d043158b7700b232846fd404b80022e4c0018bb50ade00b410c8b4100d200c2000c00104622f0402586890e9215c401483810bf62c5a025c029070201cc0258b8f077e2f04030862a80970814000c57100520e040158b9d05822e3c0e8804b00a22c9c114804717a2153467a89350e8a2ddc64a8011070201cc3158c7300022ed40bb83ad178d012e2b88029070200ac342868918661d242d48cf516ee2f440808d0b008e02ec025405180a60e04253400380e2000a018c003176a15bc0e98029070200ac54c8031179e161411f81f7171e00b45e082191682014407080e9164e00440e281f5198501460168dec8063000c5da8073005216341e180550056110c5e08cdf0856152c59382731799000e0e98029070200ac1d68bc7178200c45e7856d0be607dc5c7802d162e1d243448b23168207f45ce8177162a000c5bb8011164d00c60158031088a2f4401483ad178e07dc11f81fd171e316c5ce802d053a05dc6b1403187a200a45e083ad178e074c1c0802b00922a640bb81f7047e2e3c62d8551005a0a746b18bd11a1600c45e685f71b82165c59387470e9231ac34481e1162a09dc5bb81011abd00c62b3853f0cb20f941fe8608805300ac0248d0d17a2014404a8ad900522e3c0168d4318d61d1c0188d97179a01ec2cb85f7178100c60148b8f00a200ac6868bd1012a2b640168d4318d61d1c35e8757050610b422184bd07522f1a014c09515b200c40e9802b1a1a2f44028854d00922a6454e856b18da10b42218079178e2ed41d481770ade122439a88db16ee00a408c812900da2c9c01280b1196102560ff8031805634345e880510a9a2e4c06884430ad62e3c018893505822ddc56c817f012900c601580d1088615ac5c78b9300a234345e8803115b20e540168bb51a860fcc35b8b77186616a2018cb93005603442218051030e02545bb85a90d8a31ac018409580920db4299810100c6025c0124031805603440c3804900a234345e8803102e60252068cbc701a201442c6802b1a1a2e4c2b88bd10a9a012467a89350e8e1d245bb8c6b0d1203f456c806302fe0254018c20701f22e3c59380311a8503f615e802b178e01cc0bb82110006236c2b58b27025208a46584051973a08c45ce80510455025e02482ad0b9a321a028cb9d012e) (ReplayFast.packedGroup 6 0x1904397871f086a04440fa81190c4607f4089842d028e078413a881283eb051c43841f1828e055443841a3832e1f0420981a282ef0d3c1a6864109ea1bc2089c11310ce05dc44a41bf94d621820bbc4e519d904661a7834b03e9044e0a3887103fa07dc0bb811903e2219c07c81b5108606fc3f781130f4907de08c87d482ef04640bb41f1828e13d427c87cb00e21f9a08cc1191b0a219a08cc1fd032e19040a380f9108621c43d281f709ea04643f78a630276223c27181708397142c3be41558c8213d40b8414783fa051c2858154828f072c28e8493040a051c0fe8155039607c427081970a3a122c1a7834d0fca086c435864109f21bc434f8e3504ae1fea102c1cb03e213840cb851d09160d3c1a682050fca086c435864109f21bc434f8c3f10d1086e28e848b09261e840fe834b0f2232042348465103a04f45b54205839607c4270851d092611cc1a4834f086a1c8c35487a503fa05540e58e290546095c40141f38a161f8a0f8c1cb0a3a122c27d85eb109a13741a48473069e124c3ce810d086a1c8c3548e2910b905560aa87848397360c3ea41a989b20f841c9843482ab081442b81a903e207f428e8493091611cc1a4834d02aa1e840f9870d0e2a081c3e38d6b0142072c1f0420786920d3405284e107c105560fe851d092611cc1a4834f09b2086c3908435020e35e43ea8155040d086e0d481f103fa1474249847306920d34388871903e60f8405080a51ad61e3a10cc413083a21420f8c20503e20864209885c843303e442441f181f21474245820503e2124c23982190f3605bc6c187ba843303e428e848b040a07c4249847308261e740b78d830f8107c60f8884c840f137428e849308e60d241a78435021a1ea2102c4e71b39080e0678e1283f70d241a7834d09be07ea0fec129106507ee2d886f28347065c0cc87750f72142c3d64171869e0d2c0b841a18afa168a0cdc73f08022552010c3c709ce2d3c01089bb12ba318c687836c80a30f1c260842303460684028815106fa3622028c051004a0d9422441298336225427f81290bd6215a0fcc4ff0bc230ec71185151972161c6e841f790e206fe23f87a482ff11dc43841298a3a066c44a8db50faa06fc70b84e102fe11cc44787ef0c7e065c1a7834b064221c427b80bd02521c9c0a184551046188c71341f5817a35720f9c349069601dc1d5417f83362254245849308e636d40bf41f1882620f20dfc1bf11090786433887109ea194432080f906920d3c1a5834d0c72208c31384550e4e1c743778435032e2a9408387d51ab61d9a0b9c651053a05ca0eac6390001074e1b48367001226020e8ccc1086905fe0bf87d48397137c43441c586920d3c1a684d908ee0f7c1c98432837f19ac44741a981f2210a0cdc661111d05fe43387a506920d3c0bec4dd021a30bc75040f981f2223a0b9c6390c4e000207cc51d02e603e43f78177828a1f520b9c49b092e11cc433816f0f4905c605e872708ad05be2718349069e04340b5cc2f1c5105866c78e9e82ab138c1a4834f086a051e08687a4828b1404098c4e90a3503de27b8199069e0d3423c87eb01ed04ae1a7834b0c4e117a094c199069e0d3425a86b5037d03de39380f6824f01ec22585670a0d03e628e849b01f21e9208cc4f7022703dc39586b5003d03e6248849701f221c423984f701ee1cac35a813f01fa219c2678199069e0d343f58ced0bca226207ec4f701ee1cac35a8199017a0b9c71040f9892203e427b887081f31c9c239887101ef0d3c1a5813f08ad03463a080d101e719b43338a8481a31d04518865f1465012e276804b08990316052817d132502f61a6834f0ddd02c61b88742805b01ac11e4019805a0062056c9e514c2184453d40ab80821a740984097812e29043348a4c812f198c32e8a3e800b13f467d4003800a000a04ac00508dd01fe00280ac80230014008407d800a1b9203dc0050f7901e600286b280e300143e1406d800a02aa030c00504f50176002836080b700143054059800a1d4a02ac00502a901460028126809f001429c404b800a04aa024c0050395011e0028530804b0014012404380b60aa2014c03501ed0076272849e802f0c5c492400f85ea131c2d64005803a001400b8533001e147c62e4017803a005c014804304c6011c42085e11876181462e851d047632e2023c01d000b010c13180048033006458d4043803a097432d4029803a010c12d82570a8214ec2998545008e171c01484e7106222043358876808f1504299863a808700742a0853304c2172201bc0a91baa38d2017c0c501f500b61ee8019167d00a63c6882d0cd220da010c5e11c85007600e825f10622234336887b106200842748ced10890076441888d0f0e1e0c007801d00520c3c1898311017a00b43b0802f006319a409a402f8a661514535861d19da37cc14584e510b2177c3ca8b10805b00a418883130f0609142998541001e007405e853b0a8a1a5c3f68809105e033c586402b8936322a014c7830cba19a409a889303aa12fc6764005900a1e044144003824e319a000c003179200045d4800507322f02002c00317922f0400286890e92346a002c029173a000c0008005005a0f045e08ba915b200bc5e4854f16462b1c5a08b770056014c5c981d3006207dc5e78b8f0ada1efc2f983d90b262c9c3a3801118d6))))) (q (q (q (ReplayFast.packedGroup 6 0x30ec3a685e109fe22dc43781f90a2a1d7c064895d0a3e294c0528e8500e61ca210dca210432051c6da891e82ef06fc510414782ee0d040a3417782ee29b2038c9e30c22297a003c00700e105fe19e8e6a828f051c510817f14d9081e4c982058dfe070a0bfc6cf02fd07ee7518e92837706ec05380a511f506ee4bf80a3122d051e0a38a6c835303dc0dd86230d6230a41c286db0dee174c0d440f786420b0c09e81bb0d621abc61486db0dc61bdc07b404994e20124470416f814a0712024c16f009219845a78a7282df07ec535816e83f701240b781fb040d01c60388528800f01c400341fb83f608745298205116e0c046bd82190d4239ac37c833904360d0a10ece170433198453941fb843222dc10283010cc2256c5398e6b0672086c61581fa8433198410c421b858627fa10cce17028a248a103c1bf00910816190831f127106fe3358a6e809323840df8049144107f621c861681df01dc07741fb938207f44ff404982de29ac024816f123e093452988b71d261a7c61482050d9e07c44ad825903f507c674986a50da607c44e04205916e02941998a6302760964061830d18ba1474272847314be043453b8b0f057a36cc09941fd864e38fa0fdc96b0ed626320fbcb4f0365012645b891f02de06cc0248a5283eb3a4c3528719014a138c20c81f31382256c25680c4809302943c88bbd0b02179c128852d01862c8400c864d00922c920f9c5b107c5006600c83dc83e3084c3d341e1864e073e09e81cb821a28aa0e2cc251c2906fe6c1816e836729cc32e8a6e8357356c156876683530b8411c41a38ba22f120cdc1cf0a8505fe32f8a7282df29b40b78a7102ef19b4510416f82de29b20b8c107196d05be12f815594e2051e3348a6e825709d44d182c8825316e401b4119894631fa089c401039102562f3809481f3188c6eb4051891e13ac028401188461fe41e3828d0022320a05cc0af01720092038c11301f201c2089c88f112a01c43368669110a1b3c41940fd8866327c6d040f98cbe223a07bc2df055502f60328981193101c643e81fd022610b40a380f900e202f407e88750f9604ac07b40fd81fa02f4038812903fa044c08c87d909d235ac68980a1020e06fc1a4834f069a06a208cc1fd022610b40a380f90a3a0464095cd95093d04660fe812901fa1e4431180bd022603e41a4834f06960d343dd87d709b629ac36787c10f9e16c41ef81c50e261c5c30887250e1e1c7c3db845b075610d46e281690f1d03f605e8071022603e423980f708ee212c39c87ba81ef02f4038814710ea1ce43e540bd8226051c07c80bd107e05fc05e814703fa01c443a8873022613740948349069e0d3453586cf109e21b42d883df0e2e0b4c38f880f022210d205ec071017a13dc07b80fd023204ac09f87aa825707f403880bd01ee03f427b81190286209c198813b022613740cb82cf1ace0bbc44c81a3056d046608984dd032e05c431f889881fb13dc08984dd032e07f41a4834f06961e44311845502321c9c31f871d01fa1ea421a8dc50222205207bc11301f211dc42140bd81f203dc3f08da5017903de08984dd00e204a40fe8349069e0d2c1a6847701ee02f43fa87910fe2188c53586cf0fc61fa42d883df038a1c4c30887250fba116c6e281410f2502f6038812903fa044c199812b017a29ac2858d9b10c21e2c40b80a5040e35bc0d9412b81f2066c094834b175503de0898071025207f421680f906920d2c3f780f7104e066c53586cf0a16209440d881f0ef231745f685b1014a31c46ad8b3481ef044c216814701f2360424f851c817b044c3d5816f113101c60fe811306920d3c32081f509ea01c40cb84dd02ee1c6c07b80bd08ee055408c8435086604ec31381070222183c53187df052a1f7205ec4f50c8202f439381fd022603e43f08a63027605540958479103236043cd40f783ea13d4320811300e213740cb80bd0d5a05dc34f81fd01f20cbc71080f70f361cc40d588191b56202a07bc071065e07d427a8641022613740cb80bd0d5a38840bb871b0e16069409481fd06920d3c1a584770756055408c843500e604ec0a18623020e04440f0818d05aa204a038ca6b03e207d427a812903fa044c07c81f303ee20ec3e0847709d201c40e587e301ee1e720fbc1f103ea13d40fe811301f20d241a781fb033207dc38987170e4a1c7c10284e900e2344c3f0810708ee10d2102c1fd022603e41a7834b0f761eb423b87b514c507de09481fd06920d341ef83e10b6207da0fdc1f103ea13d4320812903fa0d241a6817703f61c4c1ef83e103ef16e40508d6b0f9e09643d941f383fa0d241a6885d0fae35ac03880a10fe20f840cc81770e2507c608984d914d6215a094c1130252136c447412981f2210c0948c5c839707f40898349069e0d2c6898313020e359c21a871b0e4a05dc22a81990c4e1f7a094c51d08e6072c09441e183fa044c3c78799022209d43cb41a38c7e188c08c412989ce078409484e90346147423981fd03e2218442e87910d9e18fc311821902321dec27b81f283e3139c0f0812909d2068c28e84730822104c44a81fd0f220cd4367862311121dfc70e863f0fd213dc08c41e183fa051c43a884f08221b3c43641cb825213a427381a303fa051c0f084f509f2213c3f38413039507860f8813b0faa044c1a78349069a) (ReplayFast.packedGroup 6 0x55413381d9023a10545a783010656388435686a11c6a24b208ec13f08fa134c08e85a6811b012c0aa808d082e095c0ed411d865604665a78300811b076409f847d09a6169c195824306010156185802786ba385c1ae8b4f0096009c02a802108fa134c4a782c91366105c16940558d9e0d72013c04b06ba0154046847d04c6253c09f8e6b0bc230ec19c8026811b098c510405580960d74131808d1cde098c27889db13e601544a7408d9296275c2798e6f13de01567248118804f188c0af8b6d16ea2dbc27880e10a1e127425089f3129e047439886af0cfe11741b8840701aa035c0128027011a015455c42158e3e065c10a435d8a1e0c8e12f80d0852324c432f893283cb0c540f2426d9c6a24c20f1c581033503ae13682cb03c60a440758cee85c30f5421a404b80962d3c28782e101a108fe2878999047d0b86170830b87620efa17cc99f0cbe2672170c24d0095026628780d08097012c17080990d9e0c0204cc92b00960b8404c82a98d9e0aa204cc04b01320b8417c82b706161bec36781d90646143415b852d014e105c0618b350b6a24ba191c6fb03b2105c19a85051c821cca185c6cf04cd0be636781da85c30edc1d783be847f2684018899a8133026411f82a994b619a452c423f81320edc1d5804a844b0c2c2dc863f1c6a02a434f86a50c321bac36982248133012c11f80990a160762133c99d0cd2265a04cc04b076e08fc1df8505066a195c3118c8105ea0cac1e18375042e084c29680990656282c1708a81027a38dc20a835d05cd026610b8c810a0a0cd432b862307860c3c279819911d2191c31f85b9061619a454a8a090bce31fc09e86ad05521a8433c833d1c6a099c49682f901320274191437586ea095c4ce43758cd20dd21e1c4f3078627ac08c8a0a878713cc3348a09023227a21dfca830cd22a12154c40f05510ede1d783b18cc6197c54043af84be012a1d5c6cf14b90e4e6408a0886eb095c4cb42e195020904498423f84c6012e025836505c1000e2118e5d0bc2140c1bb8e8d12da08fc60e800282eb0f1c0ba4011891a00420f9c4df03e5012e1e7804a812b02546d74173889e05ca175c64907b508d61468234805713a401540318bde00c205ec3b101790a6e17e82ea83d70c243d140f789ee18da02ac38f03d5000e1e680028097012c20782e10cda292402a82e10cda143c14688f1139e259c0688e5d0bc230ec07b8a0a80ab0b840258415082e143c1b1866705360154541407d863e0c8449e405580fa38641bb850301b610140e483cd08d201542cf828486cb19b452d42e19432012c20b82e1024f0984164400386ee140c0eb848d00ce000c093846c86c7385c06842e1882a28b2025c04b05c20d8633689ce85c326cc025c3510a1e012c068866d11e2259c640831f0cda0a3452d8a0b09a604f42d384871492178461d80f792da188c06480f684e30b1417d8342809724a41a888d90a1e253c068828d065632041b0819d13e604f42d384871232284c21184ed05c2178461d837703ae09c41e68631080e18b402388e701ae158c1b1804a86c3143c0688c8106a2253c2798a19051a236451889f3122631fc35686a11d2624fc12d82c886bb120c2d343518a1e03441a7ce1705190d3608689d486630cc42de434b82662d52138c64b04e10d26478865f11e50d164e8865f139d0cf6521866914910cb6525865f14910ca632f8a5a812b0cd404a41f583ea197c478848314cd0c8e1bb8c7718a50c064e7866913990bd6475866911e10b9e533866914c90b863238ae884fb141413e42df8a5e312a15bc251056d086e01f803d089101462818050812f143c04b8a450cbe291a0bac21b1b4d058e0b18ab3159205d456842d5817e3a2a169c4f30d561eba167c46718ed0b2645782c18cda230215bc25505190aae1d4839d15cd0aa624385a685170c84145429b8cde22ea147c5e90c610a361438a2d0cd228c2145cc2b0f5d0a1e336866f150101f60638e190c5a01f2142c3bd007e0f0a13fc503187617842328cfa84eb09d470c41dd83ba259a13dca19014a244a13ac4690e95027e24a809e84e709cc13a8387163d09d65d783a1159909ce5cf8ba5072a2b2a122c2bf10a508fe2f08cb8813f0ddc04f41dd83ba255a118ce5d05b508b650582c311e108ae4ed8a310c22287a10ec21d059908a645a88c10c2222aa10ecd91199d086e2e285bf008d07e6191832d065107de1ff8470829705440a541f591e6120c53441f194b629241ac8a6683bb18444a0414b829600920edc8c10cd222ea0ecc9670cd225920e2c8c30cbe23020ddc9690cbe259a08ac14b022a064204fc09f02a239a20d9c1b3118a19a445f41b38cbe198c45e417782ee23bc33488f482ef197c33188ec828f237c5364071802a0dfa024c6d105f60c7c10981d90605001e0ed81dd000d00865388021009209340fb8049828e29ac0bb8021116e012412c898903e2294a024c177028e012445b807114a602940fa89bf12b2033c0e284130a3a126c51c4071828e00840248177034a06cc1998501116e1e446e28df3140e181c038851d136e3a5c18880c303762c920bbc91f1b06051a010c147004205dc10c8a2082ef288443181be8043051c02481771442086c10c84ff1ae2385c45b81f9093600844e0895b14a628ec06780a5082607120fcce6b0672)) (q (ReplayFast.packedGroup 6 0x276a10ac42104290aae129899c854f0974130828c81fb184407e42a3942619b452441f983f226d419289f6853313441b0429186420d0a11fc3b7046908e61df8912818b1064062420789ba3a6a0a3c901028d00462278010809709dc025402782ce009a04fc503013d07de28181f6840b11cc15541f586ea06320f4ca1f06b2284a0e7c1531871071615f8a0a8383184452d414988ea2992012c149004906ee63a8450836724cc313890c835f2674336897882ef081468f41559446050c4fa4127863a252208bc98908ea261a082c0451b21025604a88d8809f041413b804f0a1e045c0bf80d0822f041413b824d009d016e02d88e0820b09dc0278b4f061503e64968669126103d65048669141503be18482a7138903661d08ba280b7113c31c8001035e23ca023c59b0b3e011a027c04f00b60d2436782f480b7013c187833100b5025e187833080b7012c1a28031009e016c12f830a80b71b3c013844f020a04fc04b84eb066a191c013815f151a14241e38daf0bd2179c02d8656812f0cd419582e701f20a7a036c6470a12102a027c04f00da025633688f0810b1784203406d91b2013e146804b068a00c4013804f00da0c7c1ea8e210d5a1a84042866d077e3a84533408587aa009c23e8d31020e1ddc336850f01a20ec4116404f809e009c036c44f0a1e0a3c068404f87aa0cac50f829f0c46143c61d80d08097012c008804f04c60082025c1550023013c008804b04c60d14018806d0d9e0adc0e286fb05f1012e0278011079e02540254011802202140278345012a025c06c8263056e34cc279829105f2081c0e240978d9e02566cd83350615004602780850022098c1a2832b0616012c62a8c8105ea025404b82e6812b025432384eb00fe03d4687409789e6025c334892d039e282204bc9311416203435686a104ae0a8a008c04f068a025c0258345065613cc3678117002207141a4832d019e03ba08bc6cf038a1b3c08b84d509a2299a08bc4f313261ac436d82b7019e012c19582f903ea332c1ee85d31d220cb204bc117056e012c19584f302ee06cc4c980cf047e1ac410986db0472174c748809701df106c0774117856e0cac27981db04ce36f44c980cf042616da082c06d03b10216027803103b200c4036c6cf0375013e02782f31442013e027828d068a0f6c036866d02e2021415b899c810b1bec093406d87b6013c146834502e20214036825b02e2021419584f30096041428780d1122625e471a869f1852070406485e11cd630ec2a38de11bea0bc4176807b079a158c08b802503d20a62042c2b705d501b60b8804b020a048415b82eb1b7601b4042815105ae0632175c9790df60b22027c04f05d60bce3368a7085d7013c510428f8bc239ac284800f19f6194c19c82eb1cc9013e146850f01a2178461d8e6b051e18b4179804f079218142ce807a87bb106c16943db80620f564a7866d12cd0d86240841b0a250d161a883010d9e0d121a8c36113650d3e4e086390002274431389ac84d719a44f540318062142c1ea403184d622ac1358351069e276c36789eb0a1e00c44f443d584d60d444ed434f84d627b432f89ea85470a8c4ce426b87aa0d3c19f826a869f0d3c1ea43d9944211ec50943d581320ccc13543d382e6282a1e8c6271159004600881d6878719b44f543bf8cda24c21a8c34106a107ae10981ea876f178c06843b1867239ac11a436586ca0eba1d5c3070c22136c1d5842108ee1da2110c3070c7e1d9411043af84c208d21d5c61110f10ca6155832880d301a42034375801a00240b2436584c614f2155c3650556067a1b2c39707460e94575432993a62bda177c25304c214b20d3c1a714d9051e0b381468583002409741479c9e051a154c2ef10690a1e53e86390c2a00020d3c47f1479012635089c5034e12a4024412588f229da02dc74d00b5045e08b8125004909b66148e60835f189c469406f8f9a036c03784b7198a31da053c1af04be029a112c213044908563088436835f029c12a88e5014e06bc46c886303a323cc33088f0835f239447881af11b2198447941af91ba36d446788d9119a16e401b88ca8153138405481af12c5067e5fa8c07073e2be20cdc8c911aa044446840f38ba22f2a053c8e511ba03cc128852d11e223ac2d8865d033e029c6da88f2814f030c590819b014e0294463419f849623cc6da88cf119a0904465419b913602a444e40f391e2236433588ea804f03cc013817186ca2862079c027055203ca08ec141027e250a04ec09d0d3d03ce01380d986522972013c027050e036470b80270cda259c02580270cda0364079811d14e226ac61486f70cda26747358b4f0672273c11680f6823b105c12d82c081ef0bf460040f389a629c407b896681b303cc013405587b20f4c0e8402780aa009c146409d8e4a310a046c69f042a1a8a02ac08d004e012c02a825106160c4c199819f018e386439f81030b0202740cd4055811a009c269804b00aa047420a866904a20364278847d0a261cf4350826d04cd0366010898b1242036412089c2823b0234013804b04a20474278847d09a6099c4968e350d421cf428984170a16076a08ec50b004102360138055011a0a340ec804b02aa04fc23e84f306260cd42848b4f0cae0c041a3862306560af414f85db02e20b9a046c055004e143c11a808d0096) (q (ReplayFast.packedGroup 6 0x414123807d024502ee05d8966824717ac091866b139e04b61208a5a8247065c54089cd044a2962082c4ff19da218c28e8da91ae2133c03e861b08e6048c52d8a67020a2922091c1970296089410a8a50823f27ac09688631b52269409489de81fb242407e8930822b24c4335892c81fb13fc28e8da91ae2186c239891b123a03f448a40a98152086453840a98152140430d806f80de146a054c0af022202a41278154815337c46c280a880a301444b340a980fa0cb428e8473022a273c53382130f1202a453581c0822b085407f411192661984498410588420442057c0af131229c412d81be815f02bc05cc00706c902be155866b017202bc0828115133a096c5404115822a13fc6b8811f0246261a0a5c9bd02471474308831c823f13fc6b8851d08e6085412d8a64822b09845414105925a096c47f40b992de27ac12d812c815f02bc330899c815f096c3288154813f00ac010879f013e083c04f802b004202e405780d1000e320415a820d000e067a05cc09f0b42040a04fc0b90416027c0158021022a02be0918ccf1ba6123c16680af020904560688007022a027c2e880ad02ea28f208ac15d017200ac0108bef0206062413f85051b9630ec2f08e6b08ca0bb461081b11cf21032057c11f031e1664057814a813f0344015802117de14140818dcb0bc2027a05cc02b0042054c0d7817709da048c2118dd3091e086c10e81150322054405c417781a2001c05685d1005605dc01041af8126054e015802102a6123c0688007015a17440bbcc8102ed054e003802b0042064c0ca815302460ad40cfc5d1015a2e6a0bbc2b5173505d60ba8177160e0e8c57e417787520e9460741759606305c1d38c0a81b30ca410280d9033e0e6c5fd4171800e28f2034cc5b00d231a20aec02b00421e7c003815d04b214f20aec15d09d200ac6c3802082bb095411a402b8056372409340fd8842136c07e402b9b0600aa0aac15502ba19ac3308a8282bb28b432e8a3282ab2a045428665146100ae00389e502aa00ac126810282ab012c0158103029205520abc0071405055600380d1047e1954501827912bd05261d880d08287001c4c84135800e257a015cd83005504b633589e8805700ac08b8127800e022445c4117800e2792083c9850b6616c44be402b9b0600aa07fc66114d100ae003802b089e03fc0818e17005503fe500828681eb001c09a40518cc225a2015cd8300a200ac1a080d0817719ac4b240519b6a001c4af80f50056032c0038341060e09dc4e380ff07620ad2015cd830056097c025402b8056040c07a89cd1b6a19744e8402b820600ac4b280f50cba36d44b4402b822e040c08381b501ea01445328a6b0055014607a80511ad602846da81b50176197453440bb8c22136c05d865d133d02ee109835e80a306d405d805114ca00ae6b580a10626033c30884db14b200ac521847706b2104c25886ad1ace285450440519ad602ec0508db50656033c32e84f700a22972083c10718ca0992090c9770b72285a08cc5b30b6225ca083c10301ea099450f8a2d09d20c646108107017628642d883ab0056284a08bc10301ea36d445d865d1185040e00385d481ff0c7c6158d1e81f3001c4e340f59b06013a066c00714c1032e00388b88133001c29e40518832315a027c00714f5012e0038a26806305cc4a340118d9a31ea007c321024d001e018800701960f52003c00701960a32003c00701960262003c2b7169e0a9c06582c9000e0afc279850f009600441a287af0d5e19fc0278511082e05c428485e118760a3c1d883c719f6003c31184cb0e9a0dc402c845d11fa13bc0a18421047201444b8404f854e032c1648007068a1ebc614873b057e004402784f3019a08e4090831701ea028409681b9099e13bc28981710df6045a07ac2a70196079c16440cd854e032c1648007068a0afc0258177035d032e12f830b066a032c6cd804e8197097c003826a806300c4003c0cb000e0c2a065c00706b902560d9891e80c70f44461405182ee070c3a889a8804f018c0ae400780a2143c11a8b4f04ee0254081805101f20a9c0ed80c70ba60c0401380f5000e0adc1334007864a09a418281970386028c109869f0d4a1a9c36b86d30966190c3228ccb046e087c06480cb019a07340f681c9000e04ec07f402784ee0254081805101f20a9c0ed8e19018e16047388c810c5e0bd4010802708fa13c426b841b067a046472281750b5e07ac1334119854e076c17a847d01f213c426b841f04ee04cc0a44095856e01440ec826702320a9c0ed87af019e0cac35886db1d0e332a028c6cf1c2e014404a82a70592009c1ea84f3169e0d444c986ad0d42055c11c84ef1cd60f1c17689bb036d014670b82a70592191c28783d509e639ac5a78c3b07620c6c1a88623132630a439d81c504420a8c20d8299143e055415b805112f21bec0b8415580420f640aa82d284430a9c16483d50a1e0ec45a78351038a13cc4c989f304d21ab4735831b0bc206642d0860504aa16bc4bc8213060628c42548220838b19b417d81c5051503f61ac80fc82ab129426a81550d1d0cb6320863f15090b9e0c085688293113c287849d029209dc17a85d105ce042c5b18611150109ae13589e8863b11cc3c442f9806e2742179c19b05d60d32088c11106b230bc6ba42eb8216043c48742bf8786) (ReplayFast.packedGroup 6 0xcce4f0810d12150cc66048c03140a2e1214dc259143107de0fb891282a3054448941ad853606b45d2828f175d06b616982b5173d03e63b580f88217042c0d643298172049a14dcbab17420a6c5dc41eb83d60642192c44318c507460e888d885172cc4555828b16650bae5958b3305d62cc2015c02b00410c7e5dc82f317410c7657a828f15f90c6e3a68c4c862f13f404d8cc51a21026e27e8621013632a2189c3b506250c561e98a848627162c15c43119b0602e2096c99d025a24c2185ca6b01710c262c1840106fe0c164d880fa837b147405c40b189ee04fc6148725037a115c06480b08153124c05441d985fe07620f1c1e30b590c0e33588c086030ad45db42fb87020d6a17ac38106e500de1cf803685e70e8401b42eb873a00da172c413006d0b8e20e803685c30e6c01b42d3873200da167c3a5006d0b361ca803685970e4401b42c1871e00da15ac38d006d0abe1c5803685570e2401b429b870e00da147c383006d0a2e1d4803684e70e9c01b419b874600da054c341015106660cc819a845f0ee411740af868202ba02bc057056909b6070809e83f326bc0fc423380ae0ad4363874f046615d42d285dc811b13640464263864a09b212cca5d0cc2296a12bc015058109361cb8036846b121401b420582ee0c9c51682c3040a24b4082875514c9026604c8176845f029c24c804c832b13ec145407780ee00da0b1c19502c6029a06cc0d9078a00da110c411006d07ee532810d125907de0868a1e83db119c07741db8aca326a04cc5ef046a17bc04c41ad8112045a0ccc167055505c623c8a1e80c7018c45b41539182230c33088ae828307dc45040ef878209cc01b40db86b200da04ec45d0956116a037c09d1d3d001e2508007173100de01b8a4b051e05c40378d83122901be0378a4301b609644bd40db81b6028c524830d09c601bc5218037149605c427e80ef146a1f444a881ad0d3e30a42ec876b019216ac4dc40ef81b6028c52484e302e216e407789510666387c06e84e5137228dc1098db903b627740868d9b11b503be0378a431492036c01b8a4b03f609344dc40db916203bc037c037149619745244037806e036c03788b081df098c52140db828225ec06d80ef148505060a08251142503be07781710282284c5248db5122a00dc3b880c9177a174c1f4815281df05c45248db5122a138c172819912f6028c2d980ee833300dc0b881411426298c3c8833f0622090c1a389b9055e0c944fc41419492036c3358a4281b7385c01bc0db142600dc52440db81b625ec0b88db5122a07b4117403781b625ec0cc8a350b7205c43358a4310c636d44dc80371229036e1298221122a06644a881411426036c117c6cf148508866da817081b7066451a895101b622c40528a491d261a94348820302a5036e12b80db142507b60cc8a350482054a0ccca6b02e1054e5a789b88283054c458412582820b0c0924153868228d40a98915033208845218b4f03d908860a98915146a08bc0cc4153844205c41a080e1023e054c053428f8ca20a3a110c221053639bc525429b8cc229220a9c22102a626e4117c34102e2218c147415393f20d040b88153051d06660cc834101c206946bd869f0d0630a44dc80cf0ed6264c1178a4b095e39bc4fc829b04aa25ea164c4e10e3a1a8474f810d08f2108417182e10ddd06c607f8a668353030c587418f892614720c4c9e91502184453241758e96019c39f415d82ba06a417f818882bb0bec182818e809305d4024815c835f06bc0d4818f11c606c2162c05718660ad2024c19705f6028c0244223950635fc504411d844604744fd42bf92d219744b340b58a5e02d215bc4e7078e2bc215ac57519ed0aae17982eb12090a9e06181bb16390a8e085810f123907b60f68a1285331394260428f942629243308a4a851b32e462e428b8e061462117c8b1146a2454509822f148507de45782c3115901ee32384c9079601ec0fb42878c8e034213fc36301e909e61658c4684d729c46648a6684d319ac52d42678c8e0552132c4b9085d093e5b9824f15a9096e23283ad1bed093e0b48b5284732dc40b48b508297052c636422588c614da111c11d027a254a110c0db1485087e25d84c2843b02bc115421b9b92005c05340eb862a03aa10cc92d040b360c0bb40db8cd62922037c17101b601ba0f6c6651495036e06d851c83d729ac05341e786560a7a0edc3090daa088a0ecc419105507362738d9e834702b40d141c38206034473781270385072e02582c5022e02241d780ca834f13dc09f81ca800f001c0d340a7800e029a056c0070159071600386d88213001c08441c3800e0ad2044c007011106fe0038e628373001c72f41b7800e29520dac0070ce106ce00389f08363001c50e41af800e25320d4c00713b1067e00389e68323001c472418f800e24420c4c007120d05de0038a7482eb001c4e5415d800e26520a9c2c3027a0c8406781a882a31984499414b892e355200ec4ff0a3a007428d4123969e055208fc4e9187a027a06dc4fb0f9a036c167851a80df14040374055821a2d34545810d09ba11e421084f70332023402a80b2807f0da46ad803f1555041617f8cf91d4103f60038926815f02e4054c0a9015e183407e895b123e278c5388199064219ac53788631b5227041128a5281fb183427f80fd023e)))) (q (q (ReplayFast.packedGroup 6 0xec4024c04901960c8c07a40498a160342019c049033d007e23c84dd021a108427a8197027e0cbc00f8a29053e1b9c35686af0c4a1a8438e80750cfe02cc21a817908ae0b242aa803305560bec041861280870cbc0d3403981a2385c01c804f001e008412f8053005603f41d8812700ba010c08b405d824e06bc0d940538072003c029849d024e068a02cc4cb0e9a173c1e38cfb09de0162029c147032100e602783290d9e397401c819100a6003c04f405381fa045c0258043819a09140ab4039815a17440e5816704622e6a01bc0ef042201746aa4029821603f2012c2e305ca296200ac56100fe2e34106855f0ab615742ce859f0a56009400a8098804b2f9c5fb8c110072083c10080a915f62f5c1b880371c020cc200ac55b0abe073427e855d0ac201fc5c6820d0b3e152400a8aa1153e2fa45ee80d30072003c107820101aa2b845ea83b300a62de40148b59004a1adc619804317d608ec232806b016a1d340e48b43053a0d4c19c846b056607bc1fc82f70876078c11480cf03b900960078a9f1542077c6488b29042e010406185ed15520304274823d079a269a00ac55b0abe073427e855d0ac201fc5c68549001e083c100818f002a077c6a18c91166e085c09880c2802b157c03f8ba10d6e30cc35e855b0abe07342b0807f171a08342ae859f0a5e02dc13b82830502009457e80b917b22d841d98081170e304c0b6823b08ca1d340538015001211ac24c8af3023e04da05bc7570dd2156c2af81cd0aba01fc2cf852b016e19340128afd01722f641d98b87054205b416340b783e210b422384991992148c0538afd02da02da06bc0c303762c8206acbdd17c600dc570409181222e82069cbdd17be083c1558ae08177287c533866b14c902a60548bf6805310c40b4802881732bf401b8c0a816f2e1c4c780248153300c1558afa81232b3c1558baa80ff16742cf80a9012201fa058cacb05822e7a057c2e115a902462af859d015202440bb40a9801e167c11082e31166167c17180cb0abe02462ad81cc80ff2964172800f117501f61398223009a3052017c335005e2b2c1698ad2805f09cc0484017969a2d441398ab280272ee411c82c108ce2eba008cb8305c22dfa007c25d04a6003c4bc8261048e28b44d98311122609041858a18801f0984007824700fe00bc3288013028a01f4057801704ba094c5378997040a2734504821301ee18cc13e86f70ba61b5c665823701a6004203fc14504c22592007c33d0bde094c05480b70c8e19ac17e80b1015e051405c8a0b12ce003c1238291139e1bdc10982630192360c0098253025a24c403f810514cd02c605880b7802e02da058c66b0cca32045424011800218a42bb80110eb902be05782610162005c53780b78cd629c2058c25d00260b0c0b3815519022824335822c815302a44cb40af84c2091c12e8a2d136602e4535825d0172094c4bc801714422864120891309d2332417481e9044206ac5d04091974a0b8418f401784c2005a033c2ab1701005e0a2801704ba008e05d894e802f004c12e80b9004628c404880171226019c0b88a1f084238a4058869e80cf1d5405c401781720244033825304ba008c4bc8a310b66004c00b80b7167a14744ed8573064a287a048c06704a609740118979017228646c189130482048c4d940238642004c4d58c290dee09c4033813f02ce097412980b9012202a417e866b004604540aa89eb045a1ce47138e3708e6188c34d8a66815319ac4ce4091802626ac35686a100ce094c05c866b133a38d4535826880cf004c12e8253017228b44cb821913561ab43508e3514d62962009c30b002500960ac8c0515fa0aac5fc4013802602e4053826101220b44054821b037a126c24c8297004a03bc1008121093613fc137833905ce0682012c0b90936024403382d10b1602bc616858b0172094c06b837f09fa03ec2c380d5004a0ae206bc06b060902be12980b9047a13f406b40a98172147400980b9014e024403380a91b0602ba054c0b9014e126c009802f1c4e13fc6b882d10122098408c80a9045e052c0c682b1042102a60488261017235c4156811880cf124c0e7402f84c20482009c311014e004c0de80b90926019c017825d04a628c44bc85b91431019e05c84930932097416b82ef043a03ca017c2d7015d004e05c80a7028a094c048814f0152126c60f819302020dd40b2801300ce36dc01740a9829e029c05c80a91b06058a08cc5d104a614b412e8119045607e20b1c09104c202e412e825309fa035c184837f0b0e0e140aa40d78012035c07d40a98622051405380b9029e02440b1849903ea09840778209063603bc129852d0172126412e815509fe353c32982f105da15ec6a382930152087408c81591821058e0a780a7012202e40a2819302c604040b280670e6d088e17082cf17f907e65ff8b0b05c2304207dc0fb061227220fac369055a07d20c7cb8d0dba00e4573415982b22fc41608aee82b30b8418e414f814e063c05c414584c20d1c0a780a7028a0d1452c822302b2097406e860d03f2094c19b8a2c829f053c1114337932e258c1618a0884470cdc13083450c1a075611181d4868f1f4405c414581720514306825d0222244a1a2c60d06790cfe1668ace867b17bc090c25d02a9046612e82531462046409041e383c6195a19ac31f159d) (ReplayFast.packedGroup 6 0x48400b8065001e00ac0b3802c802f0484662823d0c0a0dfc29a852b002e000c06882550b9d005e09080c102ce02f4007802b0059000e00781210056000c00b808b02ce03a408c80350076018201accb50135000e00b808b01820484007823d0056002405f83ef12ea000a00bc017007a022c0508121006a00bc039818b03060ed401d806504be0c4c61d8001001e046c0108053062a025433a811e806b03040908167026a1c0405e8071033a003c0164017811603040908167035a040c0228c3706da15ac07380b50002005c5d98bab171602bc0c58183030e2e540338b4b054a00d200bc08b035a040c0738121018201141b680b5000230dc007802108a6019c0c28183030201f4057801717722efc6ac8ace8093012c024812e8097012c5d64105816a39bc3a640038b86000a071c601020902460578126805b00b40748134805b00bc11e802d01d200bc05680bf01c622cc00c85fd01fa1022030c061012104de2f08104811b11e404640b181d204c2057c0af058209cc5d7400d809e01c47048d970162003400482248167108408680b309ba30ba093cbab067e2ee2085c00f0041019e5b58b71056a2db2003c00716fa019c5604007800e0b041708b7a821307fc154869280fb01f40848bdf04e62f82084c2cd05822f92065c0ad080502c61f2836e8023049c00882f304e62df2003c007157901fe03f88c0815f2b4c15a8acc80fb2b8456f82b515c5018605882e1051e2b3202bc0590111004e15183328017002c56a82c11775002e5d8800b002602bc57d404185360b940a9401380160b845dd400b952a04dc009800b008e000c1e380ad009e07f42318070801704dc0058013954e2a8c2af806080172e9c0568041026e2a5402b800b02160ab40268c0d059e01f4009813480172a540e9800b0132303426682cf0872305202bcc6d008204dc1fd83f90196162c0e9800b181a0b3c60a84411a962f4c5a28c1917b6306c5b28057186a0a22065c4bb008204dc1bd8039140a032c6a58135009a2d940b48b88808304dc5768b050abe01041b3836b0132002411e80cb007101062af8a89152a0104084804506da10e4023413782862bb409b8b0103362bea09bc13708ce05146a5824f0269051609b846115122a54084413795122a5409b858b15ba2a2454a8c6d1a96074c56d8ab70132110421c80ad07fe2c2c2668ab105120fe435b82c51611050e1398bba826f01c421c810880e30104084804506da14bc295807106ad04d605380c10172074a098c3bb07e104be1808bc2820702640278d5a803715fc00d40ff81fe040a096c57b0035049e5608abd05a62b0a07dc027054d034e59682d31671033606d823517e501b6066806d01f60ef406982df08d900d601a8d6282470c0c45d41218172022a001c1cd0005047e18b80028137026c001411b823e000a08cc22f0005045e0ca800282170a640014109856e000a082c28d0005040e13580028203367400140fd843e000a07dc2650005007600e800281f3186c00140f790be000a07acdb500050016002800281e71d54001407980f2000a074ca6b0005039e676800281c336a400140df9992000a06acce70005034e28f800281a3318c00140cd89f6000a065c48b0005030624c80028173124c00140b78922000a056c4fd000502662728002811f126c001408b8a3a000a044c51b000501b628a800280b313a4001404f89ce000a025cbab03362eba024c2af05962ee2023ccbb000501067198002807b0d5400140399916000a019cc5d000500a66c18002804f009404c88b2803700542d140038006003c065400b847a002468a4007851e2afa001c0f504be00a4105827f01ea00e4003800b00060342005c029000e022c047803d01ea038401c800b09da0674019827f0322070c010813f16ce009c663801b084e046c675831901a201b4060400781c200cc0c881c3000e03840e182870016067407a8039172e0b9470381b6807b09fc09a40298066064407a8255005201dc2d080f504fe002c0ce803901a217842848c3b00060ec402c860480530384019808903862b240a482da801703840198089032203d40148047001600f4020804901c6095434040498066022400580f5032209fc0708029008e00f4097824911ad01061058046807b2d3402080e101ce03a459d8b0f04aa0cea005c033032200a4070827f01ea002c004803d0096023c5a68ab301ce012459d404b81ea00cc0c8827f008e00f401480770083082c559403d807a0104004800b01c2038c024c24901bd011e0198191005203840e18b49008e010401e83791631011e019808901c209fc0e1819100522d2412b861f16ce012402580470041012e07a81d70071012607080770f9100ce044804b01ea09b407e8033009e03840e1815d00921be43508255016d01260248343047e06e2019c26d02ba03f407081c301ea00e401983b1009e06fc1a186f90d4235ec05b80b91c2900ce13680e102ba03f40e180f5015a0d0c37b86f9185204d4124825501f200ca05cccbf036d02de7178142815b0714024810881530afc4b24047827e04d201bc047006d020e0708d830105027e210847902f9026611080251175020e12f810281030054626407f8cba097c45d40638cee193a02ec3271c79014e31c80630001012602480530d9e014c285810280a7)) (q (ReplayFast.packedGroup 6 0x2c74032891c8017004c05b800501d200cc02c80150016006400780108017004c05b8005014e01dc01280f302620ab4026800b156a2be42fa802e802703dc009801b00da045a009c047004a03cc01c8059002a004c06c836f1ab6002c1458065009600aa009c0470072005402c804906fa009407983f1024201fc00b80a700ca033448e40018002004c016408d98fa00b2033c00100cd00be000802e804f000401340238002008a00dc001003502260008d6c810f0004054400f801e0b52042c0010175009600080250059020e0b7802c80ef01dc01640818002062203fc00f1d1501f60f9802c80f703140164071801e02aa036c001010101ae056858880cb02940164061883200b202ec0011411016e00089cc80af0004540405381da00b2028c00112c9013e0008a2c808700044f440418002265a015c00112590086016800f000200ac4758b4f1502273474980cf06561a7c6148e2100ba0e4c010403f8002003c29680d6807700b403281d903ed00d6000896514ca24b400f8a82805b003c01a807f005900d600788c3001e000401680f511462d3c45480e9116622ec1208251114d00b600788af0002003c091401d80020752008c00100c10026015812a800f0bfc092400382aa000605680570012097c00188d90012097c489825f001228c4004825f01e607dc056800f0012097c003801d000603cc31f8c3f0002022402780110156029458e804101ee28cc50f802109ea0232000c0010012097c00389f3000600b413c80ad001e02244bc804f014606a2016c133033217441158b54801300b40048e6f068200d40148150806b02b40168057126100b60048e6f005900c605680890116026403d402d815a003c00382ff034a0d04001832d03a202240458099009e11cc12c806b1aca1a7c614825501862c7417280f7004206c405989ab011a0f5c02884f501ba0be44cf40098002002401d85ba8013095400380290002002401682e501d227f2016c00f0052000401a8b1c8013003c07480c2800f003c00088ad001e097c0038e5d02a5001e007825f005a054a000c25f001e0a740008007005a014a003c0ad001e000400188a1053a050400380571145001e00780df116a22bc0868ea102a61a8c045807508e609d4038817a8003003c14e80030002236400e8a33005205cc01080df143e00cc027827b143200c403b80db05ca00fa000c0030002029c07081d080030b0c000803b01c201dc00482e5172e082c5674001815a015c000829d000e00c605b85a106ee00c2003c00f0002037c22780770066013c003804100d603fc06d803f807e2e82000c00f053a000c010802d0c7205cc18a805b00020b0c01480950b8209544cf4031850a01b2016c0030061007672480030076022c00e800108ca04da009c04304ee00b400985d1005604cc5aa81c1031210645a6404394ce00b6021807d005a0944083402d89c6341c3528691060e09dc01680150312029432e8a69169e26f41018e130d1a255a03ec91d0087184408782770ba200ac1a5401f8086007a03dc005093d01c600788ad027a2292035c0a5022209ea013c2ff004d01a621084dd013e04340b58a3080cf0454489406382c2081a018c03b003900be0fd88ea804f0c345174015804e08340188007001e22cc041801114b2005401780c31306028c58e85f9164100be0088a59005e19f40034031800e0044128852c804f001c1288007001e22cc00a801114b2020c29680c31306028c3fe4015800e003c45980831235004612f800680131b3c003c00f004e0a6c70b80110536009c0068009010a00ec05388b300ee05fc47b895d11ae2a1c68a85e11cde056c00380cb1972047400a807a802322cc00480270536022c008806b047630ea008c0090766009c14d8e170afe00ec00680a700ee05fc32885e11cde30ec03483b508ca047455d8aad158a180c119800a80130a6c013800d0062003c03180090226031a004c00d004e0a6c00780a70062018c004808b007639bc61d83b508ca047400840098076178461d86050116309c004825a80c7018c3a5817f007602142f0895d184e1812031c17f007603bc0428e1711ed00c6007803b1c2e022c00e80df19021b241b48c8f03d900be52e865d14b5009e52c8269143100360458005811e03040068003025a006c002804d00620182006c027011e000c01582670062030405c8091005e074c056800d152209cc5434027811e000c01582670062030405c8bb9001e009c549809100c600ba032c419014a03c451240318242022c049803100ca083c0d64065818202c2018c087012600ac00182bb198a39440aa402b80060484045808f0056003c032806100e6060c3b78067041e06b415d80e90272009c01840678116000c047806500c2060c16c810880630d3c02980310eda13dc27c8a728063256c018896880cb022c060808f02ce03a4032406180c2006c0174065823204c409a809080c702b4006402b8242018c125802a80c703a412582430006022c04780fa809716c4498404592621974499403d94d21974533403b9cde022c05b8c3b0996041401d825501c2173a01dc5a11ca500d64868971014622b2016c4e300c5000e07c8002802f0bac069819b049a2cba001c08b002e030400180fd005a00d409881db009e0fd201ac0e3012100b607181ac802f) (q (ReplayFast.packedGroup 4 0x2140038023027e00440748623002a3764032805502be01c458940078002000c5a7806701e6021426e800503d6042c0748015011a00243518027009e015c02d871f00c6001c094808100ba03ac02040098002000c70c8623018e17a42f38b4f000a07ac08580f3010a11e403380690842043401d8065011a036c03080730d3e1a9435187250d221c6403a80530192072409d8cbd08b202740bd84ad06e20af403e8037146203941164001800a07ac079800b001203a400a8001002601140308065163a01e40a6800e8027007404b80428013001408580f3006a003c0228005021611e404384f70022007c3118a85042a0c340f089ed00c6283430780090529003e079803c801707ac005800f01d20052008c13f09ee0a7c16e806e801f00140858b4f0272188c008800f002624f41208251126d004e002810b01e613dc09f807b137a273c186806e802303cc481891d03ce23e2007c02b00420142005c1eb01e61dbc04580e9027611cc000800b005600bc02b80430bae0c3c15e8e80801703a400a8d27019200140188b4f02ea04e40358daf0c8e19441a080611722071c2bc805f05ea1c1c3b981b50b62020c5dd803f1212022411381e501a90016074800500b20402002c015002602dc00280a700ee002c079836f004a2b3c5d0800f01b6) (ReplayFast.packedGroup 0 0x1a00a400281eb021603cc00080670006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19406 : (runProg 6 (evenMask 217) (s19406,get4 s19406 0) p19406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h64 h80 h84 h88 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4362 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5698,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z2022 103),(R Z7769 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u88 Z2873 88)⟩,⟨⟨(R Z166 u20 20),(R Z4702 u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1321,(R (R (R Z5869 u60 60) u124 124) u126 126),Z1321,Z1321⟩,Z2253,Z3335⟩,⟨⟨(R u65 Z434 65),Z5110,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),Z6864,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2412 109),Z3639⟩,⟨⟨Z595,Z5476,Z595,Z595⟩,⟨Z1818,(R Z7362 u104 104),Z1818,Z1818⟩,(R u113 Z2612 113),Z4036⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4502 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),(R (R Z5740 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u45 Z2084 45),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z247,(R (R Z4748 u60 60) u124 124),Z247,Z247⟩,⟨Z1368,(R Z6504 u104 104),Z1368,Z1368⟩,(R Z2293 u124 124),Z3452⟩,⟨⟨Z497,(R Z5181 u126 126),Z497,Z497⟩,⟨(R u29 Z1556 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2490 49),Z3712⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5508 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1834,Z1834⟩,(R u84 Z2673 84),Z4095⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4576,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z5782,Z1190,Z1190⟩,Z2176,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z296,(R (R (R Z4901 u60 60) u124 124) u126 126),Z296,Z296⟩,⟨Z1416,(R Z6771 u104 104),Z1416,Z1416⟩,(R u109 Z2318 109),Z3496⟩,⟨⟨Z522,(R (R Z5244 u60 60) u124 124),Z522,Z522⟩,⟨Z1606,(R (R Z7080 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2517 113),Z3765⟩,⟨⟨(R Z748 u16 16),(R (R Z5574 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1867 u104 104),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2772,Z4155⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z5844 u60 60) u124 124),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,Z2217,(R u64 Z3268 64)⟩,⟨⟨Z353,(R (R Z5044 u60 60) u124 124),Z353,Z353⟩,⟨(R u29 Z1470 29),(R Z6831 u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2338 45),Z3574⟩,⟨⟨Z562,(R Z5305 u126 126),Z562,Z562⟩,⟨Z1750,(R Z7269 u104 104),Z1750,Z1750⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨(R Z907 u20 20),(R Z5636 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1946,Z7699,Z1946,Z1946⟩,(R u103 Z2821 103),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4410 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5702 u60 60) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7798 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z176,(R Z4715 u126 126),Z176,Z176⟩,⟨Z1327,Z6012,Z1327,Z1327⟩,(R Z2266 u60 60),Z3357⟩,⟨⟨Z465,(R (R Z5124 u60 60) u124 124),Z465,Z465⟩,⟨(R u29 Z1508 29),Z6874,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 (R u103 Z2422 103) 109),Z3649⟩,⟨⟨Z607,(R (R Z5496 u60 60) u124 124),Z607,Z607⟩,⟨Z1822,Z7383,Z1822,Z1822⟩,(R u113 Z2616 113),(R Z4042 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1133 88),(R Z5745 u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z2122 109),(R Z3022 u60 60)⟩,⟨⟨Z267,(R (R Z4823 u60 60) u124 124),Z267,Z267⟩,⟨Z1380,(R (R Z6716 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2300 45),Z3458⟩,⟨⟨Z501,(R Z5185 u126 126),Z501,Z501⟩,⟨(R u29 Z1566 29),(R Z6984 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2505 49),Z3719⟩,⟨⟨(R Z693 u16 16),Z5525,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1838,(R (R Z7451 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2714 113),(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4583 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,Z2184,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z300,Z4910,Z300,Z300⟩,⟨Z1440,(R (R Z6782 u16 16) u80 80),Z1440,Z1440⟩,(R u109 Z2322 109),Z3503⟩,⟨⟨Z541,(R Z5256 u126 126),Z541,Z541⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7191 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2522,Z3799⟩,⟨⟨Z776,(R Z5579 u126 126),Z776,Z776⟩,⟨(R u109 Z1905 109),(R (R Z7477 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2782 u126 126),Z4164⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4667 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2225,(R u64 Z3278 64)⟩,⟨⟨Z366,Z5050,Z366,Z366⟩,⟨(R u29 Z1477 29),Z6841,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2359 109),Z3585⟩,⟨⟨Z567,(R (R Z5311 u60 60) u124 124),Z567,Z567⟩,⟨Z1760,(R (R Z7297 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2557 113),Z3876⟩,⟨⟨Z929,(R (R Z5647 u60 60) u124 124),Z929,Z929⟩,⟨Z1960,(R Z7709 u104 104),Z1960,Z1960⟩,(R u103 Z2830 103),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4458 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1039 84),Z5712,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2042,(R Z7809 u104 104),Z2042,Z2042⟩,Z2965⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1354,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1354,Z1354⟩,Z2273,Z3395⟩,⟨⟨Z478,Z5143,Z478,Z478⟩,⟨(R u93 Z1528 93),Z6914,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u64 Z2452 64),Z3656⟩,⟨⟨(R Z614 u80 80),(R (R Z5500 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1826,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1826,Z1826⟩,(R (R Z2650 u20 20) u60 60),Z4052⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4542 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1148,Z1148⟩,Z2156,Z3042⟩,⟨⟨Z283,(R (R Z4865 u60 60) u124 124),Z283,Z283⟩,⟨Z1406,Z6743,Z1406,Z1406⟩,(R u45 Z2306 45),Z3464⟩,⟨⟨Z507,(R (R (R Z5190 u60 60) u124 124) u126 126),Z507,Z507⟩,⟨(R u93 Z1580 93),(R Z7009 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨(R Z718 u80 80),Z5537,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1848,(R (R Z7456 u16 16) u80 80),Z1848,Z1848⟩,Z2748,Z4130⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4607,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5799 u60 60) u124 124),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,Z2198,Z3211⟩,⟨⟨Z314,Z4980,Z314,Z314⟩,⟨(R u84 Z1447 84),(R (R Z6786 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2330 45),Z3528⟩,⟨⟨Z547,(R (R Z5274 u60 60) u124 124),Z547,Z547⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7196 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2526 49),Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5585 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1925,(R (R Z7486 u16 16) u80 80),Z1925,Z1925⟩,(R Z2786 u126 126),Z4176⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4683 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2241,(R u64 (R Z3287 u60 60) 64)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z5054 u60 60) u124 124) u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),(R Z6848 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2383 45),Z3594⟩,⟨⟨Z579,(R (R Z5451 u60 60) u124 124),Z579,Z579⟩,⟨Z1765,(R (R Z7301 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2579 49),Z3881⟩,⟨⟨(R Z959 u20 20),Z5658,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1971 u104 104),Z7738,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2843,(R Z4247 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4475,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R (R Z5722 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2046,Z7833,Z2046,Z2046⟩,(R Z2972 u60 60)⟩,⟨⟨(R u65 Z226 65),(R Z4731 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,(R (R Z6342 u16 16) u80 80),Z1358,Z1358⟩,Z2281,Z3427⟩,⟨⟨Z489,Z5160,Z489,Z489⟩,⟨(R u93 Z1534 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2484 u80 80) u128 128),Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5504 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1830,(R (R Z7437 u16 16) u80 80),Z1830,Z1830⟩,(R (R Z2654 u20 20) u60 60),Z4075⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4548 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),Z5775,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2164,(R Z3048 u124 124)⟩,⟨⟨Z291,(R (R Z4895 u60 60) u124 124),Z291,Z291⟩,⟨Z1410,(R (R Z6764 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2314 109),Z3489⟩,⟨⟨Z511,Z5229,Z511,Z511⟩,⟨(R u93 Z1592 93),Z7016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨Z722,(R (R Z5548 u60 60) u124 124),Z722,Z722⟩,⟨Z1858,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1858,Z1858⟩,Z2754,Z4147⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4612 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1242 88),(R (R Z5811 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2212,(R Z3261 u128 128)⟩,⟨⟨Z334,(R (R Z5009 u60 60) u124 124),Z334,Z334⟩,⟨(R u84 Z1456 84),(R (R Z6791 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2334 45),Z3538⟩,⟨⟨Z557,Z5299,Z557,Z557⟩,⟨Z1723,(R Z7240 u104 104),Z1723,Z1723⟩,(R u49 Z2532 49),Z3848⟩,⟨⟨Z883,Z5603,Z883,Z883⟩,⟨Z1937,(R Z7609 u104 104),Z1937,Z1937⟩,Z2805,Z4187⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4696,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1309,Z5865,Z1309,Z1309⟩,Z2246,Z3325⟩,⟨⟨(R u88 Z391 88),(R (R Z5070 u60 60) u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1499 93),(R Z6857 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2398 45),Z3615⟩,⟨⟨(R Z587 u16 16),(R (R Z5461 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u103 Z1797 103),(R Z7345 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2591 49),Z4003⟩,⟨⟨(R u84 Z1017 84),(R (R Z5669 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z2015 103),(R Z7745 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u64 Z2854 64),Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4363 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1024 84),(R (R Z5699 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7771 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u88 Z2879 88)⟩,⟨⟨(R Z167 u20 20),(R (R Z4710 u60 60) u124 124),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1322,(R (R Z5870 u60 60) u124 124),Z1322,Z1322⟩,Z2255,Z3337⟩,⟨⟨(R u65 Z446 65),(R (R Z5112 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z6866,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3642⟩,⟨⟨Z600,(R (R Z5478 u60 60) u124 124),Z600,Z600⟩,⟨Z1819,(R Z7371 u104 104),Z1819,Z1819⟩,(R u113 Z2613 113),(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4503 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u24 24),(R Z5741 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2110 109),Z2999⟩,⟨⟨Z261,(R (R Z4765 u60 60) u124 124),Z261,Z261⟩,⟨Z1369,Z6552,Z1369,Z1369⟩,(R u45 Z2297 45),Z3454⟩,⟨⟨Z498,Z5182,Z498,Z498⟩,⟨(R u29 Z1557 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2492 49),Z3715⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5516,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1835,(R (R Z7446 u16 16) u80 80),Z1835,Z1835⟩,(R Z2675 u124 124),Z4108⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4579 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1229 88),(R (R Z5783 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2177,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z297,(R (R Z4902 u60 60) u124 124),Z297,Z297⟩,⟨Z1419,Z6773,Z1419,Z1419⟩,(R u109 Z2319 109),Z3498⟩,⟨⟨Z531,Z5249,Z531,Z531⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7120 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2518 113),Z3773⟩,⟨⟨(R Z772 u80 80),(R Z5575 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1869 u104 104),(R (R Z7468 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2776,Z4156⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1247 88),(R Z5845 u126 126),(R u88 Z1247 88),(R u88 Z1247 88)⟩,Z2220,(R u64 Z3272 64)⟩,⟨⟨Z354,Z5047,Z354,Z354⟩,⟨(R u29 Z1472 29),Z6833,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2339 45),Z3575⟩,⟨⟨Z563,Z5306,Z563,Z563⟩,⟨Z1752,Z7275,Z1752,Z1752⟩,(R u113 Z2553 113),Z3868⟩,⟨⟨(R u84 Z920 84),(R (R Z5640 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1948,(R Z7705 u104 104),Z1948,Z1948⟩,Z2822,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4431,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7800 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z177 84),(R Z4716 u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1330,(R (R Z6175 u16 16) u80 80),Z1330,Z1330⟩,Z2269,Z3359⟩,⟨⟨Z471,(R Z5125 u126 126),Z471,Z471⟩,⟨(R u29 Z1509 29),Z6875,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3652⟩,⟨⟨Z611,(R Z5497 u126 126),Z611,Z611⟩,⟨Z1823,(R (R Z7402 u16 16) u80 80),Z1823,Z1823⟩,(R u113 Z2617 113),Z4047⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1134 88),Z5746,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2133,(R Z3024 u60 60)⟩,⟨⟨Z275,(R (R Z4835 u60 60) u124 124),Z275,Z275⟩,⟨Z1383,(R Z6723 u104 104),Z1383,Z1383⟩,(R u45 Z2302 45),Z3460⟩,⟨⟨Z503,Z5186,Z503,Z503⟩,⟨(R u29 Z1567 29),(R Z6993 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2506 113),Z3724⟩,⟨⟨(R Z694 u16 16),Z5527,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1840,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1840,Z1840⟩,(R u113 Z2720 113),Z4119⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4587,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1235 88),(R (R Z5787 u60 60) u124 124),(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2185,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z303,(R (R Z4918 u60 60) u124 124),Z303,Z303⟩,⟨(R u84 Z1441 84),(R (R Z6783 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2326 109),Z3505⟩,⟨⟨Z542,Z5262,Z542,Z542⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7193 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2523 49),Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5580,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7480 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2783,Z4167⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1267 29),Z5853,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2235,(R u64 Z3279 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5051 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1483 29),Z6842,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2360 109),Z3589⟩,⟨⟨Z568,Z5425,Z568,Z568⟩,⟨Z1761,(R (R Z7298 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2558 113),Z3877⟩,⟨⟨Z934,(R (R (R Z5650 u60 60) u124 124) u126 126),Z934,Z934⟩,⟨Z1967,(R Z7710 u104 104),Z1967,Z1967⟩,(R u103 Z2833 103),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4459 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2043,(R Z7815 u104 104),Z2043,Z2043⟩,(R Z2968 u60 60)⟩,⟨⟨(R u84 Z187 84),(R (R Z4726 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1355,(R (R Z6326 u16 16) u80 80),Z1355,Z1355⟩,Z2275,Z3401⟩,⟨⟨Z483,(R (R Z5145 u60 60) u124 124),Z483,Z483⟩,⟨(R u93 Z1529 93),(R (R Z6917 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2457 u16 16),Z3671⟩,⟨⟨(R Z616 u80 80),(R Z5501 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1827,(R (R Z7421 u16 16) u80 80),Z1827,Z1827⟩,(R Z2651 u20 20),Z4055⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4543 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5751 u60 60) u124 124),Z1167,Z1167⟩,Z2157,Z3044⟩,⟨⟨Z284,(R (R Z4873 u60 60) u124 124),Z284,Z284⟩,⟨Z1407,(R (R Z6749 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2307 45),Z3465⟩,⟨⟨Z508,(R (R Z5191 u60 60) u124 124),Z508,Z508⟩,⟨(R u93 Z1582 93),(R Z7010 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2510 113),Z3737⟩,⟨⟨(R Z719 u80 80),(R (R Z5539 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1852,(R (R Z7458 u16 16) u80 80),Z1852,Z1852⟩,Z2749,Z4131⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4608,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z5804 u60 60) u124 124),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,Z2209,(R Z3258 u128 128)⟩,⟨⟨Z317,(R (R Z4999 u60 60) u124 124),Z317,Z317⟩,⟨(R u84 Z1450 84),(R (R Z6787 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2331 45),Z3531⟩,⟨⟨Z548,Z5279,Z548,Z548⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7197 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2529 49),Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5593,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1928,Z7552,Z1928,Z1928⟩,Z2787,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4687 u126 126),Z141,Z141⟩,⟨(R u93 Z1293 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2242,Z3318⟩,⟨⟨Z380,(R (R Z5055 u60 60) u124 124),Z380,Z380⟩,⟨(R u93 Z1490 93),Z6849,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2386 45),Z3595⟩,⟨⟨Z580,Z5455,Z580,Z580⟩,⟨(R Z1788 u39 39),(R (R Z7302 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2587 49),Z3889⟩,⟨⟨(R Z960 u20 20),(R (R Z5660 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1972 u104 104),(R Z7741 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2846,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4479,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5723 u126 126),Z1113,Z1113⟩,⟨Z2048,Z7834,Z2048,Z2048⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z227 65),Z4733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,(R (R Z6343 u16 16) u80 80),Z1359,Z1359⟩,Z2286,Z3433⟩,⟨⟨Z492,(R (R Z5162 u60 60) u124 124),Z492,Z492⟩,⟨Z1553,(R (R Z6936 u16 16) u80 80),Z1553,Z1553⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),Z3707⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5505,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1831,(R (R Z7441 u16 16) u80 80),Z1831,Z1831⟩,(R u84 Z2664 84),Z4083⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1177 88),(R (R Z5776 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2166,(R Z3049 u124 124)⟩,⟨⟨Z293,(R (R Z4898 u60 60) u124 124),Z293,Z293⟩,⟨Z1411,Z6766,Z1411,Z1411⟩,(R u109 Z2315 109),Z3491⟩,⟨⟨Z512,Z5230,Z512,Z512⟩,⟨(R u93 Z1593 93),(R (R Z7038 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2514 113),Z3758⟩,⟨⟨(R Z745 u16 16),Z5554,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1859,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1859,Z1859⟩,Z2757,Z4151⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4614 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1243 88),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2213,Z3263⟩,⟨⟨(R u103 Z335 103),(R (R Z5018 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1462 u124 124),Z6801,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2335 45),Z3540⟩,⟨⟨Z559,(R (R Z5300 u60 60) u124 124),Z559,Z559⟩,⟨Z1735,Z7248,Z1735,Z1735⟩,(R u113 Z2549 113),Z3854⟩,⟨⟨Z900,(R (R Z5605 u60 60) u124 124),Z900,Z900⟩,⟨Z1940,Z7618,Z1940,Z1940⟩,(R Z2808 u39 39),Z4198⟩⟩,⟨⟨⟨Z163,(R (R Z4698 u60 60) u124 124),Z163,Z163⟩,⟨Z1310,(R (R (R Z5866 u60 60) u124 124) u126 126),Z1310,Z1310⟩,Z2247,Z3326⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5096,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1501 29),(R Z6858 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2409 109),Z3618⟩,⟨⟨(R Z588 u16 16),(R (R Z5470 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u103 Z1808 103),Z7353,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2602 113),Z4015⟩,⟨⟨(R u84 Z1018 84),Z5674,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z2016 103),Z7748,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u64 Z2857 64),Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4364 u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z5700 u126 126),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7773 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z172,(R (R Z4711 u60 60) u124 124),Z172,Z172⟩,⟨Z1323,(R (R (R Z5872 u60 60) u124 124) u126 126),Z1323,Z1323⟩,Z2257,Z3351⟩,⟨⟨Z455,Z5116,Z455,Z455⟩,⟨(R u29 Z1506 29),Z6869,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2420 109),Z3644⟩,⟨⟨Z601,Z5490,Z601,Z601⟩,⟨Z1820,(R Z7372 u104 104),Z1820,Z1820⟩,(R u113 Z2614 113),(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4507 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1120,Z5743,Z1120,Z1120⟩,(R u109 Z2115 109),Z3011⟩,⟨⟨Z262,(R (R Z4781 u60 60) u124 124),Z262,Z262⟩,⟨Z1370,Z6561,Z1370,Z1370⟩,(R u45 Z2298 45),Z3455⟩,⟨⟨Z499,Z5183,Z499,Z499⟩,⟨(R u29 Z1564 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2496 49),Z3716⟩,⟨⟨Z671,(R (R Z5518 u60 60) u124 124),Z671,Z671⟩,⟨Z1836,(R (R Z7447 u16 16) u80 80),Z1836,Z1836⟩,(R u49 Z2682 49),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4580 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z5784 u126 126),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,Z2182,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z298,(R Z4903 u126 126),Z298,Z298⟩,⟨Z1425,Z6775,Z1425,Z1425⟩,(R u109 Z2320 109),Z3500⟩,⟨⟨Z533,Z5253,Z533,Z533⟩,⟨(R u88 Z1637 88),Z7158,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2519 113),Z3793⟩,⟨⟨(R Z773 u80 80),Z5577,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1870 u104 104),(R (R Z7471 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2779,Z4162⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4662 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1251 88),(R (R Z5847 u60 60) u124 124),(R u88 Z1251 88),(R u88 Z1251 88)⟩,Z2223,(R u64 Z3273 64)⟩,⟨⟨Z357,(R (R Z5048 u60 60) u124 124),Z357,Z357⟩,⟨(R u29 Z1474 29),Z6839,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2356 109),Z3581⟩,⟨⟨Z564,(R (R Z5307 u60 60) u124 124),Z564,Z564⟩,⟨Z1756,Z7278,Z1756,Z1756⟩,(R u113 Z2554 113),Z3874⟩,⟨⟨(R u84 Z923 84),(R (R Z5644 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1956,(R Z7706 u104 104),Z1956,Z1956⟩,(R u103 Z2823 103),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5706 u60 60) u124 124),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u103 Z2029 103),(R Z7803 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z180,(R (R (R Z4722 u60 60) u124 124) u126 126),Z180,Z180⟩,⟨Z1347,(R (R Z6234 u16 16) u80 80),Z1347,Z1347⟩,Z2270,Z3392⟩,⟨⟨Z472,(R (R Z5135 u60 60) u124 124),Z472,Z472⟩,⟨(R u29 Z1510 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2424 109),Z3653⟩,⟨⟨(R Z612 u80 80),Z5498,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1824,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1824,Z1824⟩,Z2628,Z4050⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4538,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1137 88),(R (R Z5747 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2136,Z3037⟩,⟨⟨Z277,(R (R Z4846 u60 60) u124 124),Z277,Z277⟩,⟨Z1394,Z6732,Z1394,Z1394⟩,(R u45 Z2303 45),Z3462⟩,⟨⟨Z504,(R (R Z5187 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1568 29),Z6994,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2507 113),Z3725⟩,⟨⟨(R Z695 u16 16),(R (R Z5529 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1846,(R (R Z7454 u16 16) u80 80),Z1846,Z1846⟩,Z2731,Z4123⟩⟩,⟨⟨⟨Z88,Z4595,Z88,Z88⟩,⟨(R u88 Z1236 88),(R Z5788 u126 126),(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2187,(R u64 Z3169 64)⟩,⟨⟨Z306,(R (R Z4963 u60 60) u124 124),Z306,Z306⟩,⟨(R u84 Z1444 84),(R (R Z6784 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2328 109),Z3506⟩,⟨⟨Z544,Z5263,Z544,Z544⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5581 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2784 u126 126),Z4168⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4679,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2236,(R u64 Z3280 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5052 u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),Z6843,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2362 109),Z3591⟩,⟨⟨Z573,Z5426,Z573,Z573⟩,⟨Z1762,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1762,Z1762⟩,(R u49 Z2576 49),Z3878⟩,⟨⟨Z954,(R (R Z5651 u60 60) u124 124),Z954,Z954⟩,⟨Z1968,(R Z7733 u104 104),Z1968,Z1968⟩,Z2835,(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4463 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z5720,Z1091,Z1091⟩,⟨Z2044,Z7818,Z2044,Z2044⟩,(R Z2969 u60 60)⟩,⟨⟨Z189,(R (R Z4727 u60 60) u124 124),Z189,Z189⟩,⟨Z1356,(R (R Z6330 u16 16) u80 80),Z1356,Z1356⟩,Z2277,Z3417⟩,⟨⟨Z486,(R (R Z5154 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1531 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2482 u104 104) u128 128),Z3672⟩,⟨⟨(R Z617 u80 80),Z5502,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1828,(R (R Z7435 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z2652 u20 20) u60 60),Z4070⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4544 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),(R (R Z5758 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2158,(R Z3046 u124 124)⟩,⟨⟨Z286,(R (R Z4886 u60 60) u124 124),Z286,Z286⟩,⟨Z1408,(R Z6756 u104 104),Z1408,Z1408⟩,(R u45 Z2312 45),Z3467⟩,⟨⟨Z509,Z5217,Z509,Z509⟩,⟨(R u93 Z1583 93),(R Z7011 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2511 113),Z3738⟩,⟨⟨(R Z720 u80 80),Z5541,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1853,(R (R Z7459 u16 16) u80 80),Z1853,Z1853⟩,Z2750,Z4138⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4610 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5808 u60 60) u124 124),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,Z2210,(R Z3259 u128 128)⟩,⟨⟨(R u103 Z330 103),Z5005,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1451,(R (R Z6788 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2332 45),Z3533⟩,⟨⟨Z551,Z5280,Z551,Z551⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7199 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5601,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1931,(R Z7580 u104 104),Z1931,Z1931⟩,Z2796,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨Z148,Z4691,Z148,Z148⟩,⟨Z1304,(R (R Z5863 u60 60) u124 124),Z1304,Z1304⟩,Z2243,Z3319⟩,⟨⟨(R u88 Z382 88),(R Z5056 u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1491 93),Z6853,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2394 45),Z3613⟩,⟨⟨Z581,Z5459,Z581,Z581⟩,⟨Z1789,(R (R Z7303 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2588 49),Z3979⟩,⟨⟨Z988,(R Z5661 u126 126),Z988,Z988⟩,⟨(R Z1974 u104 104),(R Z7742 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u64 Z2851 64),Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4487,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5733,Z1114,Z1114⟩,Z2049,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z232 65),Z4736,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,(R (R Z6344 u16 16) u80 80),Z1360,Z1360⟩,(R Z2291 u124 124),Z3434⟩,⟨⟨Z495,(R (R Z5175 u60 60) u124 124),Z495,Z495⟩,⟨(R u29 Z1554 29),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R (R Z2486 u80 80) u104 104) u128 128),Z3708⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1832,(R (R Z7442 u16 16) u80 80),Z1832,Z1832⟩,(R u84 Z2667 84),Z4087⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1180 88),(R (R Z5780 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2173,(R Z3050 u124 124)⟩,⟨⟨Z294,(R Z4899 u126 126),Z294,Z294⟩,⟨Z1413,Z6769,Z1413,Z1413⟩,(R u109 Z2316 109),Z3493⟩,⟨⟨Z518,(R (R Z5232 u60 60) u124 124),Z518,Z518⟩,⟨(R u93 Z1594 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨(R Z746 u16 16),(R (R Z5569 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1865 u104 104),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2763,Z4152⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4615 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5815 u60 60) u124 124),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,Z2214,(R u64 Z3266 64)⟩,⟨⟨(R u103 Z346 103),(R (R Z5026 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1468 29),Z6813,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2336 45),Z3542⟩,⟨⟨Z560,Z5303,Z560,Z560⟩,⟨Z1736,(R Z7249 u104 104),Z1736,Z1736⟩,(R u113 Z2550 113),Z3857⟩,⟨⟨Z901,(R (R Z5614 u60 60) u124 124),Z901,Z901⟩,⟨Z1943,(R Z7689 u104 104),Z1943,Z1943⟩,(R Z2813 u39 39),Z4203⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4699 u60 60) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1315,(R (R Z5867 u60 60) u124 124),Z1315,Z1315⟩,Z2249,Z3328⟩,⟨⟨(R u1 Z408 1),Z5097,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R Z6860 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3620⟩,⟨⟨(R Z591 u16 16),Z5474,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u103 Z1809 103),(R Z7354 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2603 113),Z4027⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5677 u60 60) u124 124),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u103 Z2020 103),Z7749,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2867,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5701,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7797 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z4712 u60 60) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1325,(R (R Z5970 u16 16) u80 80),Z1325,Z1325⟩,Z2260,Z3352⟩,⟨⟨Z459,Z5122,Z459,Z459⟩,⟨(R u29 Z1507 29),Z6871,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2421 109),Z3645⟩,⟨⟨Z606,(R (R Z5491 u60 60) u124 124),Z606,Z606⟩,⟨Z1821,(R Z7374 u104 104),Z1821,Z1821⟩,(R u113 Z2615 113),(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,Z4511,Z35,Z35⟩,⟨(R u88 Z1125 88),(R (R Z5744 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u109 Z2116 109),Z3018⟩,⟨⟨Z263,(R (R Z4810 u60 60) u124 124),Z263,Z263⟩,⟨Z1374,Z6656,Z1374,Z1374⟩,(R u45 Z2299 45),Z3456⟩,⟨⟨Z500,(R (R Z5184 u60 60) u124 124),Z500,Z500⟩,⟨(R u29 Z1565 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2497 49),Z3718⟩,⟨⟨(R Z692 u16 16),Z5521,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1837,(R (R Z7448 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2708 113),(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4582 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5785,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,Z2183,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z299,Z4906,Z299,Z299⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6780 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2321 109),Z3501⟩,⟨⟨Z536,(R (R Z5255 u60 60) u124 124),Z536,Z536⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7173 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2521 113),Z3794⟩,⟨⟨(R Z774 u80 80),(R (R Z5578 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2781 u126 126),Z4163⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4663 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1254,Z1254⟩,Z2224,(R u64 Z3274 64)⟩,⟨⟨Z360,(R Z5049 u126 126),Z360,Z360⟩,⟨(R u29 Z1476 29),(R Z6840 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2357 109),Z3582⟩,⟨⟨Z565,(R (R (R Z5310 u60 60) u124 124) u126 126),Z565,Z565⟩,⟨Z1759,(R (R Z7296 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2556 113),Z3875⟩,⟨⟨(R u84 Z924 84),Z5646,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1957,(R Z7707 u104 104),Z1957,Z1957⟩,(R u103 Z2827 103),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5711,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2041,(R Z7805 u104 104),Z2041,Z2041⟩,Z2946⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1353,(R (R Z6235 u16 16) u80 80),Z1353,Z1353⟩,Z2272,Z3393⟩,⟨⟨Z475,Z5141,Z475,Z475⟩,⟨(R u93 Z1527 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2435,Z3654⟩,⟨⟨(R Z613 u80 80),Z5499,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1825,(R (R Z7409 u16 16) u80 80),Z1825,Z1825⟩,(R Z2649 u60 60),Z4051⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z5748 u126 126),Z1146,Z1146⟩,Z2151,Z3038⟩,⟨⟨Z282,(R (R Z4856 u60 60) u124 124),Z282,Z282⟩,⟨Z1396,(R (R Z6733 u16 16) u80 80),Z1396,Z1396⟩,(R u45 Z2304 45),Z3463⟩,⟨⟨Z506,(R Z5188 u126 126),Z506,Z506⟩,⟨(R u29 Z1569 29),Z6995,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨Z696,Z5531,Z696,Z696⟩,⟨Z1847,(R (R Z7455 u16 16) u80 80),Z1847,Z1847⟩,Z2734,Z4124⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1237 88),Z5798,(R u88 Z1237 88),(R u88 Z1237 88)⟩,Z2189,Z3183⟩,⟨⟨Z308,(R (R Z4976 u60 60) u124 124),Z308,Z308⟩,⟨Z1445,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1445,Z1445⟩,Z2329,Z3527⟩,⟨⟨Z545,(R (R Z5265 u60 60) u124 124),Z545,Z545⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7195 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2525 49),Z3821⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1924,(R (R Z7484 u16 16) u80 80),Z1924,Z1924⟩,(R Z2785 u126 126),Z4175⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2237,(R u64 Z3284 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5053,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z6845,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2364 109),Z3593⟩,⟨⟨Z574,(R (R Z5440 u60 60) u124 124),Z574,Z574⟩,⟨Z1763,(R (R Z7300 u16 16) u80 80),Z1763,Z1763⟩,(R u49 Z2578 49),Z3879⟩,⟨⟨(R Z957 u20 20),Z5657,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1969,Z7734,Z1969,Z1969⟩,Z2840,(R (R Z4243 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z5721,Z1095,Z1095⟩,⟨Z2045,Z7820,Z2045,Z2045⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4728 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,(R (R Z6341 u16 16) u80 80),Z1357,Z1357⟩,Z2279,Z3422⟩,⟨⟨Z488,Z5159,Z488,Z488⟩,⟨(R u93 Z1532 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2483 u80 80) u104 104),Z3674⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5503 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1829,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1829,Z1829⟩,(R (R Z2653 u20 20) u60 60),Z4071⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4546 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),(R (R Z5771 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2159,(R Z3047 u124 124)⟩,⟨⟨Z288,(R (R Z4891 u60 60) u124 124),Z288,Z288⟩,⟨Z1409,Z6759,Z1409,Z1409⟩,(R u109 Z2313 109),Z3488⟩,⟨⟨Z510,(R (R Z5219 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1591 93),(R Z7013 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2512 113),Z3741⟩,⟨⟨(R Z721 u80 80),Z5546,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1854,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1854,Z1854⟩,Z2752,Z4139⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4611 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1241 88),(R Z5809 u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,Z2211,(R Z3260 u128 128)⟩,⟨⟨(R u103 Z333 103),Z5007,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u84 Z1453 84),(R (R Z6789 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2333 45),Z3536⟩,⟨⟨Z556,(R (R Z5295 u60 60) u124 124),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7200 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2531 49),Z3847⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1936,(R Z7607 u104 104),Z1936,Z1936⟩,Z2802,(R Z4183 u126 126)⟩⟩,⟨⟨⟨Z159,Z4694,Z159,Z159⟩,⟨Z1307,(R Z5864 u126 126),Z1307,Z1307⟩,Z2244,Z3320⟩,⟨⟨(R u88 Z385 88),Z5068,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1493 93),(R Z6856 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2395 45),Z3614⟩,⟨⟨Z585,Z5460,Z585,Z585⟩,⟨(R u103 Z1796 103),(R (R Z7305 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2590 49),Z3980⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5662,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1975,(R Z7743 u104 104),Z1975,Z1975⟩,Z2852,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4499,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R (R Z5735 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2050,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z233 65),Z4741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,(R Z6502 u104 104),Z1362,Z1362⟩,(R Z2292 u124 124),Z3451⟩,⟨⟨Z496,(R (R Z5180 u60 60) u124 124),Z496,Z496⟩,⟨(R u29 Z1555 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3710⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5507 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R (R Z7444 u16 16) u80 80),Z1833,Z1833⟩,(R u84 Z2670 84),Z4094⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4567,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1181 88),(R Z5781 u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2175,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z295,Z4900,Z295,Z295⟩,⟨Z1414,Z6770,Z1414,Z1414⟩,(R u109 Z2317 109),Z3495⟩,⟨⟨Z519,Z5242,Z519,Z519⟩,⟨(R u93 Z1595 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨(R Z747 u16 16),Z5573,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1866 u104 104),(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2770,Z4154⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4616 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5840 u60 60) u124 124),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,Z2215,(R u64 Z3267 64)⟩,⟨⟨Z347,(R (R Z5039 u60 60) u124 124),Z347,Z347⟩,⟨(R u29 Z1469 29),Z6830,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2337 45),Z3566⟩,⟨⟨Z561,(R (R Z5304 u60 60) u124 124),Z561,Z561⟩,⟨Z1749,(R Z7257 u104 104),Z1749,Z1749⟩,(R u113 Z2551 113),Z3861⟩,⟨⟨(R Z906 u20 20),(R (R Z5622 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1945,(R Z7697 u104 104),Z1945,Z1945⟩,Z2815,Z4207⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4700 u60 60) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1316,(R Z5868 u126 126),Z1316,Z1316⟩,Z2251,Z3333⟩,⟨⟨Z429,(R (R Z5099 u60 60) u124 124),Z429,Z429⟩,⟨(R u29 Z1503 29),Z6863,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2411 109),Z3633⟩,⟨⟨Z593,Z5475,Z593,Z593⟩,⟨Z1815,Z7356,Z1815,Z1815⟩,(R u113 Z2604 113),Z4035⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5695 u60 60) u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u103 Z2021 103),Z7760,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u88 Z2870 88),(R (R Z4358 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19406 ok19406)
