import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s33224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1062939679260966944) (lf 57349)) (node (lf 51129505521677) (lf 783718705078321192) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389107757) (lf 6346436651858344083484) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1130511268005314572) (lf 6510321693) (lf 6510321693))) (node (node (lf 13356032135) (lf 3178809) (lf 8781587017975575740452) (lf 13356032135)) (node (lf 7046766631) (lf 954873077803057219) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 7379472340983537303592) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1130533259983028262) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 9297861653864642740240) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 9371846803936382615596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 6789068426640514777096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 1143993478645571600) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 7379400274593406222360) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 9298113875234985246772) (lf 14295916741) (lf 14295916741)) (node (lf 13798700558169410289718) (lf 8707908114877520871436) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1062950674377408544) (lf 1597575)) (node (lf 14899396750) (lf 810742501865848876) (lf 14899396750) (lf 14899396750)) (node (lf 1540280) (lf 8264916049926136627228) (lf 1540280) (lf 1540280)) (node (lf 9298167940976408625308) (lf 1130534357884059662) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110511187435657) (lf 3162439) (lf 7674728341350577111096) (lf 110511187435657)) (node (lf 128104447402149) (lf 1008918479804039244) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512009) (lf 7527091329569755938856) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 936856480001851419) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3449251) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 385041) (lf 9297933711458680799248) (lf 385041) (lf 385041)) (node (lf 12322920488879407022094) (lf 7379508373079091216430) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309060) (lf 900809545872900120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 828762948696850582) (lf 9371702677753190219800) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12618104422856248573974) (lf 7896161326730020814902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577798329) (lf 9076861011850404134926) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 1062963868517138464) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 1144021519279570988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 8264952078723155656732) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 1130534358420930582) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1155085) (lf 3490127) (lf 8781695121958818873412) (lf 1155085)) (node (lf 3154468875) (lf 1144031961552699459) (lf 3154468875) (lf 3154468875)) (node (lf 876619) (lf 7896161319033439420456) (lf 876619) (lf 876619)) (node (lf 16577781959) (lf 1130537660177088582) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339638579237) (lf 8264952072126085890064) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 9371846805035894243374) (lf 5436448785) (lf 5436448785)) (node (lf 1657385143260479568) (lf 7674728314962298044424) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14429905047) (lf 1143997876692082712) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 7895990173451506008088) (lf 12416639157) (lf 12416639157)) (node (lf 1761433) (lf 9298167931624653324364) (lf 1761433) (lf 1761433)) (node (lf 2056435) (lf 8707601874500905631764) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 140753998102560) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 963869282075697204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912925767) (lf 7896125283639350624284) (lf 6912925767) (lf 6912925767)) (node (lf 1876163) (lf 135247849324571) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3490139) (lf 1153049061915164752) (lf 112709673787531)) (node (lf 59926403915789) (lf 7379382255796850196496) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 6715425585324827770924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 140754334580840) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 810727102260609040) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 9371864802941729341456) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 7379517383576880857140) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 882782497342226444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428900450345582600) (lf 918820090991370268) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1007677) (lf 9298059816646293913624) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 1130511267736879112) (lf 680011) (lf 680011)) (node (lf 14093884496544365527102) (lf 882787994900365334) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548871) (lf 3293443) (lf 140748494503968) (lf 548871)) (node (lf 85837127663781805736280084) (lf 819747502097350696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548445) (lf 7527028272577902870556) (lf 1548445) (lf 1548445)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933))) (node (node (lf 40133852274697) (lf 3391803) (lf 1153049058962374692) (lf 40133852274697)) (node (lf 3825541157) (lf 1008916274136809539) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874249) (lf 9371720700947792756776) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 7527028265980833103888) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747527) (lf 9371864818334892130348) (lf 7449747527) (lf 7449747527)) (node (lf 1067481769849749676) (lf 8781325793804024987656) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657349) (lf 756694357796782104) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 8264843990133075312664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 9371909858729212428340) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 747675606019473422) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335443) (lf 3457291) (lf 891820483057057824) (lf 1335443)) (node (lf 53328528744465) (lf 918841537910636588) (lf 53328528744465) (lf 53328528744465)) (node (lf 2097336) (lf 6715398554930970476572) (lf 2097336) (lf 2097336)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 8560226100085774745656) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 1144026463994478659) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 9297978760649094119464) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751))) (node (node (lf 18143082831881) (lf 3391869) (lf 18143082831881) (lf 18143082831881)) (node (lf 335889) (lf 7379481334988652527632) (lf 335889) (lf 335889)) (node (lf 663629) (lf 8264952088618760306734) (lf 663629) (lf 663629)) (node (lf 139654017630382) (lf 8707601867903835865096) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10256632912558071889926) (lf 918817891968114712) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107986125593821334) (lf 7379472332187444281368) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967038151) (lf 9371954895824997842998) (lf 14967038151) (lf 14967038151)) (node (lf 17248985273) (lf 828743699054985236) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 1062977062656868384) (lf 11074084997)) (node (lf 99517413531813) (lf 954858784151855150) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 7527091322972686172188) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401323032608) (lf 107756703186971) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 24740957921293) (lf 3424597) (lf 8707800060372300988486) (lf 24740957921293)) (node (lf 15772000427) (lf 1135030264486920288) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 9298122875837170237480) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 734172510832263184) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864341) (lf 7527091316375616405520) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 9298077843139431333934) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880275) (lf 8781541966586139164680) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 774708756574732316) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 7379508360984463310872) (lf 101717107875993) (lf 101717107875993)) (node (lf 1745049) (lf 9298167936022699835476) (lf 1745049) (lf 1745049)) (node (lf 14020088513050675347516) (lf 8707691946493453205524) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 8707610890496253411364) (lf 2617434119)) (node (lf 127005875364007) (lf 1135006073083625524) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 7896161312436369653788) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 1130494776941264932) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3408225) (lf 1153051260938453072) (lf 86321394720901)) (node (lf 130304812884133) (lf 8264825971336519286800) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 7896017206044386557996) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 1108015258960576620) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801122323) (lf 918841536031588368) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 9371900831738748370960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 8264961099116549947444) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 1071933684510359564) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462601) (lf 963856087936163868) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 8265060162915189489688) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130531058946473992) (lf 2056413) (lf 2056413)) (node (lf 1153061709118619870) (lf 7674584207470803320854) (lf 1153061709118619870) (lf 1153061709118619870))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1044926379994693664) (lf 1106053)) (node (lf 120956816359564) (lf 954855490918711336) (lf 120956816359564) (lf 120956816359564)) (node (lf 16980091061) (lf 9297915703657241051164) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1130485979371716622) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 8560118003799113007142) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 1135017070347386952) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 8264925063722461151272) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1130517868027969592) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 3178869) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130853629149326) (lf 6420241635954756255760) (lf 130853629149326) (lf 130853629149326)) (node (lf 5033746447) (lf 9371900847131911159852) (lf 5033746447) (lf 5033746447)) (node (lf 1957999) (lf 882780298318970888) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 878296495538143256) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 6641584554839210524696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 47834326425623) (lf 7822320307239519846454) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421687) (lf 1044913185855111182) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3244301) (lf 1107993268392067104) (lf 872488965)) (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8264925057125391384604) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 1130531059751780372) (lf 17114603743) (lf 17114603743))) (node (node (lf 1138699) (lf 3440973) (lf 7674737355146901635140) (lf 1138699)) (node (lf 828755251310133384) (lf 1008922877850550356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638077641) (lf 8265042157312772997160) (lf 15638077641) (lf 15638077641)) (node (lf 6912794663) (lf 140750642700356) (lf 6912794663) (lf 6912794663))) (node (node (lf 18143082815497) (lf 3506557) (lf 18143082815497) (lf 18143082815497)) (node (lf 3691405331) (lf 8264925050528321617936) (lf 3691405331) (lf 3691405331)) (node (lf 5436416017) (lf 7822239238048180518958) (lf 5436416017) (lf 5436416017)) (node (lf 909421) (lf 8560036922513145774088) (lf 909421) (lf 909421))) (node (node (lf 118207768879251) (lf 954870333587488792) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772715033) (lf 8264916047727113371672) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577650839) (lf 9298167929425630068808) (lf 16577650839) (lf 16577650839)) (node (lf 2105577) (lf 1062930883167911956) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 1071986461069115424) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 1135014320159031342) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 9297978754052024352796) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821469) (lf 114354578259995) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217805837) (lf 3424599) (lf 8781695123058330501190) (lf 42334217805837)) (node (lf 1417261) (lf 1144052852273938499) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 6641611587432091074604) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257833) (lf 1130534362313244752) (lf 15638257833) (lf 15638257833))) (node (node (lf 114358941221000) (lf 878294295977984016) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025196665124454420) (lf 9371765723749927010320) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912656949392) (lf 9298113871936450363438) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329415221) (lf 8781587002582412951560) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515701) (lf 9297969744653746339864) (lf 1515701) (lf 1515701)) (node (lf 1646745) (lf 9372081014206750490710) (lf 1646745) (lf 1646745)) (node (lf 9445872513900345131228) (lf 7674737328758622568468) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 7674674287159932289060) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 954863182198366262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 8265105201110486532124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1130531060825522212) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 3514795) (lf 9076870070726705397868) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 6420169578360718196752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 7527091331768779194412) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 1130538762373087342) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 963877532305375248) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 9298167898639304491024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 8265042163909842763828) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 7674584201973245181964) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 1008913529384468508) (lf 10268876937) (lf 10268876937)) (node (lf 2056371) (lf 9298113859841822457880) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 17249067261) (lf 8560226081394077073430) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 140748628738080) (lf 1597573)) (node (lf 1228942) (lf 1008913530189774888) (lf 1228942) (lf 1228942)) (node (lf 4228309039) (lf 6715389547731715719196) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1130512367651176462) (lf 14832803997) (lf 14832803997))) (node (node (lf 84122371432581) (lf 3227973) (lf 1153049059096592422) (lf 84122371432581)) (node (lf 7046766601) (lf 954875284275494988) (lf 7046766601) (lf 7046766601)) (node (lf 14027399367) (lf 7896017203845363302440) (lf 14027399367) (lf 14027399367)) (node (lf 16443547845) (lf 1130537659237564472) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387271) (lf 3309941) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154485265) (lf 7527046280379342618640) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879407054918) (lf 9298167914032467279916) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 909359) (lf 1071931485487104008) (lf 909359) (lf 909359))) (node (node (lf 7822122132367603810436) (lf 810737553325326360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 7822176175558769311768) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 7896125297933001785398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001705) (lf 6789140487533087719438) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 1098987168514752544) (lf 1409392645)) (node (lf 1400995) (lf 1135001672419401772) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 7379508363183486566428) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 140754333892628) (lf 2089183) (lf 2089183))) (node (node (lf 13624254603) (lf 3359055) (lf 8707800059272789360708) (lf 13624254603)) (node (lf 1044936279962468488) (lf 1144030866671910996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 7896125290236420390952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1044943972181000219) (lf 15638257831) (lf 15638257831))) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 7379508356586416799760) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 9371765740242601426990) (lf 5436448841) (lf 5436448841)) (node (lf 7315726417) (lf 8560117987306438590472) (lf 7315726417) (lf 7315726417))) (node (node (lf 12282159251) (lf 1008913529116033048) (lf 12282159251) (lf 12282159251)) (node (lf 1405154423445192728) (lf 6715398552731947221016) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1761493) (lf 9298113888429124780108) (lf 1761493) (lf 1761493)) (node (lf 1024123) (lf 140747420729364) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1108016358136594464) (lf 1105927)) (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 7896107269240841109532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 138004547862560) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098442) (lf 3359067) (lf 1153051260267364422) (lf 81000834017453136398098442)) (node (lf 4094009381) (lf 6346364587667236257808) (lf 4094009381) (lf 4094009381)) (node (lf 51132458639373) (lf 7895990184446622285868) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 1130533264412213352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 9371846788543219826704) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 9371909855430677545006) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781667380) (lf 9003074032256896827400) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 31338296188937) (lf 819740898585133084) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515689) (lf 8264961083723387158552) (lf 1515689) (lf 1515689)) (node (lf 761931) (lf 1130485978969063432) (lf 761931) (lf 761931)) (node (lf 9335178535360133824700) (lf 8707800032884510294036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 7674737337554715590692) (lf 11208351879)) (node (lf 22542605918217) (lf 1135007169977540662) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9371954881531346681884) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7526974222785304559632) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 9297978762848117375020) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 140754334695542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840616371656237074) (lf 1134996725959720976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65425170178103) (lf 6346382606463792283672) (lf 65425170178103) (lf 65425170178103)) (node (lf 12544308438262509879316) (lf 9298077846437966217268) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826975162455) (lf 8707754992490189996044) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 237595) (lf 1144000075715338268) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 9371909843336049639448) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130485979237498892) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 882795691481792544) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1071946878649925664) (lf 90117)) (node (lf 33537050976269) (lf 878297596123529256) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 6420223628153316507676) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1130512367516958732) (lf 6241820749) (lf 6241820749))) (node (node (lf 1122313) (lf 3211577) (lf 9002947946860493013028) (lf 1122313)) (node (lf 31338833174537) (lf 954873085252239432) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 7527046293573482151976) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 3260777) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468943) (lf 9371648630159615164432) (lf 7449468943) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 7822338316140471222316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 9002677715489687502856) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 1144021517400522768) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 7526974227183351070744) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416773) (lf 9371900851529957670964) (lf 16443416773) (lf 16443416773)) (node (lf 17114783987) (lf 9076861010750892507148) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1071957873766367264) (lf 1204363)) (node (lf 18143888220177) (lf 878300894926897196) (lf 18143888220177) (lf 18143888220177)) (node (lf 17181409464) (lf 9297933718055750565916) (lf 17181409464) (lf 17181409464)) (node (lf 1826911) (lf 1130538755930636302) (lf 1826911) (lf 1826911))) (node (node (lf 110512261177481) (lf 3211591) (lf 8560172056890246201400) (lf 110512261177481)) (node (lf 101716168335497) (lf 1135019264605519939) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 7822239234749645635624) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 1130517868833275972) (lf 7986815079) (lf 7986815079))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 3020234769) (lf 9371720687753653223440) (lf 3020234769) (lf 3020234769)) (node (lf 12322920488879004368910) (lf 7527082325669036064814) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017663206) (lf 6789140484234552836104) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 900803493190197272) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277862) (lf 6420241640352802766872) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103367511432038389123694614) (lf 8265096208204882935862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023609) (lf 6789077440436839301140) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630814725) (lf 3326231) (lf 1071971067906097184) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 810743601377476654) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412128261) (lf 9297969746852769595420) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348640) (lf 140747555692566) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 15944059559947) (lf 3539279) (lf 1153049061109858372) (lf 15944059559947)) (node (lf 7181000715) (lf 1144031966183538774) (lf 7181000715) (lf 7181000715)) (node (lf 614411) (lf 8265096200508301541416) (lf 614411) (lf 614411)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 116561319460899) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286613) (lf 9297969740255699828752) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510223433) (lf 7822338317239982850094) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 8781532959386884407304) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026202252887867526) (lf 1144021517937393688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 8264925054926368129048) (lf 12416639145) (lf 12416639145)) (node (lf 15101239497) (lf 9371954907919625748556) (lf 15101239497) (lf 15101239497)) (node (lf 2056427) (lf 9002749779680795328532) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839052807) (lf 8265060165114212745244) (lf 5839052807) (lf 5839052807)) (node (lf 1876131) (lf 135248185573408) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3539291) (lf 8781713142954398154832) (lf 95118293049483)) (node (lf 95119232770189) (lf 7526956208386795044880) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7379508371979579588652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1130534364192292972) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 819734301515366416) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460773) (lf 7896161305839299887120) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 7527091336166825705524) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 891789696731185164) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 918841536836894748) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 9371846792941266337816) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 891787497707888648) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 891795194289324054) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 828753594659684384) (lf 155659)) (node (lf 85837127663781805736280076) (lf 900827139132686376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2072765) (lf 7822176177757792567324) (lf 2072765) (lf 2072765)) (node (lf 6241755165) (lf 1130534357749841932) (lf 6241755165) (lf 6241755165))) (node (node (lf 40134926082057) (lf 3473723) (lf 9003074047650059616292) (lf 40134926082057)) (node (lf 2751766537) (lf 1008916280780783688) (lf 2751766537) (lf 2751766537)) (node (lf 12101424440460528091144) (lf 6715398561528040243240) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 1130511270958104632) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973579) (lf 3408241) (lf 1140973579) (lf 1140973579)) (node (lf 131403384938639) (lf 7895963147455695224848) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 7896161321232462676012) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930401964) (lf 738665108095631368) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339658901) (lf 878294296514854936) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 9297861658262689251352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 9298167918430513791028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 882783596853854222) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597587) (lf 3522827) (lf 936856480001851424) (lf 1597587)) (node (lf 1297054836503805968) (lf 954857684640227372) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1597507) (lf 7527055294175667142684) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 1130504671472320532) (lf 778327) (lf 778327))) (node (node (lf 7379454317793297612932) (lf 3457353) (lf 8707800052675719594040) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 1144026468625399884) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012101) (lf 7527172394363048755240) (lf 15638012101) (lf 15638012101)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973577) (lf 3416479) (lf 1140973577) (lf 1140973577)) (node (lf 1369119578441187344) (lf 7527055287578597376016) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 5436448785) (lf 9297969756748374245422) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983726) (lf 9002749773083725561864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 918841536568459288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7527046284777389129752) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 8265060189303468556360) (lf 14967038103) (lf 14967038103)) (node (lf 2007273) (lf 882786895388737556) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 1071984262045827104) (lf 13221568645)) (node (lf 95119098552453) (lf 1008901980485607470) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 7822239228152575868956) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 138001863180320) (lf 15101321425) (lf 15101321425))) (node (node (lf 42333143965709) (lf 3473749) (lf 8781587036667273412678) (lf 42333143965709)) (node (lf 11745452171) (lf 1144037459110920259) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 9298167911833444024360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047028777) (lf 1130531063778312272) (lf 7047028777) (lf 7047028777))) (node (node (lf 79724123619464) (lf 702640711203520528) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 7896026197850478526480) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556881) (lf 9371864819434403758126) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 1153030365385375752) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639145) (lf 7527082313574408159256) (lf 12416639145) (lf 12416639145)) (node (lf 1843401) (lf 9371954912317672259668) (lf 1843401) (lf 1843401)) (node (lf 14020088513050675216444) (lf 7305793440084505690132) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 9002758795676143108132) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 1144013269854871604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789314) (lf 8265096193911231774748) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 1130504672546062372) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3440993) (lf 1153052360450097232) (lf 95117487743109)) (node (lf 130303739076749) (lf 9297843639466133225488) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 8264952087519248678956) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 1130538762238869612) (lf 8389501029) (lf 8389501029))) (node (node (lf 15944596496389) (lf 954842291477438480) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857885867424759956) (lf 8265105194513416765456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 9297978767246163886132) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 1107962482066194444) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 10268893321) (lf 10268893321)) (node (lf 1548459) (lf 9298077831044803428376) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130533257969762312) (lf 1827027) (lf 1827027)) (node (lf 1153061709118554334) (lf 8781478923887937257494) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1062940778772611104) (lf 1138821)) (node (lf 120958896808084) (lf 954870334661230632) (lf 120958896808084) (lf 120958896808084)) (node (lf 12684992669) (lf 9371702679952213475356) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1130494775464869902) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760605869320014209030) (lf 3547567) (lf 8707691956389057855526) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 1144024264971190339) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512069) (lf 7379508369780556333096) (lf 13490512069) (lf 13490512069)) (node (lf 16443613413) (lf 1130531062167699512) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3195253) (lf 9731956875) (lf 9731956875)) (node (lf 130853629116558) (lf 6641602564839673528336) (lf 130853629116558) (lf 130853629116558)) (node (lf 7449862215) (lf 8265105209906579554348) (lf 7449862215) (lf 7449862215)) (node (lf 909415) (lf 891787497707929608) (lf 909415) (lf 909415))) (node (node (lf 117108525670533) (lf 783715955561054232) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 6715371531134182948888) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 8265042165009354391606) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372058511608756486326) (lf 1062927584633028622) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 140750642249760) (lf 1409359877)) (node (lf 352291) (lf 1008900880973979692) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9297942725255005323292) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1130533258775068692) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3457357) (lf 8781541999571487998020) (lf 1006739467)) (node (lf 1044936279962468516) (lf 1135023662652096579) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027399305) (lf 9298059825442386935848) (lf 14027399305) (lf 14027399305)) (node (lf 16040927463) (lf 140754334285892) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140957193) (lf 3539325) (lf 1140957193) (lf 1140957193)) (node (lf 7717969971) (lf 9297942718657935556624) (lf 7717969971) (lf 7717969971)) (node (lf 794705) (lf 7896026214343152943150) (lf 794705) (lf 794705)) (node (lf 7449944145) (lf 8707610875103090622472) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893319) (lf 963853888912908312) (lf 10268893319) (lf 10268893319)) (node (lf 31339638497305) (lf 9297933715856727310360) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 9371954905720602493000) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248886969) (lf 1071938082556870676) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11074183301) (lf 3211553) (lf 1099008059235991584) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 9371765730346996776988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821457) (lf 114357464334368) (lf 17248821457) (lf 17248821457))) (node (node (lf 80999653353768227677749252) (lf 3473751) (lf 1153049061244076102) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 1144052856904466556) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 6715398563727063498796) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 1130537660848177232) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 774708755769425936) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 7822320286348798918672) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 9371900848231422787630) (lf 123159329734800) (lf 123159329734800)) (node (lf 64329148440629) (lf 1153035862943596552) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 18143619751945) (lf 810737553593761820) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 9371756720948718764056) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 9372081019704308629600) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445872513900345131196) (lf 8560181044298291658772) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 8560118002699601379364) (lf 11208302727)) (node (lf 1384489) (lf 1008906378532118582) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 9298122869240100470812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 1130537657895387172) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3539297) (lf 1153052362329145452) (lf 112711552868493)) (node (lf 1062952877763674252) (lf 6641530507245635469328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301325) (lf 7822239236948668891180) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792429613) (lf 140754334629998) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004465157) (lf 1008885487811190800) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 9371954874934276915216) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9371846808334429126708) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 8707601870102859120652) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12416393365) (lf 1134996726765027356) (lf 12416393365) (lf 12416393365)) (node (lf 2056363) (lf 9371900836136794882072) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 9076861016248450646038) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 882806686598234144) (lf 1138823)) (node (lf 14899396750) (lf 1134999476013858856) (lf 14899396750) (lf 14899396750)) (node (lf 8523341879) (lf 7527046286976412385308) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1130517865209397262) (lf 16980353229) (lf 16980353229))) (node (node (lf 92918464454789) (lf 3260741) (lf 9003074048749571244070) (lf 92918464454789)) (node (lf 57728185999369) (lf 963882476215304259) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 8264952085320225423400) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 140754334187576) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745239183) (lf 3162487) (lf 11745239183) (lf 11745239183)) (node (lf 385069) (lf 7822194185559232315408) (lf 385069) (lf 385069)) (node (lf 12322848423588385046542) (lf 9371954890327439704108) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735147) (lf 1098953083653980168) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309074) (lf 810731500307120152) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 7895963151853741735960) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996332616565440534) (lf 8265060179407863906358) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105591) (lf 7674584203072756809742) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 1107994367903711264) (lf 2483134469)) (node (lf 1466531) (lf 1135014320024813612) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7527082315773431414812) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3408207) (lf 8781587035567761784900) (lf 11476787339)) (node (lf 1044936279962452104) (lf 1008923970718318659) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 8265060171711282511912) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1130531063107223622) (lf 16577847527) (lf 16577847527))) (node (node (lf 44532435656713) (lf 3441023) (lf 44532435656713) (lf 44532435656713)) (node (lf 16308953267) (lf 7527082309176361648144) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 7527172397661583638574) (lf 44535388905489) (lf 44535388905489)) (node (lf 893033) (lf 8707691939896383438856) (lf 893033) (lf 893033))) (node (node (lf 14429642899) (lf 1134996726496591896) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 7379481339386699038744) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14430150809) (lf 9371900864724097204300) (lf 14430150809) (lf 14430150809)) (node (lf 1040507) (lf 6125057704176870785044) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 140753461166112) (lf 1006706695)) (node (lf 30239724216359) (lf 918841538447507508) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8265042150715703230492) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 130849265942555) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136398098436) (lf 3391835) (lf 1153052359779008582) (lf 81000834017453136398098436)) (node (lf 3020201997) (lf 6420151563962208682000) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 8264925065921484406828) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1130534363923857512) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 783705504496336912) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 7822338300747308433424) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 9076861008551869251592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330320810210796666888) (lf 878301993364799516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515673) (lf 9297978751853001097240) (lf 1515673) (lf 1515673)) (node (lf 761883) (lf 1130494775062216712) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 9003074038853966594068) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8560181053094384680996) (lf 13355835527)) (node (lf 57727112241189) (lf 1144014369366499382) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9372080982320913285148) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3342691) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 7822122127965194256400) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 9371765739143089799212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 8707493781512778776584) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840614172431630340) (lf 1134986279256612880) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 6420169582758764707864) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 9371864822732938641460) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975031351) (lf 8707800028486463782924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 9298167903037351002136) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 137998104789004) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 891802890870751264) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1098968476816801824) (lf 155653)) (node (lf 51129237020685) (lf 810740295393411107) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548469) (lf 6641584557038233780252) (lf 1548469) (lf 1548469)) (node (lf 8389369941) (lf 1130517865075179532) (lf 8389369941) (lf 8389369941))) (node (node (lf 13745036271621) (lf 3277113) (lf 9076734923155465437220) (lf 13745036271621)) (node (lf 57728185999399) (lf 963880277192015939) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 7895981175048344272936) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1130537658029604902) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3309929) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 6641584550441164013584) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 7896125292435443646508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 6789077433839769534472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626131) (lf 734172511369134104) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 7822122132363240767512) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 8265105214304626065460) (lf 14295802005) (lf 14295802005)) (node (lf 16577880247) (lf 1153051256375050252) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1107986671322202144) (lf 1335435)) (node (lf 53328528777241) (lf 819749701120606252) (lf 53328528777241) (lf 53328528777241)) (node (lf 17181409464) (lf 9371720694350722990108) (lf 17181409464) (lf 17181409464)) (node (lf 6510338135) (lf 140754333843470) (lf 6510338135) (lf 6510338135))) (node (node (lf 6198790635083801870468) (lf 3293511) (lf 7674737348549831868472) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 1135019269370642508) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399365) (lf 7896026211044618059816) (lf 14027399365) (lf 14027399365)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 368681) (lf 6641611572038928285712) (lf 368681) (lf 368681)) (node (lf 1712209) (lf 7822230230848925761582) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 7674584199774221926408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 900827138058944536) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685277846) (lf 6641602569237720039448) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14430134471) (lf 8265105215404137693238) (lf 14430134471) (lf 14430134471)) (node (lf 17248985321) (lf 1153003977911222292) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 1107999865461932064) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 810743594935025710) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9371756723147742019612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600452128) (lf 140754333909014) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 42332338626571) (lf 3375445) (lf 9076861041537218084932) (lf 42332338626571)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9298113868637915480104) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 140750776483867) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 684626312694005776) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 9371756716550672252944) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 7896125293534955274286) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 1153029265873731592) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 756694358065217564) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9297942723055982067736) (lf 12416639129) (lf 12416639129)) (node (lf 1843413) (lf 9372081008709192351820) (lf 1843413) (lf 1843413)) (node (lf 2072701) (lf 1153011674492731412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 100617059377319) (lf 1008905279020490804) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912794631) (lf 9298077833243826683932) (lf 6912794631) (lf 6912794631)) (node (lf 1925351) (lf 138005219033120) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3318163) (lf 9003074071839315427408) (lf 112710479093899)) (node (lf 130303739125925) (lf 7822104113566684741648) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 7527082324569524437036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1130537662727225452) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 900827137522073616) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 8265096187314162008080) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 7822239241346715402292) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 1044912086343483404) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094462613) (lf 954848888547205148) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 7822338305145354944536) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 1044917583901622294) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 548875) (lf 3326211) (lf 882796790993436704) (lf 548875)) (node (lf 85837127663780156267462668) (lf 918826688060915747) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 7895963154052764991516) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1130537656284774412) (lf 8389369885) (lf 8389369885))) (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 9076861023945032040484) (lf 79790579942186610048679940)) (node (lf 7046766629) (lf 1135017068199903304) (lf 7046766629) (lf 7046766629)) (node (lf 12101532530700077023240) (lf 7379481348182792060968) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906709733) (lf 891813885987192859) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973575) (lf 3457393) (lf 1140973575) (lf 1140973575)) (node (lf 96218677297294) (lf 8264898028930557345808) (lf 96218677297294) (lf 96218677297294)) (node (lf 7449747471) (lf 8265096202707324796972) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 747672307484590088) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525703317) (lf 774708756306296856) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 9371648634557661675544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 9371954894725486215220) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 891790796242812942) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 1044942872669356064) (lf 7158066364012550996100)) (node (lf 1297089471455625232) (lf 954870334929666092) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 565315) (lf 7822203199355556839452) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 1130511268542185492) (lf 8523604055) (lf 8523604055))) (node (node (lf 7379454317793767399558) (lf 3375437) (lf 8781587028970692018232) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 963886874261880899) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 7822320299542938452008) (lf 13490495625) (lf 13490495625)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 3441021) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 7822203192758487072784) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 9371756733043346669614) (lf 6510223433) (lf 6510223433)) (node (lf 7449976937) (lf 1153011673687425032) (lf 7449976937) (lf 7449976937))) (node (node (lf 10256777044238889312262) (lf 954852741401444376) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772813353) (lf 7822194189957278826520) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577650887) (lf 8265096218100487585864) (lf 16577650887) (lf 16577650887)) (node (lf 16443580601) (lf 891794094777696276) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 1108013059601661984) (lf 10000375941)) (node (lf 125906229502117) (lf 1008913530592428078) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 7896026204447548293148) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821471) (lf 108856349032475) (lf 17248821471) (lf 17248821471))) (node (node (lf 42334217707533) (lf 3359063) (lf 9076734941847163109446) (lf 42334217707533)) (node (lf 15772016811) (lf 1144037463741677664) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 9371954888128416448552) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 1130533262801600592) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114358941237388) (lf 878287698908119056) (lf 114358941237388) (lf 114358941237388)) (node (lf 93089501971846011145191444) (lf 8264961079325340647440) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 7896161322331974303790) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619768329) (lf 783715955829489692) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622761) (lf 7896017195049270280216) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 9372081013107238862932) (lf 15101141145) (lf 15101141145)) (node (lf 14020088513050138345532) (lf 7674728321559367811092) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 1153012775078117412) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 900827140072210486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 9298113862040845713436) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 936838887815544859) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3473761) (lf 8781713156148537688168) (lf 112709673787525)) (node (lf 846771849111306380) (lf 9371630615761105649680) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 9297969755648862617644) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 140754334613612) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004497941) (lf 954870333050617872) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 9298122862643030704144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 9371765743541136310324) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 140746883858444) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393367) (lf 1008895937198424092) (lf 12416393367) (lf 12416393367)) (node (lf 2056381) (lf 9371864807339775852568) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 7674728322658879438870) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1071947978161569824) (lf 1204357)) (node (lf 120958896808076) (lf 963862690173468712) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980091053) (lf 6420241642551826022428) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1130504671069667342) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209028) (lf 3178821) (lf 1153029267886997542) (lf 79791760605869320014209028)) (node (lf 3825541129) (lf 1144024269602144328) (lf 3825541129) (lf 3825541129)) (node (lf 128106595147973) (lf 7527082322370501181480) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1130533261190987832) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387275) (lf 3228021) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 6715389541134645952528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6375923727) (lf 9298122878036193493036) (lf 6375923727) (lf 6375923727)) (node (lf 1040495) (lf 936823494652723208) (lf 1040495) (lf 1040495))) (node (node (lf 117110136348821) (lf 783709902542848024) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 7379454317788934766616) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 9298059833138968330294) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 1071934784021987342) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 936857579513495584) (lf 2483101701)) (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9371729701549977747484) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1130534358286712852) (lf 17114587351) (lf 17114587351))) (node (node (lf 80396297311661228071944203) (lf 3490125) (lf 1153030369411907652) (lf 80396297311661228071944203)) (node (lf 1044928033423917192) (lf 1135023667417153620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 9371846801737359360040) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 936857579513495579) (lf 16577798375) (lf 16577798375))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 9371729694952907980816) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 8264961095818015064110) (lf 6510223377) (lf 6510223377)) (node (lf 909417) (lf 9002758780282980319240) (lf 909417) (lf 909417))) (node (node (lf 12282175639) (lf 1008895936929988632) (lf 12282175639) (lf 12282175639)) (node (lf 1405154423445291048) (lf 9371720692151699734552) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9076798001593970114710) (lf 7896161338824648720460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105529) (lf 1098959680723746836) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13221666949) (lf 3244321) (lf 1108015258624950304) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 900818892459933748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 7527172387765978988572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 138002668584992) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 8781713137456840015942) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 5756068777307456864272) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 7527055302971760164908) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 1130538760359821392) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 774698305241579536) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 8265042144118633463824) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329702032) (lf 8265105211006091182126) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727329169461) (lf 8781695088973470040072) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338296188949) (lf 810733699330375708) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622745) (lf 7379517368183718068248) (lf 12416622745) (lf 12416622745)) (node (lf 778333) (lf 1130480481410842632) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 8707754996888236507156) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 2751782949) (lf 1008913531129298998) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 9371909845535072895004) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 140754334023716) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3162467) (lf 9076897092324469669996) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 6715317483540607893520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 7896026213243641315372) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1130538762775740532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 1008913528579162128) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 9372080975723843518480) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262509879364) (lf 7822338320538517733428) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975260727) (lf 8707691942095406694412) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416393353) (lf 1134992876326379548) (lf 12416393353) (lf 12416393353)) (node (lf 137451571396778) (lf 8265105198911463276568) (lf 137451571396778) (lf 137451571396778)) (node (lf 2056395) (lf 1130481581190922252) (lf 2056395) (lf 2056395)) (node (lf 2105599) (lf 747687700647411744) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 891813885987192864) (lf 1204359)) (node (lf 1818774) (lf 1144006675268616232) (lf 1818774) (lf 1818774)) (node (lf 8523341871) (lf 7822194192156302082076) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1130531059349127182) (lf 14832738461) (lf 14832738461))) (node (node (lf 110510650499205) (lf 3293509) (lf 9076861025044543668262) (lf 110510650499205)) (node (lf 101716168335525) (lf 1008918477656555596) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 9371756729744811786280) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 891820483057057819) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 3154452497) (lf 7895981161854204739600) (lf 3154452497) (lf 3154452497)) (node (lf 12322920481182422974478) (lf 9372080991117006307372) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 8523735087) (lf 1107960283042938888) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 878300893584719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 8264898033328603856920) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672278) (lf 9298077847537477845046) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001657) (lf 8560027918612425900046) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 140750776483872) (lf 4630618117)) (node (lf 1351717) (lf 1144008874291871788) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7822230220953321111580) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 1130517865746268182) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13624270987) (lf 3440975) (lf 1153035866970128452) (lf 13624270987)) (node (lf 1400875) (lf 1008923977362178134) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 9298077839840896450600) (lf 630859) (lf 630859)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 8929043885775664726162) (lf 7822230214356251344912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 8265042160611307880494) (lf 6510223437) (lf 6510223437)) (node (lf 893009) (lf 8781478916191355863048) (lf 893009) (lf 893009))) (node (node (lf 12282159239) (lf 1134990677303123992) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 7527055291976643887128) (lf 12416639157) (lf 12416639157)) (node (lf 1843415) (lf 9298122895628379537484) (lf 1843415) (lf 1843415)) (node (lf 2072827) (lf 7674584206371291693076) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1108019656671526944) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 954862087988478004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839069255) (lf 9298059818845317169180) (lf 5839069255) (lf 5839069255)) (node (lf 1925349) (lf 130850138996768) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720907) (lf 3440987) (lf 8707908152260916215888) (lf 86321394720907)) (node (lf 7315234853) (lf 6641512492847125954576) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 9297942734051098345516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 7896125277042280857616) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718232147) (lf 9371954891426951331886) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101521842143284) (lf 1153002877862707212) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330428900450345598996) (lf 900805692213452828) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516157) (lf 7822320290746845429784) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1130504670667014152) (lf 778323) (lf 778323)) (node (lf 14093884496544902529118) (lf 9076861015148939018260) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 3825541159) (lf 918844288233209928) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874311) (lf 6641602578033813061672) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130517866820010022) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3178857) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 7895909104260166680592) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 7527172396562072010796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 5534689829625983565832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371656237060) (lf 1135014318145765392) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508519) (lf 6641530511643681980440) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 7896161325630509187124) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 65427854778423) (lf 8781587004781436207116) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 18143888187405) (lf 774711505823563816) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107765) (lf 9371954879332323426328) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130494775330652172) (lf 6510321741) (lf 6510321741)) (node (lf 2105569) (lf 936838887815544864) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 1107975676205760544) (lf 286725)) (node (lf 85837127537679366701088780) (lf 810740302842593320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548461) (lf 7379454319987958022172) (lf 1548461) (lf 1548461)) (node (lf 6241820701) (lf 1130531059214909452) (lf 6241820701) (lf 6241820701))) (node (node (lf 22541666230281) (lf 3359035) (lf 1153035864822644772) (lf 22541666230281)) (node (lf 57727112241161) (lf 963880284506996808) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 8264916056523206393896) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1130538757541249062) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 3342697) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971431) (lf 7379454313390888255504) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436432455) (lf 8265060173910305767468) (lf 5436432455) (lf 5436432455)) (node (lf 1135037413930598572) (lf 7231799291609604079624) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670547) (lf 878287699444989976) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 7895909108658213191704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416725) (lf 9298122882434240004148) (lf 16443416725) (lf 16443416725)) (node (lf 17114783975) (lf 9076870017950147264524) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3391755) (lf 140749836845088) (lf 1597579)) (node (lf 53328528777233) (lf 900827139401121836) (lf 53328528777233) (lf 53328528777233)) (node (lf 2097340) (lf 6641611578635998052380) (lf 2097340) (lf 2097340)) (node (lf 794719) (lf 1130493676355878932) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3342663) (lf 8560181064089500958776) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 1144026463994478627) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 8264961092519480180776) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 368657) (lf 6715398548333900709904) (lf 368657) (lf 368657)) (node (lf 6510223437) (lf 7896017207143898185774) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663150) (lf 8560027915313891016712) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47832446984211) (lf 918823944382414872) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107986675685179542) (lf 6715389545532692463640) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14430134423) (lf 9298167919530025418806) (lf 14430134423) (lf 14430134423)) (node (lf 2105589) (lf 738671705165398036) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 140751447654432) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 900827139535339566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 7379517370382741323804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457250336) (lf 137999715434528) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 24740957888523) (lf 3391829) (lf 8560226107782356140102) (lf 24740957888523)) (node (lf 11611234443) (lf 1135030259721961539) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8265105207707556298792) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 140750776918086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 878285499884830736) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 7379517363785671557136) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 8265060175009817395246) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 7674737322161552801800) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143619768341) (lf 878294296783290396) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515703) (lf 9371729699350954491928) (lf 1515703) (lf 1515703)) (node (lf 1745097) (lf 9371909876321398472788) (lf 1745097) (lf 1745097)) (node (lf 14020088513050675347548) (lf 9002758786880050085908) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 100617059360903) (lf 1008913530995081268) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9371864809538799108124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 17181925408) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3375457) (lf 9076861048134287851600) (lf 112711552835723)) (node (lf 103915460010125) (lf 7895891089861657165840) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 7822230229749414133804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501035) (lf 1108015258624950299) (lf 8389501035) (lf 8389501035))) (node (node (lf 46731190509587) (lf 918813493921603600) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 9298113855443775946768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 7896026217641687826484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549813) (lf 1062926485121400844) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 954870333855924252) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558540946620442) (lf 7896125281440327368728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 141304358887647) (lf 1107967979624333334) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 891803990382395424) (lf 77978150488493595035746308)) (node (lf 103364630315148) (lf 918841537642201128) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058205) (lf 8264898035527627112476) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 140754333827084) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 1153051257985663012) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 1135017065582231619) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532530700077006856) (lf 7822203205952626606120) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241477) (lf 1130512370469748792) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154255887) (lf 3482023) (lf 3154255887) (lf 3154255887)) (node (lf 130853629149350) (lf 9371702673355143708688) (lf 130853629149350) (lf 130853629149350)) (node (lf 7449698375) (lf 9298113870836938735660) (lf 7449698375) (lf 7449698375)) (node (lf 1135037413527748780) (lf 828737101985218568) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136316053) (lf 774702703288090648) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 6346436649659320827928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 9372080995515052818484) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 936826793187606542) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1071964470836232224) (lf 1089541)) (node (lf 303139) (lf 963864884029186092) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7895990175650529263644) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 1130517865612050452) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793767399556) (lf 3391821) (lf 9076861034940148318264) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 1008922871206674499) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 7896107275837910876200) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 140750642249755) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 7895990169053459496976) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 7527091332868290822190) (lf 663625) (lf 663625)) (node (lf 7449976913) (lf 6789149491433807593480) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268893331) (lf 954846689523949592) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 7895981166252251250712) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430036119) (lf 8265105225299742343240) (lf 14430036119) (lf 14430036119)) (node (lf 2007225) (lf 1044916484389994516) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 140753058463776) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1135002774548742190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 8264961085922410414108) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 138001997414432) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957888517) (lf 3408215) (lf 1153035867104346182) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 1144052854756982908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 9372080988917983051816) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 1071971067906097179) (lf 15638257865) (lf 15638257865))) (node (node (lf 114358941237384) (lf 756694357259911184) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025198314593337364) (lf 9297978747454954586128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 8265096203806836424750) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188951) (lf 783712101566103580) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416622745) (lf 8264952076524132401176) (lf 12416622745) (lf 12416622745)) (node (lf 1843353) (lf 9298167937122211463254) (lf 1843353) (lf 1843353)) (node (lf 114852565098911132447113276) (lf 8560172037099036901396) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 7305739405685070168100) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 918834384642531382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 9371900838335818137628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 936838890701586468) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 3490145) (lf 9076861061328427384936) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 6346382602065745772560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 9371756731943835041836) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 1130537662861443182) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190542357) (lf 963849490866397200) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 9371909838938003128336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 7822320306140008218676) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 6789140486433576091660) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094446217) (lf 1008892084880957468) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 8265096191712208519192) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 7674737329858134196246) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1107976775717404704) (lf 1335429)) (node (lf 990895282651824268) (lf 1008898686447255592) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16980091037) (lf 6641602571436743295004) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1130511268139532302) (lf 16980353237) (lf 16980353237))) (node (node (lf 110510650499207) (lf 3195205) (lf 8707800042780114944038) (lf 110510650499207)) (node (lf 7046897705) (lf 954875276826345539) (lf 7046897705) (lf 7046897705)) (node (lf 110514274869385) (lf 7822230227550390878248) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1130534360702631992) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 3154485289) (lf 7379472327789397770256) (lf 3154485289) (lf 3154485289)) (node (lf 7449665551) (lf 9371909854331165917228) (lf 7449665551) (lf 7449665551)) (node (lf 8523735087) (lf 1044909887320227848) (lf 8523735087) (lf 8523735087))) (node (node (lf 6641530511650192507012) (lf 878297595049787416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7527028270378879615000) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 7822338321638029361206) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 1107963581577822222) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 1044943972181000224) (lf 4630585349)) (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 6715425576528734748700) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 1130537656821645332) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 3539277) (lf 8560226106682844512324) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 1144030862041055299) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 7822338313941447966760) (lf 15638012041) (lf 15638012041)) (node (lf 15638257863) (lf 1130517868967493702) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 6715425569931664982032) (lf 12148170899) (lf 12148170899)) (node (lf 663569) (lf 9297978763947629002798) (lf 663569) (lf 663569)) (node (lf 909393) (lf 7231952413996934955016) (lf 909393) (lf 909393))) (node (node (lf 14429659287) (lf 1008889885857701912) (lf 14429659287) (lf 14429659287)) (node (lf 11511025036863824265240) (lf 6641611576436974796824) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430150857) (lf 8265096220299510841420) (lf 14430150857) (lf 14430150857)) (node (lf 1908921) (lf 1107966880112705556) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221798021) (lf 3277089) (lf 140753326932000) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 900827139937992756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 7822320292945868685340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 138004279394336) (lf 942181) (lf 942181))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 9076861042636729712710) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 6198790635077291409424) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 7822203208151649861676) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 140754334384208) (lf 15638012073) (lf 15638012073))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 9298059812248247402512) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 9298122879135705120814) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 64328208916533) (lf 1153049057083326472) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 31337759285257) (lf 878300893853155356) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 7896026202248525037592) (lf 12416524441) (lf 12416524441)) (node (lf 761939) (lf 1130481580922486792) (lf 761939) (lf 761939)) (node (lf 9445872513899808129212) (lf 8560226080294565445652) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 7674728330355460833316) (lf 10134610055)) (node (lf 31338833174565) (lf 1135007172595253302) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 9298167905236374257692) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1130504672680280102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3195235) (lf 1153056760375722092) (lf 112710479093893)) (node (lf 1062952877763625100) (lf 7379400270195359711248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 8264961094718503436332) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 140754334679156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83417800140907063963435012) (lf 1134986279256350736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508531) (lf 6198808653873847435288) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544200348022960848916) (lf 7896125296833490157620) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 65428660084791) (lf 1153029266142167052) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 828746454143238280) (lf 1135014318951071772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 9298122867041077215256) (lf 1548349) (lf 1548349)) (node (lf 1126021967398977738) (lf 1130484879725854732) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 17249067233) (lf 828752495148040224) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1044936275599491104) (lf 1335431)) (node (lf 1818766) (lf 783720897659125804) (lf 1818766) (lf 1818766)) (node (lf 17248526521) (lf 7895981168451274506268) (lf 17248526521) (lf 17248526521)) (node (lf 16980353181) (lf 1130533258372415502) (lf 16980353181) (lf 16980353181))) (node (node (lf 92919001391241) (lf 3342661) (lf 7305793459875714990136) (lf 92919001391241)) (node (lf 92919941079177) (lf 1008918473160097859) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012103) (lf 7379517376979811090472) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041038983332) (lf 1130512371275055172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222791) (lf 3342711) (lf 11745222791) (lf 11745222791)) (node (lf 385065) (lf 8264916043329066860560) (lf 385065) (lf 385065)) (node (lf 12322920488879407054862) (lf 6715425586424339398702) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773485231) (lf 140746615422984) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 819738699561877528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 9297915701458217795608) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 9371864823832450269238) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023657) (lf 8707800029585975410702) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 1044949469739221024) (lf 2483200005)) (node (lf 29140078370853) (lf 1144008871808360492) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 7896017197248293535772) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1130531059885998102) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 909820592747806859) (lf 3457359) (lf 8707908145663846449220) (lf 909820592747806859)) (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 9371864816135868874792) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 1130534361642156102) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 7896017190651223769104) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 9298059828740921819182) (lf 53331750395921) (lf 53331750395921)) (node (lf 860241) (lf 7305793433487435923464) (lf 860241) (lf 860241))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974297) (lf 7822203197156533583896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761481) (lf 9371909871923351961676) (lf 1761481) (lf 1761481)) (node (lf 2089211) (lf 8560027921910960783380) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 140753863868448) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 954870335466537012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528711) (lf 7822338307344378200092) (lf 4899528711) (lf 4899528711)) (node (lf 1990885) (lf 138004682096672) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3473755) (lf 8781695128555888640080) (lf 95117487743115)) (node (lf 7315234829) (lf 6715299469142098378768) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 9371729710346070769708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1130538761970434152) (lf 16040960235) (lf 16040960235))) (node (node (lf 945853788350218387) (lf 810727101253836816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 9298077826646756917264) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 9372080992216517935150) (lf 5839151123) (lf 5839151123)) (node (lf 16443662549) (lf 738667307118886924) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428900450345598984) (lf 900827138327379996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499739) (lf 8265042148516679974936) (lf 499739) (lf 499739)) (node (lf 778315) (lf 882780298318929928) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 828744798566613014) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 8707800041680603316260) (lf 13355901063)) (node (lf 2751782921) (lf 954873083104755784) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453641) (lf 6715389554328785485864) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1130531060959739942) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 3211625) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154436111) (lf 8264843985735028801552) (lf 3154436111) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 8265042159511796252716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 666607513789169672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657363) (lf 1144003925214478352) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 6715317487938654404632) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 8265096207105371308084) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13798732086116386390070) (lf 1153035863212032012) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 33537319477261) (lf 878296496611885096) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094009373) (lf 9372080980121890029592) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1130504670935449612) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 1044925280483049504) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p33224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404a4399873209ba935c42d006e111a934c6df0e4946a60f291a8a4c310d49305263859a0fd28f9d1f3112d41f6931907ca4c30154930526784621ac413051b18d7246c2932c5690b0a111c83b52638f62421a930c4ab08ad47ee11881d106f647ec049525f83b23ff292ec2ff04bd496e31c821ca4730dec1a491cf2471496600880210d32160c22b525791ca21b22d5c67b0d99169e2d585a70bed49563da9086a4a70c0412f4929886e125c49452518102462a927c1cf1ff9493634c858323c9443e21a910ea4970e1491c524988ea124c366867f20ed1ab6356859708cd491e9188061120a0244922c8e51045490e0f5924180e202aa91fc045028648828e8c22f23a148e61189238a47b0be4393483784620bfc12f811110d2247441b523b8b5e11c291cc6a700d20982435c43708d52106118815503960dec13081ab10d624244205237855e12dc056437180f611ba1b6c37107d20db28b1c08122c548d682f900906963ee2785ceff1e360d2c7855233846a013c127511582ae065a387c02301ca4452385c70f0cba1c2a918c6a50d9948be34e8256a45b18cc10f522b8f7e1c9a122c22f00760b841225229843a489e0ab819ca44b06541b55223816e0482910c0b70201487e2039212a24f449c2fb5215830e485290ec6c304e1486e1ec842892832504447c3e71126223a90cc38b10f724ec490887aa42f10d434c84590c32162410952158c32084a909c3d90841484605b80fea41f249448947e58fca1c8a906c239058e00b2905d0ff07ae065a904c37d04c1481e17c8724a40b10bc0368466a407217c48bc909122d48060f591bea3ff08dc35f8676a3fb08c40e68385011a47ee13091f98e52206a0aec15d0b4e159a8fbc2a30d7e01cc13651f5815602b4037814c8fcf1f9c393485b811e216c8f9c925103921c648e8870a3e31ca447e51ef891211f46f251ed858a0c328f5ce99068a38da8f4c57523cf24b4464c9211191479621a84ad1253012c22b47498cee1f043a485f6902324a440891e391d2190a8f0c5ff0f8d477e2168444a3bb248c45051dba3b6404413a8ffea3b70a341408ff4a3b30df464f51d7845e09123e4c7b90f913e8e0e981cd03b23e8a3e3c7b90f8d4756216867f090611128e9c83110b947461a28681007e091a8e7c3b7110321944918880a39b055c0cc51cb897a17f426f41078c721faa081c1030026041a8e4c7bf0f061fd43f451c588021bd43e644e78c624712270c4e10bb2139a8e3c7bd0c2e1d943ec51c58f7e1fdc3f551c38bca087a3ebc61b0fad1d16299871521d506863de87d50fae1d1434986768337066c00a81a0a38308d4024869b06ba0aa412a40af971e2ddc209820e815b02bc00880aca37f01c405651bd80aa114a402c00f100a200a8ddc6e1099516ce03f85b2a37319143f091b7926a239a8dac8eb108b248442245b3886e16cc3608472a3671a4415086d8a36308dc1cb82a504dd46563408244a32310dc8ca4807861645cc3628437038211ca400c881110a2004403891b12061e0432b86cc801300240009190a35f0cec1fa51ada33a220a8d5c92311f946a60ab81c28fdb1efc3f651a7921222128cdc4372335469621a823500ae00b22b0c5610bed468e1ab836307e924668d186cc9077249441d480b901624628d1d19d11fd468634e805708a9467e472889ca33b249442d519b8b5e126423651998936465e35b918ca32b16bc24c8470a32705641fa486380a60d940ce480f901e218a8c8c67f0d9a453c223518f886e11b28c6c43708dd462e21b9184a31318343008d18a21718a43dd87150a421f8445fd10b117d461e3df82710d7e1b0c3f651858d8a11ba8c1c6c304dd460611b8270a2ff104c32448b9917224dc473517d8326061c016517b858a0c42324c6190c9145e621b8472a2ef457432251758d8a11ca8b9c2370d8a09c28b8c409084d45be44c8831923a20c28b6c40b084d45ae1ec83db174145a649b88b8913705ec44d883d921220f28b3c7bd0fad45964928896a2c71b14137516191ce233649b88cca2bf21244744815902a22fa8aed10711d1235647888d49027204c468515b8c3a45662048214a2af22744728860a2ab186c2815153880e44aa427c61d109d453630f914ca2a30024000867f088a1b348a7c897124a23fa8a6c4170429452e89f91498dbe1c1a8a3c875124224b28a2c6bb0e45450e162830ea283199c3368722a27f196c32e8722a27b205c498513b81821b94895490d902a243288fc3ff223d44e649a8926a26f1eec31787150fb944d62038420a2670f5c2105131879e43f2897c0f7042944b611c823b07e944ae16282f2a2531ef420a87030fb1444e3dc91129033206443b838a909324ac424512782ba0872439c92b10e5449621c843b0bed448e2ad8578a243156c2ce511f8c1a1bbc3e6511d866a0b1420683f4a23707e43068208a23305840ee5117881e062c1095115842a0844207819ca22718343e55111836a0872887c69908ad443642c872992462192393c7270cca1ca247ac80111ea1962885c90f127944260ab802ca20f24ac4944935926e24d2882c42107d20e8a881c935127a206440a8927117e1f34880c5d90a3d43fe1e690fd880a1082427c0fb0826085240bc817109d43ee29990f98c4e1912324c18d0425191e32485d50c8d) (ReplayFast.packedGroup 6 0x10bc14b86cd11fa248c45086ad0b55164e23580730f0241f435282970b261b323c0c46b20fa19e433f92ac8b2741f414b815708d607c4352842f11fa240c491890911422214233858d03860dcc1dc4571809612b49214169a4aa05a20d5c629237105a68388fbd20fa41e4352846b02d211e483b924d2106111c0f58fe902aa06ac843456d850a48e20d5c74306fe165c0d58781123e210a223cfbd20e211ac83e907908f241dc926908306920db4364844720ca0a141598b90888f421c235847520fa41e423c9077009601cc055827320e24934841867d0e860eec44189250e76244c83f875b0d2a15a48f24445808210bc47f88fd124a248c44b88a1088a111c23385710ada18ac25e83798bc623442ce4377850a4824161d1f10d9905a67de846b15ee3fa40f5925f20ee41c483c816905850d0e00981208587497c83b907120fa0a5c5ca85c708521e9c9514233846e0e7c8c14169808241f433f86a5085e39bc7368273120e421436688ff11fa240c4928923121223dc44b880311422214222844708ce180c25e856d0b26178c47088f1111a0ee41dd837706f21ddc1a1816907ce08cc00782c30cb1241e1398906a4bf11ac92684ad25212bde83c907120fa0a5c92f8af72109497e352837f0b2e20041dc4af78f3610a2483c04120fa19fc352842f0d9a23fc4928897088e15cc48341359ffa3ef47b881fd026a2bda929d25520e11c3e30e870e873308dc1cc524991d2231e49588c6a43b15cc8fec42d088d46161188260a2eb08c4353927ea2c704940474f2580fa08dc1cf921c920f1e548414823846e458a3f2c30b24b116ae3f2908488d7495423544738462494a235c5ab086e4b24792907d053241c423585bf0b5a16bc2e090851fd207441bf8b93230a4a5a235d0711e4a497c2d5843725923c9483e829908d63ef40199175104611d42e3849320ee4a8c3ca9085120e024402c8472904745d421b882300fe11c28bad27320f9208e0199071086e41f414c8fe900ba208c243907724924aa2411c43720fa0a64048882311ca21b439a92c121021af4238446b8b5610dc9648f2520fa0a648fe846b258e016402f917520c94b1e2499077006e41f423a82990122241c843d0850f36421a235c43720fa2e5424390770b0a015422b865b08d547f62d584371e4a17242e881e71fd23ff402e91fd043200bc01b807b20ee11c432d8456a3fb10dc83e82990272023441188e510da4b0423886a10d821b1484291fd20c94b0683e808100f641949368f9aa55311c4939c6bd24b31cd48405249a0fa020492c90652472420a483c8251122241c92452718bc62346468892111b9492683e82992491458e1cb9162a4db1a9c92e45ab9e4a41f414c9079090201842d587af21064b3c48288e5104649b4030842f0f46421483e848105321ebc84192cf11fa248c45086ad1fd21a94233858d120a239441192cb10ca055c938927320ee01540ce83c1258e070c832807724ba3e6a2d5cf2520f241f424092c9053241c49548fe90b564b4496085bf25994b4683e8481053200cc0eb92470cfa420c3d39086a5833c94838925f258149c6030907d09020a642c2927120ee49cc91852c38266023a960cfbd1e4a4b2483c907125523fa42d5806120fa120414c86c9172a2e6c96085cb09722e643158b9d087a156c2fd8577118e24ac474863e8b5741f4792907909021a949648299038a174496581e7104a3ef47fe8891006604e44839247160e16ac33c867f02a241fc93b9076a553018483e8481085e0a640e892c30d5a42143ca90830cfa48c448288e510464aa2967c67d24614b3692f8b9487331b0c1cc48278a3e02d445d892b104d1f9636187e4a597071483e848105324aa23f2d07d0e761cd483f908721021b7c3f252c9a0fa1b2492a82baa58f41f43518299085e120403084670d5a16347f4807d0386055c936cfbd006649b40485273806e41f414c890511ca208c939808ea58b453c9185249a0fa1a8c924518581024612961d07d09020a64450892310364aa2960d07d090210bc2b4858524e241dc01b8447257f47cc04852b183de4ac295ed1f901194aee4378659112223ea91dc07f247521060348840910322041dc446f8d6e10dc03a846ea5731acc36c52b78d0e15cc3ad52b585060df48e79208906b248c41a52b383e24ac602380aaa4c31a3c930527580da49d2957c6310ca949862c29260910f24dc44383e6a55b49c48f29076a5571b8c392525d846209fc92e52a9a4e6024a04ac68d01294a9e9389264a54b19b439252a39f7a41c4841836d069215cc64b52a186f6499a94fc1f1008e029a94ec15503514a6e21b86b7094611ba94cc23722c54a5e3c783a6a52b078c0555293880e0bb2948cfbd20e2420c1b6834917914a3e21a8456a51b3ef4945c1d51ff949d6933920906e649d484252898c32084257bcaf7250f102410752859ffa108487f8409170244540fe8fbca5070e84940c3e9084120fe491883ea4ff0dec1305277886a014493b52718b0a161c9389076a41308c4904523b8d6e10dc24f923aa4fb0e541fa527b85f2048293cc42f070a1ab49339257a4ae229293bc4f708a949d62d881c2a4e704e47fe52718d0e420a937c7830ced247e448891e913b08dc137480b90162272936c1d31ff948263579208812b1b7c38440938126)) (q (ReplayFast.packedGroup 6 0x224c05a487f912621fa428c89310a120e64498838910723c444148b591e223ba459c8f11181224647888b4901b2244406482591222092404c8e51011229647288a48fff243c3ff48af921e22ca455c90f115522a649088a890eb248443a482b925620aa414c92b1051228649588ae910b24dc4424877926e21da42bc90910ad215648e8854905f2494417400f9246003a32cc8fb0cb1225e47c86588bc7238c2f1488b91ba178a444c8df0bc5221646c85e2910723842f1482b91b6178a1f3c88b07cd20a644483e6816b20ac05a47ff905202d2007c7ff001d2026404800e901b2034007484383ea48da400c06d24cd0dc621b83708fd708d491742458d0a09120aec43b02b91fa621c91ba8faf1ef43eb47e5852247423ecc43523791f5603f919a8fa701fc8c847d18d7246ca3a6c7c10e990b3e11c82ce8f031efc3f4477f8f7e1faa136c23704d9132e21c84ca84af08d412b4255846a0952128c23504a1094e11a825284d708dc1354453886a114a22cc43508b116de3de87d48acf1ef43e944718f7a1f42235c43708e10cf611d833c88ab10ec2b3424f846a093a223c7bd0fb10ed6201911284e310d422a426f80fa46c2083c7bf020d08ce0409172826b10d48d040af8c3644a2004c4f108a9001e1f783a280031dfc83c800708d61e04036906520fa000414b9071072e01c4139823704de1afc92c40018efe41e4003806d20ca08dc0338f9b08d61e040388001015e0024838839704e1002605780010efe41e4003806d20ca08dc0338f9b08d61e04038800906e609c2004c781088e055c235877f20f2001c057806d20ca04d42c68009013a11d4038800104664214450907d0d4a20041da833f0b6e0672223c46b0efe41e400380671f3602bc7fe81431ee200044508fbd03fa07549438b76826b1dfc83c800700ce3e6c23580af1ffa002404e8001114201b483282370f0201c409a8447072e41c40ea8fbd02ae044c08d845f805a19a41364447846e09c608d826a826b118c5cd40af801211d4235878100e2000445080a5009641dc2df80ae80130004450877f20f2001c0338f9b08d61e04038907d237e02ac0a1804b008e3ff47b890771f7a07f423c8c07172a4a241078cad081e05c46494001800216fc235877f20f2001c0369065054608dc0338f9b0f0201c4004809b028604d4223845f02ae044c08d802d0cd209c222fcf711ffa11ac3bf9079000e01b483282a320e222843c08fbd03aa4a12223c00103821e0209ac77f20f2001c2358ffd114201b483282370f0201c483e847920ee111c21a858508a6479434a8842801311ac3bf907911421e04038907d014e012c023804520ee11e409a400188d61dfc83c800700da419415190711142019c7cd878100e23ff400480a30136050c7b880010386055c7de81d5088e4a12000c77f20f2001c0338f9b08d600240a18f710136028c0369065054641c43c088a11ffa0004217907d06e6220c22f92852462075447f89031f7a24944848157112e2214932891e88bf1dfc83c845f000d00263bf9079000e01b4832846b0f0222840338f9b1ffa41f4352807111a2029c23a8883095a48c483b8903001224242b4888511ee070c01187e5024123de3bf9079000e01b4832846b054641c43c088a100ce3e6c038837304ca0ed41dc8121067e0754011819d1f7923460098015024209940e140af9ffa22843bf9079000e01b4832907d0d4a11ac3c08071014a0054023804503863ef47b8839703fa41c40ea915115ae033405744479f7a22843bf907103aa111a450c46b03d61e02446c1af00590bde089802c84c31a9c11882c304c10bc617883eb05ed1e06450846b0f0201cc7f4806b111a41e2450c46b0f0201cc003888d8d8a12848c64803892e46323c0cfe90f0241921cfc5e307ce0e7c470478180d2001c3bfc46b20fa1cd43bf908088db10dc2c6846c8eff128436dc0750b571af48c6459380ea462a22bc6a50b2646ac91841698d2a49da003d25502d241e483e9071000e11d423c9077251a11ac025843520e207142c2845708a6198c34a88d115ed001e003907102d241e42d5928c800f05a40e2907d20f211ac832823700e6001c23a847920ee012c05582a320e24a3423581c50096029c21a858508ae114c34a884315ed0e7e478888c800f41944839255000d0c1e1518073046e47dc35f83071005001e8388fbd0f0211ac0398169038a41f483c86a5085e0a5c91888fd12462284233858d000e0e7c8424007a0fa41e4352842f0f020a5c91888fd12462284233858d12062424442891b11fe249444b88f702d207143568fe908d601cc0ab81c306e641f414b8781008e0ed419f819d0b0e4a9c84180070e8619643bf86db0e361f6c8408e6d8d7e1c8a1cfc39f15ef493c7f4439f82ae0e7a48fc3b512270cfc0ce4907a4aa05a49459070910711ac83e867d0cfe420c9269076873301cc151839890df22444374865850a45d22c9c231085e2194450826108ce0dcc2c681c2873f0e7c0e1416982d241e483e859308f241dc2c2846b23ca1a5444148d1808e01c442180a6910741fc39d907c9087055c8e6802d01e218742638500900709bc1c9c39307e9164e2c9906524a616ae3c0846b03e241f435282850d9a23f4491886522ea3fa4038815724e9164e92a90710b263fa43c0907d0d4a) (ReplayFast.packedGroup 6 0xab492147e580da01c40f580a7002600bc0248045211a3e0c16d91d7232221622c9c06906f646121ddc3bb21ae01d42509246888b19fc33e90c5249a43d21ddc3bb213a111486284ad0b2611f487387e521ee194c2aa47e58d4e09f4091814702923e847c185a7816620da2c9c445218a493487a867d095a0eec84e806d0d4e09f4366826111fa24041bd872910aa3fcc4328f9b03d601c422b81231f42055c0a18fdd1f0641540fe81d5045511161dd909d00da1a9c13e8ee71dd219fc23c923104c20dec7f9844503d601c422b81571fb90eee8e290ef077612fe259891287774714877829712063b9c774918b053e4234117868107760d1c1a290f51fba493402381f10b0e43140ce804302a6055c7f98593085a1a9423c806b246223fc47e9165100a47748ef91fd097e119c301855b0c5615e4464888a87774714877918b053e423434080730776169c7ee43bba3160a7c84691c521de0a5c492890300e61f9442f91a70776029c489908d02923e0c178905505b607545d2518ba38a43bc14b890300e64acc7ee9273192624948c580ab0cb61b142e491e521ae11e4862527386920d1487a908d009246ee34d8254a31701cc44e91c521de0a5c1d5892524864a041d2492580960124862918b2119240e49289030f5643ba481c925249a431419f807307560a5c33f918b211a012414f927f21ae11e49188903234e0eec055928501490eee0e283baa31719fc03992652376462a492c33f00e60eac87a8925211a0db4144868924e60a9c87791bb0b4f169c8c5d18b21ad169e039908d051249cc15390ef23764a7c0f880471dd64994862858508a64a2c23e90e7028e152c27484ed0ba6169c10c528ba46223fc8ce8247007646f47c15265808611e49328246a37711d425084ad21ae43149188043237623fa939c1f1008e4acc05284a1096e435c94290ee924b43d419f807307563bac024829f24e643bc14b867d24fe435c3528925250a02ac0e285c90776469c48186cd08f2431434e91e4a50b11d425984ad21ce43148c38f83028646fa492c925015149fe14f804909424a64921927b866a0e9293cc65b231949de206912a836306c40af51bd828605248de8fa0a4eb01c40f480aaa4e70ab40248073245d49b63488252a4cf1cfc8775265a33a23fc91851d18a1a474242bc0b305b600ec0fe80d31066215c115525f8a4a431411e8f8305e213fc16d84d51755497644f880f048d49661468275051243bc84e826f215d495e1a287e5235a0eea92ac2e7049d164e2c990d6a4a713c4873524fa1ce43143478008a48f1cd48e85237a46e43ba91cc91321dd48de39a90f0a45f1ae434891fb913a09b412a911d04a547de34e8254a3e31a7412951d5a37a435a48cc7e50d0224628d0c37b22e521968d0886500e23fca8e8c5ab21e1472e28b90d6a38b1ec487b51bf8a163e828dec50b21cd46ee8ce8246a373142c86b51a18096029c0e2924d253e07ac8d051b3907a217a8d8c04b095e02a28d5c3ab074e0dec65251a19fe63f742b690f4a337062c207861d0425244e39f90e68bcf010c8fe82470ad2244a282c6a7050e097a27fc4ff0bce1412881c729232a2004011910281631ac40368231085e1ca48ee91951002119c05881a7001d4656358806d23231ca493d825ea30f19fc9628e6ea3070c2c35f918085ef055c17b491b8616246a8bac8ff22ca14ac8ea517382aa072c0d4516f878a10828a8c643105623a249bd16523bd08060f88200924b17440524835906a000449284b7126d44be3599268921f1a0c059803d05be035c8b791de906b00042858925000212dc250890e873f187483c4111906a0442100c569033107fe0ff8201073d44a61f58214872b0e540e1511f80d22192889c639043d443e33f86cca21723f4918510386e6070a843c67d0d9939be01e8e6ea10b1a1c8fe5083834a119a840c585251d41fe17f825ea0fb012c83dc68f04e124964928218a0f310241095077866e057a838c5c9251d247648e90730502418a837c633043541962c4910e9ffb01d48c74fe9854e1ae436c4fbd8c7208827cec4c7017d3e66404886c95ef1a3436c492595ee2494023804b03d6087c2f585e50c66174c3d5858a924b01c40008925231e2bdc7ce82af1f313e767ce80aa95ef01c48c78af69f3b07a47cccf990a1641ba7cdc06505fe1a9c12f4f71a4ae2002737c4d523a91d3634a82708dab1b543cf87ab0e9a19da492c92524852e5635986d90fe644fa57bcaf7000124960388001124a0a9c8c78af7921e142c49bc73f1f3924ae06e802c924b0eac15983ab12471ec4214492180e207ac053491f8ffa10a248ec29704fa419a48dc6bf04d9243e39f907a92131b1423549078c02190a47dc7b9220520de032883691f3120492348f7850647ea1bbc6a706ed23c602f92b491df14cc88548e5846e461a004c4350011238e02d926c91c3017c92e48df80da49e2356c42f0d59237603692a091b708bc8ca48d98f724712468c527239508260fc82089183187489747cf8f721f3a121c22f048509061178240848f08bc123420b83f2082a106c1f90419081e0fc8206889310b422442638462098a12ec23104b9119e217846684bf08c412f47e38f761f8a3efc7bb0fbd1f763dd87dc91271ee488f47cb8f721f2a3e6c7b90f991f863dd87e0816b))) (q (q (ReplayFast.packedGroup 6 0x5d40b38a051009215e33c869d0d36215c862528d80fa0e5c44e528b894a439a8c6c0530d360d9412a44a784821afc25390d70102244c24c918ca50b233c2cc50f780a2114a840c4932101129e25390c500d23e8428590e7094a43dc329854d0aaa13c40a544a78d4a01a47ad848105323e84095805b1dce3ba401b867f011e207440d850b0a2214548b291dd21ce477c23384cd094e030487b86530296154a940c681124949fe34e805708b1493e16783f4a46f1b8c167521d80d23d6c23a847b243a1b62917c0370121472e922890500d23d6c8dcc4812461458e018805b22c5208e14e8822a35b015c94750f1a33a2492640c2c3011916962d485a50bed05ee0bd8246905b0d140494241848248da355c13b21cd1aa603491bf1eb51436034813b1eb5129e33f9196888b16143ec424180d23d6c120834582724152152c68b23be475c26682d1244109be34784a70011090628684bf21e201a47ad8eeb105a435c030826f088a11ec7c190c5006249847ee82a5103a206c8ce872908e6427403c86ab211a0b6c49282410d120d148d642a5a4c23f740348f5b1f0600c48df808c84df43c441690d70d5201a47ad8061097e09bc862868f054a4274180850904be439c43684a7248a002404780311f050a9613790c521e220b486b80691eb6018428684bf1dd601e435582a50a12439a355c0570d550a9634784a700123e0c0348f5b211a00d4047881d233a0bc416d89250482320434482a521ea42bc1a28fdd0a270154832400980a20022137d0f1105a435c35480691eb6018428684bf1dce3ba401b808f0a1e144c284881d103620848b2919d0e52477441f91a708e6119c84e826f211a1a2c4929197a3fa477c301855b0543138c457888884df01e435c80691eb6018477586ab0542014c44e8fdd06e609bc7f981c9253909be35c8079054222741b98eeb0d56014c7ee80691eb609bc85781d7077120de34489248d570a8491744738d5611ca416d0f10a1a46f439b90e68a1b43c40348f5b1f4220b4394924f213a143428b90e721ae02048cc482da32e42bc93f80691eb604ac02d84bf21e2206c416808f011a4a047c180b3106e3f748dc91ca906f4a047c1847500d23d6c94290c508f620dc86b5285a4fe1a3c02a927304e2423426682db01ad4a0622290d700d23d6c41bd23b106d49fe0348f5b005e00d4019908d1fba49ce155869124bf0d6c12a519780d23d6c8cb8037006643149308fdca32f465c878524f8d5623828d9c347249d465e2868517232e46cc873519780d23d6c095805b097e43c428b925f21ae3fcc8cb81d10102023484e881b0d56499e39488e0a4bf145c86b925980fe465a92ac68b23bd46f635b91bca49f1a2412351ada1ea1eb485743b7a35a0eda8d9c49b21ad05ee8d9817a888b01a47ad844508f60144862524780d23d6c91cc1d920a9327e12c90af1fe60e9c1bd8c9e827704ec82a521d8d1e43128fad1f904bd12fe25f90ef00d23d6c14a91d18f6e42ba8dfc1d320a946f624d8370a37301a47ad81c924763fca42bd21d21e920de1618ff28fcb01a47ad81d1039242bc1ad8fdc8ae31ecc87b44bf80d20a647ad412982524152222c0691eb611d423f847b249d0eee0348f5b0587073482a40b186b24952034c7e5016209cc0348045077642bc0fa80ab00e646e484e40b180d201141dd90af03ea02c486b80750942029c0a4814321ce47447d040b180d201141dd90af03ea02c435286b121de427425b82af026f01cc05540b180d20eec85780b121de46f442140b180d201141dd90af03ea02c400d807300de42747d08f9b10ce467439f90e70966052405682a9211a04dc23c90c509e2114c080858505a23f7401f88da826f11140588073213a01bc7d082c31f3502c60348045077642bc0fa84bf237a029a034c3bb215e3e0c2b88ff3026e09cc15482af05464234877909d05b600ec353806911b62164394907f1f4201bc41b84750942028c05890d6906f04dc13983bb215e0a8c84e85711fe601a415790ef0d4e0aa48468f8300760b6c46d88590e5241fc7d0806f04be0be40fa873f21ce051c1a180a6826f3e0c1dd90af03ea04dc87384b3015a048c0a38fa10166215c03a807321ae4274358883723730a048c8c7b721dd215e09b90e7077642bc0fa84b3015a41540a38fa1024615c47f98f83256202ac7ee8049038e215c8464137877642bc0fa91b9026e02ac25b9266826f04dc7c1804b0092431484682f105b646428dcc07500de46fc86b41378a4a0eec85781f5026e012c25691f4826f3e0c09b85711fe64314216803d09aa48e49238fa10166018c92c8075237149662b88ff31f060eec85781f5256202ac7ee804902aa423411782db001e20b406b5247877642bc0fa85711fe601bc95880ab20aa3f7402481c724be423291cc4a1096e435c8778281213a1424285807321e2246c7d045718ae21f9625984b7247115c67c187e50ae2431401e8071077642bc0fa92b1015a490c7ee812300924234178925905b61a2c492885d1062464487381471f42415405981fd01a5464629284d509fe320a3f2c3bb215e09cc15482af05464234877909d0d021a9c49288590e523e6c7d089130966051c3f287d521ad462e0378143016e4652492c03b05b6475a1ddc3bb1207471487749018f5643d2432c4b70092) (ReplayFast.packedGroup 6 0xc84282436181a601a47ad80c5211a00d412080d5024a427402f84bf160e023c0a2881d21e23e0a069c0d5048201a47ad847506aa435c24080d321dd0d5603d85aa81a70904359921c818b09040348f5b018a034c23a85ab21ae120487786b3035b1a4436c40d3818a090406990d70d7a16ac0bbc5bf22f1034e0bb80d3232105de0348f5b035a3f7401980d321de1a4412080d5024a427402f84bf1dd642bc25381d70122207441d8355002a054c0ad825504a60cfc206817686ab090406a8125213a1ac40348f5b00be06b47ee8033097e42bc0eb809110364774233858d0e5220041b9881d22ca129c06990ef018a070c1aa90c506ae24021aac69100ae0d521abc57321090d562559070835b034c877869104821acc06280691eb60354092909d00be12fc029927304aa42bc253835506c2055c0d6881b248e1aa404841ad84820354092909d0d6201a47ad805f097e3bac394825f05f24aac1fa40d380d23d6c25f81ad06ae034c7ee8053231a0d6c87a82550cfa209a069c357035a090406a8125213a1ac421780691eb6017c25f80330122207440d872923ba097c23382f901a60d7487a867d11f1034e31580691eb600cc8b28857018a090406a8125213a017c25f81090e223b9c77482550026015c0278121218a3e0c091867f23fa39bc069855b00161f921abc1ad04820354092909d0d6203140348f5b00be12fc77584a711c63f740198091103a49148b2883b120a215c84390f5123619fc862805704aa094c19f835706c623dc0348f5b00663bac8d2815302ef41541fa817705c607f47c1491b897e01a47ad81ad094e238c7ee803311f123de00980bb23460952471c0c5097e03540348f5b231a055c87a867d11f21aa601b8031218a3e0c05b91a4835b01a47ad81ad077748e485741ad80d23d6c0d6835b237e3f720d6c1c507763fcc0d682c38d523f720d6c0c500d23d6c12080d5024a427402f84bf00a6055c12a867908ad03160348f5b01aa01dc7f982c3035a43bc0628912904f1a74862803711f103160348f5b01aa01ec86b81ad21de12041208125213a1ac421780771fe6017c25f81090e223b9c77485250b9a21b440080c50126207440d91dd08ce16542c881a70fca43142528117160d1f968b2805f046200dc33f880523fa477c26186030a3e1f6640a8888818b090406a8125213a01ec86b80691eb6017c25f80771fe606b487784810b9a21b440087d9018a00dc25290c4818b14940348f5b09021ac4217805f046212fc7738ee90122207440d916523ba119c2ca81a7094a201486284c30cfe465c06291de8fb3090406a8125213a01ec86b86b100d23d6c02f84bf00ee3fcc0d690ef09021734436825f10021494217823102121c4477387d90122207440d91dd08ce16540d3880520aa130c1608131104d1f660348f5b006e00c48628f830d3a00222e6c4bf00d23d6c9228091006e00c48628f830ae31a742528008894f090406a8125213a1ac47f980691eb6017c25f90af074e327c46e81d106f623dc4368b93248a17340488ca7006e14d494590c4835b090406a8125213a01ec86b80771fe6004425f869104aa0cfc3f287b7215e23741bd91ce824b01e448d40d580d23d6c253909d0ae2035413c812500a64232094c6a70d99035609480691eb63e8402d80d5218a00dc954808f10361ca4253909d035a0dcc17f825c835b08640d6821f0ae2055c09480691eb63e8402d80d5218a00dc954808f10361ca4253909d048218e431b81c300fe435c358923d04bd06b62b881e7043104a67d080691eb604a412080691eb60354862848721de1acc23d90d708ea21ac2c6923b1fe6129c84e8fa100b61f6440d883f20aa07340d6837b23a11f6606a90c500d23d6c23d90d7090e43bc91d8ff3006e3e8402d8c8081ab15c4253909d00d23d6c7d0805b00aa03547c1812524c216148779065211a00d447192a3011e11d424492530fb1238e40d872911c541962b880550b0a03547c18fa10d3a49fc84084f123a904962b884a7213a01a47ad827905060a1c84690af24e643ba06ad25921de15c402a916320ca43d433e84a7213a1a9c0348f5b050e3e8409280b300b609042c2928f08a6196c32e869d099a423406a8867240f481c12f40d580d23d6c018882f233a03548d9824703f642bc19f81f30335458e23a91628ccf199c9525163894e42740348f5b1f42496487786a7050e458c933881aa4b349842b851a1809e094a2b8cfdd00d23d6c2b890af03ae129c84e828300663e8402d925921ce04b4046881b0e5241fc7d080691eb6016c253909d1fba00cc2b890af0506075c92c90e7025a02348d08ff30d621a9c86b923b21dd468640d883f234149667ee80691eb615c485781d7094e427414180331f42016c09582ff254e0234877881b0e5241fc12e86b106f6435c7f9849b24b115c67ee8571254e43ba954d2a31f4146b634e91aca54f129c84e80691eb60a1c0198fa100b609040958f9b10da4914046808f039212242408ff321ce435c35e87d2a54701a40948f5aa5434914047529d80a649ca2f3c68b0bcd240e31b821e894f129c48147478e8e0cf2948c04d086a1624016845901ca067a1dcc3b9215d281634e805723f5059e136911d1139034e8b280691eb600c442b882f04a20954168805701a64314216867f23fa)) (q (ReplayFast.packedGroup 6 0x24d4471c62f11c5247e1ed891e9dd324fc45a8ee78a4e18fa737c3fd0eaa1f2a64fc32b0b3932061e1842081d71fe421440df81d6037c0164b95866a0daa49bc695251d244e1978912924b0b9c26e487b90f61f7a48dc4bd09b9244e3aa834e92031bb426e48fb865e0d3e1fe834f0f9523de49a87e08ac7158c0af48e38e2a1f8246ac3db0841230e34b82548f2f18c421287970f012296203842690e303bc8a648638e9e0daa1c4c25b0711215e077820e90ab12f428f483f87b610a241dc8fb0fc120b649888b50c7d209e3fa842690430f1c21044bf8f761dec19784be903f0f1c212480f8c5e201e25e87e2900b030437282f28fff1c743f047e582da08221a7d147069d1f8e3f088bf0a3d1aae3fb84268cf31ff431e4195832a084a31ec3d1085117363b385b68b13220c49f4587919215d2261c7650b6d12fe4a087e2893f184c83c43e78ef61f7a1ddc32f110d0ee61fc860301a20ede0ba820c8707046c916438187ae10a21b2c4e3068a08321b1c7fd24350d8608d8310868b22bc426432b91aa24fa173c89112610b8e49788af09c50b66077821485a70ef487e42c380a6093a160c26506190ad63098214848301fc8c7422d878a10920d4c68b1249069e348819f8092094a0a9c289124903568d98347076d034e02d812b01190316117842f103a206c8ce872923ba475c400846705b20b4c1c18381034e0f9c40284c30ffd003e8e2800e816b055c0f381c2812701dc88440698d62097a017c9250266216a007c0d5048201a47ad800f00b2017402f80611fe6427440390d6801f43bc00790d7048203541aa873f06c1003e87780691eb61a94240800f005e00dc0198031218a3f747c18093016a07cc0a94093a1de1a940348f5b0902003c0178037218a00cc7ee80311f06031423380d3211a12fc47e89050e524914161809282a7034c846869d00d23d6c87784810d4a02d42c2835b02a50316069908d0d3a01a47ad90ef09021a9445388a5104a241405a835b018a16140a9c15324fd031625f80691eb6071441640b581a6423434e90ef018a12fc06a80691dd6421c87a83650b1249fc0a982b900f202d20a9c25701f6066a049c5cd0d56024a05ac0b70d3a10d411a802d02b2060412b82e705c60fd2007c0691eb643bc24086a501a6423406284bf01aa090415a881b103e491439491dd107e21c448284670586067c0d1800f0a0a427414e81ff215e0dcc84390f50d3602d40fb905500a60d9409c825705a20caa05ad17303523f740a980b483ff01e48c140b58b0e218a007c0d3211a01a47ad90ef09020ad440d91dd0d4a1ca423382c31042469c06284bf01aa090482a800f213a01e48c1829d06e60ee2007d0ef0d4a01a47ad8481056a206c8ee8467033e164439482c30c56207c42a842f097e035408482410e223b9c7748231100210641c081a7001e130c1608139016a07fc1dd40b5898602d446185e30a3e18f4116419fa0aa035487786a500d23d6c24082b510364774233858d1fe612fc394819f213a20041b98077103e21541618345215e46a47ee849f06c607b40e143639f063fcc25f80d500ee008c1b19194893f07f41ddc0691eb604e4115434580d203141d582b8833f035403b80691eb643bc24082b510361ca435291dd08ce0b0c40f88550482460c185819f1fba06e4069908d00d23d6c877848101aa01dc22d823520aa04e41a28f83009e02dc09091a5005a05140da84b913490d160fe822a833f034c84684bf00d23d6c87784810d4a4914482908721ea1a6c06a8077046a014c1b281572396095c33f90c5086a4a442c4920d05e6104c0cf42c38b1a034c84680c500d23d6c1a2849f1fe60b0c14e83ba858701a406284bf213a0ae4400837323520b0a24fc0c5097e01a47ad81d1034a42bc400829d21390d1625f80d500f201dc84e8ff3034a200215ac4bf00d23d6c1a2808e81a7031406a8069047a034c03c82b481a701a47ad90ef01a6435c2408061097e127c7c1850d806a04cc42d9280893f01a411e90ef018a035412080b7056a0c2c0908363828a244a069c23d018a035412080690d7a01ec8bc82b501a604ee31b821c81a707048c140c581a601a47ad824101aa049484e805f097e0314846803506c6023c40e919d02760d5424f8f83124a4a0434590ef092a431224fc50d0482035409d807b06aa02dc090814521ce1cfc24f450d81a601a47ad824101aa049484e805f097e0314846803506c6023c40d872902760d5417c8505093f127c87743638482035409d83550a1a0d8624c90e682770d8c0348f5b018a423401a84bf027621648eb83270cf104ee33c812321ae0d8c1b0824101aa049484e86b101a601a47ad80c5211a00d402f84bf0e52097c17c813b21ce129486287270c721e043298553099a477c44f880f0636475a09dc0691eb604ec33cd0d706c6090406a8125213a1ac406980691eb60314846803500be12fc047881d1036467439491d70636097a1b1c0c5211a1a04877868912010d861b190ef06c2439c12086b301aa049484e80d300d23d6c062908d006a017c25f86d90cf21a3c8628537011e14a449b881c86c3090435986d90cf244fc1b081230aaa2e54354c6310f010d8e48980c5211a1a040348f5b006a12fc1b0836310b2129e19391d686c701a47ad824101aa049484e805f0e52) (q (ReplayFast.packedGroup 6 0x70a9d1c01503854e86039889ca73f1e3c0e083a4a68f068c10e44d78c12135c3e6511d866a093488e87c1268d480e901875a91cb18e4472539d8c5a4d0a9a3c335223a1f0c9a3539b8aa61bc48204f5b8ee23d6a9ccd12503411ffe388877126a905f631787fe82f307b410e400582fa00140bc539784764dd29c1d13d264920161f788048ed71f0c9c1424d881a09343b58368911b06cc446539580de02a22b1c1af0ac514c6298845d0a354e4e30687cca703047c9c05353a10a0b9c9a9539182123ef29c7c74310154e3610f80b726cd4e2e31085f6a71306140c8802ca6e7032c9b95225881e48929a9c6090dea4d4a9c3c1bf04394e16263936691cb239403c9112a7070b241fa5381823a00b29bfc18100594df610e91270385202e4058356a6f70da41b5805304a54de65188a350ced4dde3778d06a6eb0cdc0165373915e4d429b8c18500594dbe187936f06214db6109936d04294dbe03c889ca6db0134080536b842a084c02692208f1b1e341b75359881a4d629b4ccbb0d26303a9b3c21d043e01dc090536580a211629b1c02303854d8630e904709ea08529afc4f50aa54d76376905684d701cc135535ba6564bf4083535985de4d5e1a983f4a6ab18e43f647218e4219da99cc61926714d4e06693518a563e829a7c10922254d363c5932a832b103c0ca51a58dda46929a5c60d25114d26449860d227a4a229a3c6770f0a09a41d153458dde415a3c6c3ef05e91e163c2878d0ced4af62078212805f0a2c01741ab8f7606aa7f4c4b51fd1499613f92bc84bb017c12e434587fe0d12286c28d0a19461e34592648e1f11f48c3401380261c3a9a1c41d0ffd4d063129120a5c319f497053178d124c5a939c3fd24e54b1629392c4a59b0894966408d80660232487c127121d1f961fd87e4872b056c1ca507f80ca41fa2b6c1cb0ad94b4e1ff92d287cf106c1f3532788224c9a992c40326494c8603a9320a4ab010c92a406980da01a2737c6051cdd469e20591a686af01041ab42d988260b620cac6190329420602a90808163013c0584f9b85023e6a356c06b0d594cfe2048648a3e3015c8f852678c3e499a0d3c2ad034d41f6257907c9213020448447eb80ae1faa99ec5fd267714f432252d38c164b4a99cc213042a02dc8be48638806183442491070412218c1da53378c0a05bc2018208a66b09941d043e78c5a0f9a999c60725111a4e3058692a6631894483532f8c864cb68db87dea65718e43c045e3897a180c2f15329836a0e82993c7670acd473e20591cea64b1834105526f8e061f5a349c0cb04150f8e3c3926e871f1a4c971438d871e0f8c1c652ad8c56156c956859aa64700d434088f88a0b017c2825321893a4be22f3d165233a179a237c4af08dd4c7e021868b23f94c76038815703c6070a98dc6df26331af439153178696091a130c37b04c14c562778704a6270f5c158525d8d16010c92e531181e61c12987c0a7015207d4159525d86ae0d2c92e52078d6201b43949206a61b010c34591d6a6174c2c56e816f15e54c2e0ba817115a94c26095808ea60f19fc8ef48e18d622382982c491260545de8bb87cca60713bc09a52ff809e4bfa980c7af0f6a16da405c80b256d4bfe34b82eb04a54bf635d872482f71a241a5817aa5f71edc1b5425d84fe0bfc0e8837b01a647e412e52f982920114054485b8d16010c42d91d6a5ef09e404752f580fa0e5c13552f38c1a100c3e652f18d7a49a2977c4cf1109455e021868b22ae06a296ec695009612a496e5157a2ae477a976c6610cde1c22050c0a10db149ce0b89272a5d71fbc2db52bd80be4af423951d3a3a6035a974c3c106d54b9e3598722a5030a3494052e580c2119a971c6df23fd19963328708a5c31a8c36652df8d2a129496ec4ef04e1023602e81c901194b6e059812701ad4b668ef92d7a3e6023a487c4db121d4b562d683a4940b1b140408a04a5a7034410543458a4e17f4068820b068a4b12968c7c30dc217da966c6010fc94b2e8a6804d247106fe0dd81bf00594b2631487bb03f2180441552c7886a10e427d52c58bfa3e82960c6370382087295ac601044e4a22957c1b5043106de31b81b704354ab628d92ab902a234a954c637036e0872953c1bd04314a96300822725124a8e8af8642a52314d4313928b8c02089c94488f3a2be191241cc83911e54a261ff80c9041542de2aa84fe9e9b42dc7a6847b218d49ce30287550f9e479c8915267882e16da846c61f211948e630f92388f131e2431a8780a4b3063494448d98bfa20b446c52538ab62212923c265074d48ee30182a081e303c48a65239882e084a90ec93b0fbd48360788210a3ab1fdc1e751d18182083a8e7c3db23971fe421247978fee102c30887970b6d47161ed90f0a37f102c8b343cf880a0f3c2124f839f0624b28d3c7f1084920ee38a883a90c70584431509d87fe0ee43aa8851126642728d2c6090f99468e3fb92ae84a31a5c12851978812207a8c8c4e30bbe18fa8c1c40902c2083a8b9c3a322c71dc489b51479126249c884c93521eb106c47150f188121092877c25121cf1a6c34b8446a1af03c48ad50c5881642be3fc8426a13b1bd430487cea11b105c8b350858c122362838c4170c9141964989055916a3fce299863e9fbb05842bb4fa1897a138a7c1c8c90af13d6e0d1859c9dd7) (ReplayFast.packedGroup 6 0x4da2a1dd34322724692a1cd1390f9950be197942ea85348cc161820ea7e71bbc93953e58c3208521e6c3c3079a0cf2003c3cb04ca001c16053998d2e095a781c15b07e91f9e3df8417225a4e621ced34d0f12070a0adc39d02b51d8e3aa81751e051d2e02480a48dff1bfc3b185668def1bdc3f3415b82b61d2c19e5387898650221dbc3fb0c0e0eda108c61d03120842403c41b0c5e1c5440340af914a20fc9f293f3015e0c9c5d8822318411f2631b9386815f2294057434182da50a2057c0af27c90b5e1fc82d7068e0d043e4543781824532a0fc40b283d50d620584c2815f09cc057421181ee0842a0ec33928391d263608748a70b17b49c2512382e2448aa17c2bf07f220a2a10c08303bd1f3e1fe87cea83b0f2c99a54198e4e1b1aa04d23925960672a01c5bf0aad02be05793f388124fca9bbd3771b821bc468c53778dda4dda937c41524dd4ca620a83f4879309941e49328a23702f428046fda812446a280c6150a061bf428041e583ca0872a00c6970e091d1e3a38fa58046007409046fd88961552057c6fd28420b1405784070f7e4fbc1fa875d181e50746538c9b0c721fd43c488d52392331c5ce833d034a05b40ac815b1f490e2e1d7838a8ebb101c3ae53698dca0bc21ddc4190775487e1fd816d276e1f92661c40328011d763fa93f2815f02bca1086fd199a101ca0c93ef1b1a374c2038c79058a44cc5fe816d285e36a419783af280502bea10921f286a1ef437e8415058a0fd419693ef1936303c1fd81f90f7618bc0578cbb26d2182c06584bd0a56211c426884b110a22bc43a935109be1b948e382ef198608f40ba856b06a102be20a87030eba02baa1ad21f1996508437e8407181e18349f78c9b07f60b1446a8b9d02da1f94425885110ea24cc9c986e505de08f4a0e8ca7065e50aa19dc33b074550ce33586710e464fc2a18c023002a03faa17c40719010d3e3aa860502e20d3aa16c7110fb950ae1d7834ca85305c4635542787fa4692a12d407227a39baa11c235046e0acaa10d21f06423242a0fc7f9103d130e30b84c2a83b0f1c89a86fca8371c5438c8d5ca8331fe49f9424b849603e4178521fa43e1bf2a0bc1a51019505619c83a4a8070fec306940322353e662178f98a81f14dc28c540b87960e8a3f3c3e308e3186c23846fd8fce1fe48b687e688e31bf43b18470a80b1adc33b53f987d20e923b2c76508e14fce1ec842281d70f640754f9980da3e6403453e18dae0ae2941c78b24331fd43c05173a7c2212a184c403281502ee18480ba8fcf4fe49f99219064e1f9a882c26522091f9e1ec93ef19d630849eb8d1b08521f9c1328eeb280a211c49a842107d245ca775c1b525051f9e9eb8d1b27de33ac66d841d1dd61c5c88886230fce4d0ca079022a43348649f9540f926a503a90cc3d927de0c9c6108cf719d618341fd84290fea346c20d92192552344c471877b127224d4883940f0f9a409439d8799203d486667b8d1b08364fbc6758c211dd73baca02480d88361dec90c83e682e705940b9880c8f93223c49987c8a7e74fcc643426da55e06d4136932887370e6c1865373a6e624baa09c33907e950463488254a81f100c9f78847124e4d2c88d83b5069233aaa06c6e509fd502e424910722360d241da54058c1a5012a04c34b07694fce9f98ccaa80f0fec3038175041144ee201860d1092441c89d54058fca4d2c5d854039096214443a8933069a1f3411e86e505dd50069e3913d234944ee992913b0f9947de02b91f6a76f212c43a834ca397005400e80a48ed31da433b500b8c1a100c80593248ebb0bcc177804f237517369db901e882310442e6475988220f448e546578eba195c3ac47218e3e1c829d1d3fd274604029ffc36b00a60da29fec01b002204029fdc027003203f29fcc3271a314fbe1e890fc8be3185428185f10b154eb69d6811f00e208621b3d3ef00920d9a9fbc70b20ad4fd62eb859ca7e74d2460753f1847208dc18746358c6a1fb29f7c36727ba094a9f6c6970e0d498e3e19262837b06f40dc802ca7d748dc9f4c07d06194f9e026804f06d94f961948327190d48de188830d0d7e22722b0c6150ac10d7e1af9266817702ec91b53998c3e42349cc86df020d4a264249288a7c70dfc0ed53e1908a07729b8c195081e18748cd88c100264dc495e4a9d953a2a8401653dfa24a187455051a1a7ba46841b353dd86ce1a6c1b553db82c248e29ecc69722914f5e3fa934c9dd73bac42353d580de02922f0c62b22d2233428f85e10b390f3e3fa83cea77318dc0e08220a01721449dc426d84da0e92790cf2f1e420a447984f0d9e1a3c3c8058287203d4f4e0d181dca7a318e4892435f86be48e29e7c2c505dd4f3630393cc8fc718bc3f153cd82de08229dbc27b20154e663de932b020e18e435d939886a710341a993b6a79719a43378722a79317b407180bea78f100c34953c5852a0a6413f9090a787100c88d53c184b640629dfd01906fa409a9decf57051a3cb27a3c4791e8d4eee19a83a0a77324cc3e753b785ca0fd29dac21d00ee087a9d9c40d032203d410753ad814a4eb4023820ea763249c9d7c93507cd488e9118218a75b011405253ab8522461a361c045014d09b6361807904d94ea60379222a74f11542fb4f0d9e1a0a141418f169e1b404414d8f0c9feb0a447fa53a580e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1caca4b46c780be52a436482730d8e11d4244848709020f4c7cd84731c5a38ec74f872b1d5138ee70087ea9c5b3b4475b83551c35380602b83f307da530a33dc67b0cfa3b9476993051d811b1ea5486c904e61b1c70087a91d6600dc9154e01a9521b1ca4694c500be09cc36494a90d8e2414922946f11fa47742398f9b0d4e46141b9850505f23aa470b8e01016e3ab49258e3b00ee526474f9205232a163409191a9011e00cc71654998f861efca4f4ead9d521f0c3df94991d595316a5486c7291a24149228505006e0c849f2548d9d5609cc094522b8cfe1f043de835d0d361dbc2b491fd229e04a2363c05f295209cc23986c724565232a0cc69d0f861ef41ae82491dca383427b870ca45752a428282f924551b1e139805f08e6443c02b94a90d920aac39d86c70d764b7c77146c78e76017c239910f0d8e1af4a0c46c7a21e1b1c9828ee2a833443c28282f90f7e5062395c7c307e61efc35e8355061a1caaa61c57125be0bcaa54c6c905561ed47705405a21e1af476d94051c0e0baca545405a21e1af476d83f307da030417993050da71cdc76546c9a93a0ae436882350d224afc36486d30f861f048878677280a52fe3d88ec8a80b0fc4a02847b0f3e0e8ca5f86d714da0df43d88e88a97f3a1c1f986d729820c3c7788301148d3dc67b89204a80b1ec475946c98d9252746f487b11be54afe3e187c1086e50126fbd2bf24d5294e01880331bed1b4e3698e8b221e1b243688e928da7527415c949d1bba52fc747847b1cee0fcc3df82350d22294c36986b3061e3a5c1808d418e2a3502529ce770f860fcc3e087bf0cee53041878e9706021c5452954c18f7e4f2aa5fc7c30f8208d421b86c91d261a44a0246c9a93a1b2415c54bd8d4e017c47e89050e524774922880108ce06943c954bba8c646b2a5cc4870d9952de26d91de88db00440298e3108da2102740ce7d1cf239ec9828e80a96b1f0c917c7bf26311e4e243922e8b5b16b43c954a59d6611ec6f9511f9cee3a5ca528472910338ec73c8e8b223e0dec0e78880a9671a7484054b18e6a3b42a57d4af08fa120c74f54af9d6e11e475154ad8bde52ae0a3821ea9531cc476c54a78b5e0902a52ce8f00da39daa51ce7d00da3adaa50c5ef043d527e35e872aa93b0aa4a4dc3ed0841526635d872aa21f1f0c3e08235086a1a7433b5087886e1f0c3e08235210e19dc35086bd221e525e39a8ea8a92b1cd477150878d2e1a6c84386a729271cec74050878e76421c77254918f4e3acaa47c7351d7d523639f8ed0a9173aec752847b1bd13aae33f867d1d555226358827520fe443498647fb88161feaa43c2dd23ad521632785a4a90714f43769176a9031bc43778b5ea8ff19fc23c923087370fbc1cd547d82de45cc9e6547b8e2e06aaa3cc4010dde45daa3bc4072275241e45a8906a8eb05bc11293c322be4cc2a39c63304394a560388047252921a683f92db106221a2a38c2df01ad51be018827f25854bde01a92f6a7cb017c13f808ea4e349c42d152058d624812849c2dd261941a64248f3b91d243ea799c6150a053ca620493e4851f0a3c7948f3b04ee3cca147d093051e0a0c8345093a0ea09e4849532d8c524cb2a36c0f305e151ae47982068acf102c2b35469a49219023fdc7fb0b6d1e3620682490f19519e306863f22ba0ed2a06c8e91092441c99292f301825032a0bc32f282d516e20587fb084d46fe203916e8ecb1fe48df46f78fde1d9437b932aa86b18042fd8afb28b64c8e3fc943492831eec15f894126853e0e73787551f054c5e1fd82089dd70f1477551058786441237fc2932645158e20a86fe8307060c2b1417d883a05f2966c03f262d440e1fd92cc818b01b4062445780da115a152c0772205044602182a480c7018c08844bf883612fa8d5c1a323550bde03b82f68dab1b4436a51778bfe45da47bc62911ee190a235c5af08d551962ff860113ed117e1ff820a836308dc22f4181830206c2a31c58306d5518689e908488d701fc235545f8036004407e545d8d8a19da839c4f720e5515632d846aa65b4cb432248f791ee239a9f3c23528a948469f39210a8b717fc3008b00a8b308944a654578112077aa2ac23905dd514e2fe85fb1a8506c62b281b0a88f511c81f54518452089c5bb487b9e72114a1c8c41b10f60e429e2c6010bfa17ec62f532f8c524cba79cc40f032201441074f2fa78a3ce414082971e5d3ce69e28f3104fa3ce29cbc40f272e0dac1b482352711513e30e84faa89b08d411b82b6a6cb08d49b2544b81da00b20cfc697033d06c619b81b0a89317fc30085fd18c9511e78a8487205517362e68ff6a88b17fc30085fb18d94dfe051814ea6cb08dc158535790924b4a839c69526c9419e023937f0155418e26d8cfc9e4f01d402480a89e4701249ca435986b24d5a790cf2720c63c8c13d82931e41418e793829b050a3c82791cf23050e418a793cf2720ce09dc1478f20a0cf424413c8f389e4f41cc83382831e4d4eee03b807927754dd6207912d26ea0fd2a21c30305fe4052034c28100d10e2620c8388a88317fc2fe85fb1b7150fe45a8646a87b02242a2848aa72718942cc536380364d8a3b4c61905b11d7e3af8768a467027c0a747658c2e1d92781cf030441230e1798053118509468f88251246613fa9b4c4031092441c99293930182) (ReplayFast.packedGroup 6 0x2264394883125b6389409287271d120be403446d380a6497a18ac73502723b84181c7b52935079e0f3821c85370a6c01b81d911f104e62588138830325f437689688273060409c82eb0d224ae400283f30f7e1f44187826306060ca459443038f7e1c5c1948b5884c732d438b8c8c8273098c17586912572060400282351cbe1f0c3e08139160e259413f86770d723a0a0c0c2eb0d224ae4131806108b600141f685e92942051410a81810d721ad41818e831de2382c72f827f28de301c40d81fd0e5238d4904929d223d0c0ea5080050f7e1c6408d8d4084c717bc13194ab05d6098c0249411096a0c0a131c4b10d22001417583f325721f446f68ddb061e0c04646827d04c50c0e79180ad015201c42f7845b05d61a4495c83f30be61e7c3e8831507aa16d418146af87e60fb435745718d9e19da131cddd0f6637ca0d6c7c30f7a1c120c0c2eb03590016002818105d647dc23a91ad24c204c20c0c005030252fc00282630f6252921b3c2eb0bea17a427e92ff09f504c61f683f10eda4bea002c36704c6060423a82eb291637a475d91f123ee04d48d6847f05a20cfc26685691d9615c42c28e071c62294c72b813103fa074c06d8005107a20ca1b3c18104c647bc369848108f237841b38de68da7060413191ef1bca3adc24383671d3d1abe0a482f28cb31424710426384c601bc2f7837f80e208821b3c2eb1c0247c2182ce1d0a2e3b6a181c3f107520c0c72085171c210c0e1818e131c2a0c14711430386ce39dc7438e830b2e0dfc1818d3286cf145c74b8ef1060b09f42cb91aa84c701240c082eb04c6198412a8475015602a421a94ad08ea0fb41f894af0cb21eac75d8ea508ee3b2a131c47505d6012405583ed07e2098c35791f684c70bac23a80490152098c01180ab07da0fc411a92b303ea0c1406f91a1049d0c16175804908ea02ac2fa83f30152098c18281f525661f0c1f685e90f7a0fc427e86dd06ce4f7438282f2860b4be40a380be84c70bac024847507e217cc11a86d3005907461188f98830311d4182826305d6012403a80ab1e4e10dc1f985f5046a07449908147017e00b436e81811ff91b7617583f307da093c12a869705e51b4e92192b302bd074623a81d1060a098c2d682eb009201d405583f10da6490c0fa87931d16392c73c828511011b4e23a81d1060a098c2d6910f0d7a1cfca5846afa49a19622d6c2eb1e4e11b41f983ed1d4a47c488781350d7a03cc76d82f325ba1b4a182c1d108da0c14752846988da0baca0291f0801b244448a88f51062003406b430583a211d424483050d9610dc22d82eb0f8617d42f785e9046a11a434e91f7221e46b471d8749067e1af42b485ad0e6a3b4477885831dde1d0c3ad89110e5219ee92587d51c8116b6740872d1d0511a6a5a9496860b074422d8475060a5244755430585d647dc8d6876d0cf5098e0e88de1221e1af46f6847508da37a43998de705d647c434e83f307da4c1400482f283a310dc3e183f30bea1f042f785e90f7e0fc411a842d03a219fc24385ad1c761d2433b86a10d7a1abc02c807f00f601d42348dd907520c546eb8ddb1be237b41c28305046234cc69c82630e361dcc95d46af83a2121c11a85ad1c7611d424186dd1bb61f043e184370cee1af42f785e90bea1d246f88de705d60fc43ea8dd907520e146f68ddb07e60c3c14086ae8dbb08d43e087c3086e19dc3508e3b05d60fcc2fa83f10be6012479380ab04a6490c95981f502be00b406f80bf028e3ff473e8e3d1c5e3a442c682811081196695981f506d516b60e8848708ea1a6c34b865b0cfe10b41f8837124f2016403f808100ea37646ed8deb1bde375c35394b51bda1b7418286591be21e8c1d085ac8cb308c43a183850cb221bc13141d185d611b40e88de908ea01d402480ab03ea526a360c3f30bea0fc42f98147029202fc01690672486057a236c2350d224afa0e8c48508ea0bac1f98ecb03a21e8c76f87d51c7e11b494c8e7f070a52d476d830f04fe1abe1808c8a88db1e8c1f892510751074623a87d51d260bac1f88e3f03a21e4c73f83a105060dec2d68edf0d5e11b414187bd05d632a45c988f10b920cfc65191bb0eaa3b722d6c7c10f7e1b042d64793a5324b54484405d80ba07443c94ec18e763b32756d14f06ad38ee3e187c1086e5172716c7bf0e4538a68d6858528c50bae175829d29351ea6a3f86c9a29e1caa175d49d04e61b24a5482eb1bb61ea473c84870f5e3a143d18e8725c223fc8b2872b0ad217bc1ab8e2900a60d6c0f992288f530baca54873f1cfa1294981949285d70baca4e86c90f6a37ca363c7c30f7a1cfc39d8de7262a37aa175d4a90d921b1c43391651c5a1ea4a548e2d1d5652a4363872911fa09cc8dc82ea9c5b1b24a5486c710da491439488fd05d612043d7805f28de1ceca5486c904e648c433e873f283238ec76947a98f821ef41ae869b0ede15a43d48eb30e5719fc243926a85d752a436482eb221e1cac1e98e3a8e571cfc75b86bd29610bae363886d248a219c8b294a904e60bac3958489090e3a8a395c72b0e7e3a8a395c05f0f7e00dc983808f0a823adc39a873b1da24c6c76642eb8d921ebc363872911fa21b4922886722ca017ca5486a70f861ef4395847509323a7ca37873b006e4c1c7018ebd099a1a5c175870c8e573aac13994b91d3e)) (q (ReplayFast.packedGroup 6 0x1a5c7038e3b0cee00f473f86a10d7a3b6c18082611bd2012403a849d1e4e1b0412a426184fe04cc02f91f527c902963e187bf263208d405282611c761a5c928849d0a1d098617585ef05020a646ed8221893a52ac79340a5800a08d405294950d2e38ec84340a591fa1ca421b87c30bea17bc2f482350e6a3b8c34b8e3b0e923a0c33d8ef080d31f0c3de836704c2010475b846d0f2501060348041014a0b0c1798ecb06b63b4c221800505d64bfc34b8299052e0a046f38e911cfa01241cc86d30dba3b541108e2e88870b0c0348ecd05e61e4a1adc299052e379c8e08e9085e701a41b38691035a0b0c0348ecd05e61cc476842f38f861acc71642c38f861efc16192e700d20d9c14d82f30e7a3b62179c06906ce0a6c161804105d60fcc1f687bf08820d6c06082f30886012489f825288871ce428744418f860fcc3df87230e4e1afc186435b80820bac092835b08860a6414b8ddb088239da221c28100811106037814303ea1d2a1adc2811bf90b0e284806906ce0a6c39e8ee284430cfc9c740a580d20d9c3e187bd04423a9434880a504423a940348ea30f861efc39792e71d5108860348ea300820bac284850b1d52385c09282811cf102963828ea6808301a402083670f861ef405294011d4d029603480411d46029439c8ea4814b1a4403480411d461f0c3e082350e5e3aa435994c10ced01060348367000a0bac3e187c1046a08840208691014a134c2b88caa814b0104034883c80830884052816100d20d9c17585e90f7a17cc020869b0b160b0c39c8ed30ae61102161cecb1dba134c2b98cb68083088434180a5008201a41b3842f000a0bac3e187c10f7a1efc11a82c31d96134c65e8a0f141a32fc8ef86e70cee225439786a10e523b6c47a91ff0d7639fc76f877510010b0e39d822180d20d9c3e187bd04420986a008ecc84430294034836704c20d6c22184b704421a1c2b9829b1db20b0c44044b782c20bac1f685e90182135410b8cb7181215cc0ba816f1dba32545cb83d51065110e052835b000a1c3ca3f8ead04410d6e3d387ab1dc21c3c77682eb25fe383a130c06906ce0014175884105d6001429381ef8b8e171465840a580d20d9c00282eb014a0d6c0f784d5108107be1ad82eb0ee602940348367000a1b24175918d044207bc2b484430b8e0982221c4431bd61ea476c4443800a0bac97f8dd50886381a110c2eb1dca4bfc70641ef8ad20bac8c6886f044207bc44092ff0d0e3b92110c2eb0bde12dc43292b300de0882440c00505d607bc97f8deb00c200dc935813d25ad21be00282eb0d93134c420435b85d61dcc8c680a50ad2014c0348367000a0fc476986870d923b2c94e941110de4894766884109b638141ad8de700c200dc935889f104a023c091812b2422386a364c06906ce1b22420c5c719551b2614d8ec088871b2496740a580d2001405284431bce018401b88411c0a20f4765947f120a4914961486f8d2206b22b8ca0f0ae12106175806925fe3b343c9883d8f623b5a3c9c73b1d95110e052806906ce0d6a220ccc50dda32da1adc29b0bde3b04765886504390c5601e94b685371f0c3de9400814b1dcc03483670f861ef43c984d309aa0294348829b0e0a0b0e348800505d61f0c3e08235058619dc35985091dc50b0e25b8a0a8537014c175926d0d2200143e187c1046a07bc97f8deb027a142477186b30cee00ac505895101de17440cc41ef8d221f0c3de87051c11029626a84d305d600140f780a5195a110422182610536381c6ea806128fe24148ba92a085370bac97f8e951db237ac14d8e5884c30bac2f792950439029626984d503de0bac8c6805300d2116c00284b903e20b0c05291cd0332472c18a8dff1c1a381c6fc868700d60984284835b1bfa0494705431585d64bfc0a1850b1c3d029617580530bde0c54052806f06fd0d6e2858df4862b0bac8c680530bd2210433082d904a50b0e02982eb0bd20b0c0cd819d05b2472a0f7c2eb231a01a422d80050f7a1b4c1ad869705863b947048315097207cc0f780ef03351e4e3b9806906ce116c00282eb0bd232ac65b8793253a0d6c0f984b90586066c16c81ee8f271dcc034836705d6283c3de8cbd000a32ac8c6805308b61f0c3e08235107a1d5464a85bf0b96174465c8cbb172e51d4604886f0f2612e2437c5cb1976283c4208535161121061f685e9012e4e5c06e8214907b1dcc175806906ce1ef48c687c310663b7439c94011dc920ce74c82eb141e1f0c3e083f1046a1a4433b86b90d6a0e8c7428ef506fa32823c9c6910ae11dce3c987730f6a38e23c9c0691c5e0d9c2f485f30b161a6c3d58e310f861ef439c87051c651dce03483671c5e1dcc3c987a71c711e4e0348e2f08b6001417587c30f820fb43de83f1046a38dc1b5831504aa00640248677097214243598e348ee70bac1f685e90f7a0fc42f986970d364f747198e370b16134c65b8cbd0eaa3252287c2991bd50de60a4821486ef0dcc2c6931c80bb23fc47e890522ca477492286a5006e49ac02e92e523be156c31584bd0c060de218accb3195a1d5464941ef80920d6c0f791cb03390c0e287888480d30c0c034428387460a0c8ec413980da0dda034c31502723b847798eb300d21c6e39d8eec80d319fc00282eb0f861ef43df92ff0d2e1c149f68e0f099a0b4401e91df112a) (ReplayFast.packedGroup 6 0x2a62221c1ff080618341be435d88061834a4191a50dda177c4924295852a0d72220c8af09b90f56161835d886a40aa161c1ff08061834161835d06fb16fc2e585d10b8e2af44dc8ab10ab60df21bfc6510c9a44921bed3cd02de212c464857686bb18341be835d1e750df63068f3b0a4a10d442493250182441c97986e509fe0e6418ad3370ba226aa161c1ff062a14941bf837d0586183487d88e9220e4bcc21a8849264a030437284ff0733171c54c437d8a4a170c1be8a9885872ac4550861505850dfe0ff860d284a0bac47485cb21f60d9a1bec60f05850d9e9f78a6686bb100c424910709ae4c9218ac4d509a60a6a179d13d25e50bae4249107278615cc1da41ff880607ec00c802703fe29f417982eb12ca03fc065869310922144474893326624bcc54583150ca219346fd9124862b10d47bb84d3060a3dfa175c2f303fe29f417584030f8a19bc33087050dda520c8d28a8b124e0d7454a83150ca2415a1aec935273a0e0c523435b90a2178a18ac7bf0c624492179c1ff14fa0bac2018a870b7a520c54542eb8c562a1c2de82ea83ff07fc179830505d50bce161860f05d7189c54541ff8c1a0bac29281ff060a2a2c321946705e623a430a8849150615cc9e143058ca6192c3278e6722490bce30684350876190ca3388e90e9e21249e181610ae6162c54141ff83fe0bae30684350586183c545940d0c8507fe0ff8a8b052b194c14a41ff8806149432388e91092519c3a793c302c210d488392f30dca4c9406085f115064f344d285c1150e509452b83d50872140c2f288e7126a406c81991110f3629b481883e706fa2a54806935503fe444a161c439086a4b1c27e86e501820a6e9c192f2852b10d481942638cfe121c131926a80bb121c33f805c8507196c332422182e205b460541ef992e30140b78b90825b016c0968489011d063e39491dd210646120bbc4010dde17fc3e6413988124ce2098c683062902a62858f96814b0a34144901e8103010c8fe40418c221fea018ca05000b0bac02091f707da0fc40408005094a38a2002c0a50062001476540a581020bac02091f707da0fc425592612975001601880a51da619f400240a580621e9c76b4005810200c47488041221e0bac8fb800507da0fc43a7836b29663adc39a8ed10d7e1aec73e81391da9020601880410d3a10d43e187c1010247fc05294b1008202043e184350f821a748ff87b51de6010402b92df0f6a02943968eec814b010488780810d7200c417591f11c023b2a040c03100820bac8f88e0101021edc76540818f4600c4175804123e2380476a91f706ba3b4c3a18e7d0d3a1b4c717910f0d420cfc002867d050204a447f88fd120a483c39491dd248a1d6c7cd924b0ad2386c71e91ad23ca07b42498de71d6e528c01992e5011e01a62c68123054900c639f8031008212b401880810082443c17591f700ae46b405480690262063c055806f08820292098c3ed07e21db41b540a9808246b4018808105d647dc34e80570da607d4055806f088204c41828eba8103010421e84970b5900c60188041221e1cfc23480699d761acc39b8ebe80631f0c02084350f821a7401891ff221e1ae439f806880630104887869d00621b1c39b8de90d6637b2018c73d00820014175873f0e6e00c476d80810a6612ac0f791ac8063010488786a1000a0bac3df86b31db239fc97f8e07006248f413040a58a161962040c27f1d0501a62848eda8083010403486c5010205dc92840698152010423680a500d2001439c8ea51cfe00dc34184d3027a098c8ef40a9850601042368ed90e7e01a2020c0a5010601a42928367008200141758e9f01523aec25c82951d7a4bfc70184d504410a560208e9f01523aec0348525014a020c25c8367000a0bac2698221853232aa054c041297d029602080a508da01a429283670e7a0a6c75e40a580d201040528ebb05061ce475e40a5814a02a411082830f8648bc771428380d214941b3829a84431ccc03440a9814a10dc034852506ce001417587c307e61f0411a8ed91d4a37a497f86971c0e38ec33b84d51cfe1af476d830f0602128469d40a5814a02a41108edb0bde12841aa821e84431ce403441a783ea02aa054c0690e7237a2052c72f00d3010403480a50dca0b0c14180a91d7608846f440a988da379425a81a70d5e02a2141c2c300d201041798ebb05061ecc764428380820a0c3678041014a1f0c3df87310e463afa141ce8f0d22001417587c30f8208d41418677052a282a141ce8f07e21ad435c8ec3050639ea179c46d058652d476d80690e620292161c0690e760292054c04905d617bc9ca837f0151088617585ef044109f61808504835b12642a740a580820bac0528e9f1d7a4bfc701803d035a3aeca4782eb04fa37940cf82d125fe380c01e81ad1d7619fc002829b099a4c1c44c9165106223fc96d8e19024a39ec140812884fb0bac97f8e03007a06b475d80050f861efc09987351d7e0a6c73684cd1cf64c1c131d1f327c906b617592ff1c061a5c00287c30f821efc11a81ad04c63794099827d1cf61ae43e886770a924f2c4c187151d7d09f609987c30f7e09fc02f93e510361ca423992e71d7d098e00282eb07e61efc25a8fe9257239ec75f830f04c609f476487b31d1d029600282eb0f861f0411a843708da02947528ed925fe))) (q (q (ReplayFast.packedGroup 6 0x5944dc816d06cd085e20b8216873310141cc442b8c3a48321ead06b04fe3caa1e9c439086a1c0c079915482cb05944f885c9156205d48988a6682cb058491c8409042618740b2866f0cc21c142f285e927be2b2494380c1267e2ac421a85d1151610fc29c90b909c2155c45780ef125e421451a43a1a17a136c7bf4399866a4ba21bcc335077a0e82149c62704f7149c46c41f3a2be191a040c0812249035655a803d13cd02061f883ed000a02040f981e7000a39d421a8eb3087638e42c580d483e70dbc0f98368810310d4759800507da0fc40158019010215a42b983991c7206741b480051cea10dc76484351d6619a401083c10f6e0f4c770889d04f6461a040c4351d661a1c0028e75086e3b243df802b0042006421d83d50b16171c2dc842b032e0de404089a5152a2a1c52b9165068e23fc74d94170f6e29b477083cb24620a4c0558df286f310dc76484351d660fb4010801908ee529476b8379014d10ae0028e7507da0fc419f83690f6e0f4c9588ee11be60a4c8c343d5800a39d41f683f10cd200841cc8a5f06d20f043db83d31dc2284c44e827b84f63a221ccc0051cea00ac00c833f0696067471c437f887210ec77b85f686fb14cca344373807a27ea1b6c8e9220e39ba1aec5330c890c5629f8644860b08940b7946a85d7046c39242c3a36e18fa156d4951db10aa637686ef14510a5690d80aa849346fc8c04231880e44ca117c685290d0806185812083bb17941094167a49215da0b2caa10dda2b220b1c227007903562b9834b14bd030e3fa88a4814b46d40ee40678e2a410a01ec0c3007a019c05284371c9e11e41568e56814b0dfc14a816680cf10d4725837f206500f606184750cd2198421b8021003210d416182ad007a392c814902b205a120478882010492191c4748849220e4f0c1da92f300721d3c03381c503ea07ac80d8fe10ada40340b191fb27423fe41b980a501a9058e21a803d086e40a406182c3055a40b4124864711d221249e184811e2211d48158201220e4bcc1da874f00ce07d480d81eb1fc215b4806834902c20a7c9b4836d05be288a033c6e5007205840608435086e40a421580210032029c05581471f160b7c03380b305d608bc404816502c626743c68990845f08c411782a8849309241b342eb90da21847cd92810553403414f8ff8849300f421a84372052030c156902d09023c440fd833f284a2ac415482491f550aa6015801903e2065a124c16d0b9226e2100c03d086a10dc81480c305860ab481684811e2240ac23a802100324c947b0884910a205244748933253e029c32383b51f5607d41b38349203500f606182c3055a11d4010820108f611e481f8f170552407c01e80c102924c9494f884910a23ebc47489330c8e0ed41a48366807b030c100847905860ab423a903f08f63c5c154901f0f8a00ac0108019004e3d9401e830506ba4a7c49080a71f5e3f940e2815505d623a4323836712ea2a74a12824915610bae175830911360c521aec0c3055a080423c8f650f8a19bc330835d05a20b7c383904886bb030c100847905860ab423d8f17207e051c7c887c51eca0c1401e866f0cd2198433992db1062226418a88e91216191c9bc851720961d0439286e50d0649dc224942514cd0c5688382eb076a1a1c22443058cde198426684db0e0a4122154c021003207d405380ab0292051c15482a31eca3e447ff901105b65222100c0c308ea10dc1619035055a40dc81e84871e2610dc01080190f361ed43d3903b203a40e410080ab256617247d68573052e284a100c7430d4619fc0fd843704e608047fd829f201e0c1421b802100324a7c4908fad0ada3f8a182c437024605240a38f630b4e3e32100c4370056006402183472366217c48b92b70eb608047d642ad886e0ab43d8903c855b0c1423a86690cc211ec3d88f1f0f3e1eac3db906120be1b648138273055a0a9c8049019277e010c400910d23650c1621a87b120650b0e06182950f6210dc21a82c3205211f481642c388ee120c81b4295886e10d4819847720790a1e2438f46849309243d380ae849310e421a843b0c2a162c28181610dca07fe17993c282e751849694131921a1d02061c0c302e604c4558942506cd05ce1618167860a39541bf90468263171c0ff410d84920bc2061c2c30c1a43e414a828702ce0b0c0ff842b086a239c47491691092441c17593c3264a0ed49798161018204c43a786e5112a227c2f884ff128615244b693490dce030c3138a2d021a1d4452f878d0652284a086c687101623d40b98713021a1194290429582ce0a544748849220e4c9426d92f2852b0b0c30690f8850f0b0c323816703fe23a4175839882cf07fc2e38167050e0b0c14a835d1561059e1ea81ff0a920a1c16184030c1a07ec334802b0042006421c8435096612c42e885c706fa191c0cc89b112da189c474934922ee519c4248a2d0dca1d3c99287e50182297c281878d0bd2284c0b3808708863d12143c3d505860a540ff860d0cd2008421c8435284a0c542a483670c4e19144748849220e4f0c9929337076a4bcc0b080c10e9e1b9428185e9096612c42e8899d128e4d244c8878d1316059c2218f4521860a1c84a44438f6a3c3218ac2c303fe18340fc87b90886189c32288e711d2212488393c3264a0ed4979856f110a134418a435d86ba) (ReplayFast.packedGroup 6 0x59417582d5148220040b282d50202264421a86510a66019a21ac80102ca08a4112895721ae272a16ac101100205943378661087210d416a84370d921874a2784d10e0e13f4114854e89fb20040b2865109fa260a2a7c80102ca19444e184fd8ff21d1221bc101073e0b54400816521ae10dc21a84fd01461b5c25c44fd89fa089419289c689fb0c944c544fb8ca219a408d831104320c4c1f5928d084113e627c822513f605f44e844f9938605f44cb44db93ee08944df42d590020594299810101020b542a784db0d910b56080866f0cc210e421a85e509f61c1c26d86c90ff20b5226dc10109fa0e7c23a84cd0ca2198421b8019086a40ac81a904309b6000412990ff04ad136e09192550086227c41285171f1e050c78a8061064a023a1cfc39f144e040427e866f0cc210e421a84db09f61c1c27c832712c913e6060880102ca435c4ef860107fe13e4105884911d2200487d816489f320040b28225239e269226dc39f144e040427e880102ca19442f284f90c3a186c3648a910a661bbc871874909b50e7e3348661073e193443786d88c9b2194326439f8202008436386c9253e0e7a363c10109fa19bc3308439086a050c36391c309f603ac383486f8f62486a363c10109fa050c00c9243043113f621c843509fa1b1c27f4865900214b40b24833a7f245ba3b9c22527990e863e692f30802272a155c8110f990406400816502021dcc08086690cc220cc36c83d9086a0e8497690b905560004021868b086e43244198019004e21941538f4f08f601840178f7b0d5e0412432c3a125da42ac21a90b90556000434582730ca2438c21b90c9212e01b4432847310ce46740a98f7b247e145c7cf486585620aae41986610032095c15590fc906719bc330870910660e86432873b0741219608086690cc20aa407586d889b71c6452343a18ca21cc486f41018cde198421b8019086a009c41e870910ca12e41d0800104a609cc051810110661cc43288f7d05be136a419c6511017438c39a90dc874319bc3308709107a202c41983a089b7194421a90bb0032009c51489ff09b6028c0808f7c90671fe4405c435086e219433786610e1220f4154886f219242e486e87b50f4e42ac41990e48743006421a8027211a43a408283a110163dfa437c66f0cc21c2443748658f6219bc3308709107a2194437c2a921d1219633786610e121eac2b3484193f62aac9698a40907b20042998164855b107438e810f0fc502062f785e9055a1ec43d58080855b1ef433786610e0e0ab4328873b0e623b6a156c651055920d600c8027028a0402419c3472755202e1708a2890031ff42e785bd0056008421483c70ff7070ca3947d18c6619521bfc6050ab605c47c1408181020dfa3d4c28b04ea0a347984793955627ec0658982879b198401580190ce61b3c16282ef07ea4d641e682548eeb046c9dc47738a4e14b453e4751a1120a04836474b8c521f7236ec84911d243e20d5c41b035515be2b78aa515a627dc51d8629044a1b723a4c11b043d1d0e20388d48e83046c91b472d8fe245b2328d3cb0c7219440158021043a1cb43084651a796134432886108d8f19bc33086c70e111cb62e7839c85530aa451d86f115491c8e21c84351e651c4e20386aa8e1f0f748d246dd91e64b4a1b9c37315a51b3e00283f307da0bba1a2c6f106891b263378661087210d49fd84fd09fe1b1e30d87068d83089c4a346b584525162357c409084118460b282eb8056008417586390fea1842351c11b22251a6e300856c8cfb0f2c92346598a9a411a175c6590cde19a488982eb0cf91a464e8803d14a11a1e30085fb13cd19f6083879b26a9193621b84350c99196633d8659004e008488981210c7205e42e8863b0aaa08740f5867c8c9b19347a684790d0712047a0467d8a6619f43fa810706163cbc15c8a0a8cfb1174326467b8f621e7c99546598c72174431d85550b8225c45438533043a07ac32c822713d619963fa91c48cb310dc21a9035205611ec78a464d886e10d48588287218d18461ce821c8bc722bc47645c3847e20d22b5c56b110916b645c863e8b4f4d5c474458b81a23db22b6c2250ad915c652d8a2325a6275a2b7c5ff0bfa2a922b6c6410aaf457c881454f8c3a449229cc1a528f90d7e846841726c10b5641f8417005610a41af938682cb05944f882d50a1f102446a42d58a1e299c4dc816513e210244108a75065e0ebc29c87f90fea2b24566834f282e0b5229cc16522e227c2287c165087627c2270c00523f5135e3b387f924cd13463df93d0896f1d547da44b18056006420980ef0ed20674107446d8eaa4012234c5291f41119637285028893154c82044438aa6410a16acabd0b722ac20b2c165149a0b541ec831f14310b560b28a4d226a110a0b2c165159a1fd416a416582ca0b5601088a50852109c51a83d9078e0fac50c923702360c8c4ba416582ca286416a83c7226a0c9451a42d58cc200649f7816504aa286453a93ef14ce0eb43fc87b50cc219bc5649135146a1c1c11f86ef20e905963dd93ef14ce0fec0fc8165089229d4197841b07b21fe489a8ac9146a183444989271262221c40b82d504191126330801907860994210913507d2095c1d187990565110e18d8a348877103c1b3c3d1084105960b289b9087627c41b38171156218640b090788877)) (q (ReplayFast.packedGroup 6 0x17c97b42f5800a0a341408e68854b0a3413a8e7e82f31ed40bc42838e321c546ac426b8e3235020bcc4f909621e8c2b684d11d92001473a8ef904d637cc01a8061090205e472286ad1146229c8ce882511b60c9c047417989a23b241358df3090205e40028e750ada1a041418e892462120403080051cea00d435288fd120a1ca48ee92450a0a4b94047858d021e048c1528e248507134476484b1072e12040028e750d0248c424080051cea01842868e0f006a1a9447f88fd120a46748ee924511b64b9404782d105ba1634091813d1dda4d8c9d184f51dad09ae77c856d09620fcc0fa838500e20a0c1518397015a1d04135428389a23b247448071096207d42b680051cea1f0c1f983ed07521cd477983f11d661cfc76b84fb1c1e0bb417a91570352133442c8283240d0fc603881f5000a39d4340924d1dee4b8422b88ff02ae467427e8e3887531344764847908fa3acc76b92dd0e350e1677c84d11d92001473a83f307da17bc1f885f31c8a16d42cb856f1d120ea446f838508f211f47598ed725ba0bbc77682dd19e915be2688ec909620a8c0398caf015611e40258eb28adb00141468e7489fb001473a92cd0f5e3bda0bcc4b10bde05e2268c4d109fa1f5472244fd8bde4d1a268c4d109f313e477044fb82921b0a27cc7b70961134639f8ed689630fb421142f59d663bb40028e7507e617d41f685e91c1e0bd428182e120c5110e29a90f8840f05bc10343d380320384a2543cd803203a4495437386e63f7c78781c91f510dce7d18f01038e3c120f7c22103dd0c0e00c869725c50bae7ee923885ab046c9574253919222c20f2c62d0f76156c2fd863f11ce24d446687df0fba16641f28302830324d40be41658a8e191a0b1c78f0cf9043631485430079020631b874880571c5447b40278e3a23da010d15f0ee50066400816505d6006440081650c4e008200cc0190102194408d917a804315bc01080271002059401584f901ab415449f402b81020064337866101de435c2588871250e1c1408691350da60bc2013c019010220040b285f90bfe18042fe82d913c60f4c4fb4021900205942998081114a1fe401080271002059400c86270102101c21094650c8a0f6447384fb126a05f434840218102006420384210cde198486b81e510e20082013c2d5010222943fc837280431c140408019080e108433080ef09624a1c178810d0da5006600c8651004e0e7c01088010aa613f2013c0210cde19840138705005603542f2936681ab0064010866f0cc21c14015895d030220f4400865109a2260c38b855321c500ae04084070799008641e8019010220040b28651109e50d401580d505d6008495489832286094c4ae803d85864d0a015c0190102213c4a6803d0d6a25f200cc80102ca0bac41e85710ade2004337866102c6110c00c91710ff21c142b684488033270c0158019004e03fc4fd83730f261fe49918199157205bc7ae44438102213c35a837282c7110c040884f0ae21b0404084070ca219a43fc868702c51b0645280808d6b1fe49374687858a44d441083d926dd110e38a85711002194422145718ade0204400816501aa08a442785710ce71fe48b845718102101c33786610e0a0c841e6899682c720040b2854728ca0dcc12481628adf1d0c040456d95561bb456943cd879a44d226dc6292685092620e947a8043020420386510cd200841629133237e4dba010c0810cd2008412441e581de0b6494385e503c910d607782ec82c727440b18a50862b18a418a439f8fe2041a080c7f10efd035635a86c1130d02061cf81010a4a20040b280811396189c86289f70bfe06c2040c081100205941cf80d5020208944c890c502ca189c300852509b60aa6416889281ab0404292880102ca03541549323086910e61ee88e2886b180433786610e0e00f451d86dd25a6117c55280c10e450aa61cf880102ca0aa417589fa855320040b2839f01aa272c08085250c5251e499189f681ab20040b282eb100205941cf8687020214941548627087210d406a89e70c361fe42b6841114bd10e64008165073e1a1c0808525010219044748849130e10e4339861b0ff210444ce4435900205941cf868702021494313864111d221244738935086a272c4fd947921ea27dca0f89da886b4f341ee83ff11c629021d0c3ff27990aa640081650c4e0e7c33786610e121a1c04081010a4a19044748849108210d4363864111d2441c21c82a9074215ba21ac019004e041433786610e12194412b85710ce6272c38a84348d8f1fe49934673a206501c4d8439f810219cc00c839f0056102430e821327de0672339c801020215342048821010200ac01086730b7e070c10c4673873e102404081010056006441a928706ce06721cfc6730b8e0e7a339d0d702022004326c5c70aa918461ca83f48a9f10249094439932251e44df4437a51223a2144c91d05120a3413a9090886b3da480182e120a10b3e20e894084a718a43128ac281031744040810110021552040c08107021ec404083d7013e198400c82bb2262095a040c83f0ba202020d8c82d02ed020633086690db20064330825302020204337802b004219cc01384fb22620b3c0d88eeb067a0fd420f84351e4227fc18d8a02886b051c0f58218873f0404400854c82030e7c2e8810085ab200430841019002) (q (ReplayFast.packedGroup 6 0x11b4113802512a509e6314860d0dfa24e447487e10e5e191207fc237046a03fa110c421064a007c1fb8405081210a43778a691436508c4f981f9046e08ec3fe87f50f322b14567940b0c52088419782cf2866293a110c6ef14ed028600f80a1044210a4204840507b209fc41f808b04f20a244fe4279846e08d413c87ad0f5212da144c029002e065c11a89c5140e262450b816d07520a2213fc3d5107e1e3c11b8235051e26244cc834b04fd0f563a78017005208d441f808b032e0f54510846d246909fe796827f20d90f5611a82dd1f890a3e16e900903a63cb2144c2dd1f4d088621380a1803e08e411d83f5083e08dc11a80a10f620a22050c41f26ca286c37789fc803f44b420284090442007c20f9365014219c43318237046a1c1c147401f907e007a13cc27907a9007e202808b0cea007a3b1c11b061919d621483d9080a10242b943a9938a08944c44221a25a007c20484050442107c1d482af011620fc2b9c46d0ae60c9450b45738ae608943e489c48ae70c944c4446d8cea27221d4d12d080a102400f8221083e0ea423685731392022c41f8675946208944c64573846e005c0148235011620fc0cb8573142e26d44f6823f02da3eec1408fbe8ae719d41128573138919d64c48573847e12de11b82350ea111b620f8409080a274c045883f14c608944cc43a9a25a101420483d904410bce83a82db1ee908862148237046a248ca1182890143271450d92f3124e24d404587f5142e2874314934328662802012c09f0141007e00f80250ce2198c11b82750e0e404a012c2350ce2198c3839000803f102420282f3004a27f450d8a07138a005c00f80290752065c05589890b8e08821d4c6710cc608d41ed8707204240043c2846c81fb3f247ed83471f810096204840507b219c411b8017047208d40129423085212dc3d283a901fa050c81090012026414c1868f93068e0bfc52142f38812101411b8017005208d41798a2113fa27241588573241619d44c642f3846e08d417983d9056119d6338866302da1c1c7d842f388120fdc4e28a1b05e6286c30686710cc608d43c5820a8ae708dc11a9312896f19c41d482351ece408421490010f0a1e94510834720a511b61a3900a86e708e411d840707e90d8e205912c852b0cbc4064279851609d479a408b8b9e198c33a945b0b8a1dbc14a8017005206740458999135a09e44c483d926c909e64dd8755046e08d41b1860f20f226143b181751f8609e47e34363937619c43318237046a1c144d386ed2136422c13c8f58852b005c00f83630b9602aa045c0170b9e1ff400f85cb052a173c04585c5002e00a40ce85bd08da1edc3cf88011f460dcc0e781d51df911b623683d9289911b600f85cf005216f43fd945b0b8a16f43fe8237046a0f1c40f8f21080e286c5088a07142a4fcc4fe408b8b9e005c014808b0c2641e42e2819c8117172c3fe921b1022173ca2d86630cea08d42e2876f011626644dd898d135a11b44c4408b8052005c0cb86630cea1dbc11087df0cc6005c00f8475011602ac94785728443198c33a876f143628445038221096d204620380290b9e1ff440f801f0b7a1fea401c6710cc608e411a93e726220bb2400c237003e00a411d83a3038515ce11a8f111dfe3c2c78d857314b91f7e00b8029033a198c33a876f13422a3452a8a7f02e212da3e4c6710cc61c1c11a89d30f92272411f908e8dfb212488383090dfa3fda3eac6710cc6213c209870527cd1f264f986ef13911f0e3f987888f5f02240f047938c0612f4150478f944226340b689c88f171c1c3c2c2df05b64002236c23f08d90e2e197838a8f0314a442a4773819a032c6124765a9022c643768b208ec351dc474475f86224fc432840ff85660a244fe401b8036004407f475ba2e64f0a3a2c7b90c0a20aa2a5c6330a951d0622e85208e47046c10c47098aee058495e41a183421e0215ac4090c260ad438482128be7087c9da85f28e431894356471b897a39448a845078f76141c284882b12721f72386d3a5002a2482384d473003248b237bc6290bf620447374303858a45ec186912b06060bb236ec45d0b3518c631887f70f011b5637291c685d31b943b242e585ca0ba41fa45b78b6e17943c0912d07c51b4e13f8472840301e410046c9806e121402f92d8803302dc026801883431aec8b386df03411aa63c586a8871f0e3c36f87610e191b0602d93088d7301ec8c740d39f3647e406946ad8bf6190a34cc7bf224d19562ad86250b35152e307854b0ca911660a292208127014483984590d32111a00cc019012504e600c81388d23006437b468d80321f22343c01926e919f600c93888cef00643af41bd803206f2337c019111919a600c87208cc300649b8465180324e022fac019223917ce00c933887c700641f145e780324b8a1c7c019071d16d600c8784837f00640df4571803245f206fc01901bd0bde00c82f68adf006436a456d803247fa0d0c019034113f600c8676805b0064016400d801a1d6a27cc075100513468ef923b23f90aae2ff862905550a4614881d524ad12c62ad84578c0a3e0a13dc62904f50fce025845283c7055c0f180470bcd0fc61f886ef0dda33921f8cd790de233b21a4c00507e239ac73983491c4d0fc68f58347069638aa1d4c68d0e0d0a9e35c82a7274105e60bc949a870b) (ReplayFast.packedGroup 6 0x4a0411784751ed605a40074063801640ec24a868f0d6e017c13a80631f2e46f41aa904520b204f4239886d210211ac9228fb7011a3f9a031c00b2076125435b803508d63f9c12e87b7204900ee17f800b207609d4345803b045e4c3400782d100c60244826809500da4164822848507ed024602f8275090e1414394837a80db020c005903b047a096435b849b15ee1edc1584063899a13d4364904480770bfc02f8e6510b22184394924508e6097c36090590d4211d42429045017221ac2d2948509e6153200dc2ff04ea06a4059806310b1002e11e801b012211d40058f1d006a11fc23d9045206209bc34792611ed63edc09987b71e3a096481282b103ae4ae493290588017024423a801b0d6201b413a800b2062010c23b90450076210c81280c510ce46748d98376818b097c83f859305f23e5c7f3806f06862482005c09108ea006c358806d04ea3984731804b20fa1a3c94784cd0ad20314091803b208a4934930905d1f6e00fc966834b10b2217442f87291062245c12f907f230a0bf417d8f97028601bc7b582db01b6035c1018205001605ec0e280ab055e40941ba888f0cae24cc39e87cc818b006c347809108ea012c947856904ea2484421924d24c23f9c812905d1f6e00fc0aa81cb02f5024600d86b100da09d411e80911e3a0444822803b096a031481892dd04de003c1788f6b01fe091458b88590e520c8412f40c58036024478e8111208a12d401d845b04ea078c0a9409180361ac40368035018a41140488f6b005e04cc130868507ee0be4007912f20b1031601a801b0d6201b413a8509027a41641c286b3103a206c8ce8729045e097c00782f924d1024601a801b04ea09bc818868b0122206c42c88950d8208bc8eb92551f2e003c16884cd08b10246358806d0e5211cc12f907f20b20be47cb8727028a02dc8ca807724b5006e036904d0d02031400d8f1d0e7e00bc048904480374134062873504ea39847318111208a006c940885910c21cec39491dd233e003c7cd920525ba18ac8189157263e136426787810ab61f62062d04d0d6209d411e825908ea120423e84791e3a4114818803b0036012c987928100de21647cb872920fd006e826823d04b23dac0488475090211e478e903100760114278930f00364ff487b86190826161410940919ed61a04358806d04ea398473183471e3a00d41bd872911c214147cb82f9028a02dc09080771fce063c062809086f700d4340881b10b2129c04743478d0209d4885872923163e6c7cb41118222090e39f904c822309d42858f9700de0dec7b580452316050c42c8895022240c425781692362003c1578685045e0b74812803f04863edc1a3851320b90dee28490590e7e413435982750e7a003c83086df0f4a481c82e8859106d00ee35882750292051c7b58f9705b600ec83f88692912219c2669031233a41f446d904c83c7078c7db925d06ef1eac82e41e38d6201b40f18867114646141bb920482a740ec4218fe70d1609d412c8e611cc640941d388dd06f6219c7b88b4722ca46742c88595263e495484981530a561e4a2c0c13d07ef0e148fc83f688b311640a2870b2596040a276cfb703c623fa275c60702ea15e205cc0b909d61fa2138c271251e13b427485810bed17d601b8df68387005400881c2826f012409b457391d212da298d10322be12da181d1f709fd037e162830d04ce1ef420a83032826037a181c4150f7a0b148d78302897f41a4a0342e5800a0b9225bc225266111b631c8698840f181c103428789060a1a21ac3af282d0fde02f86d287db1fcc35442e1893a1b6a062c27501890b5e17082d687ab4ed49be43738c5e20ea1acc62d097d0d4e0028352854b18ac298423b878217d2017c03b005d08e60ca887a846f00141ac41a1881604063f881a1020108d63fa8788802f005c1b98239046a005c3ea8407100608dc4e689590652088c5009133132508e600b840727ce1b9423682a510061f5425b843525e6249c49a832102fa25fa11ac017047208ec1f683a90ce2198c20393e7047208d417683d507ed11b611c823b0f7e0fd21fbc46d149e0fdc25bc32112f111b611c8235080e0bb406093e70dca0a6c4e68803086b0c844a443f7880e200a1b9c7bd06e50fb600b82378ce219ac11b91431c5a0dca1eac0fb0e090ea63de93288747104c21a436383460a521a7c03b23a6475a180d4431f2a0c047c442f584ea0a3484c42cf87f61a4a152c7bd06c50a3e2a3947a851305b43ad427f8112123213cc5ff088508860d1925a842f17fc87d40ff85be0b747af40a1865e0d3a045c1a30b3500a631487e0804b1e8c995401f8c3e085a00bc01707da109c05083c707b60f641d5801f0116005c3de87bf0ce2198c3d98707005200945038a1d13fa285c4c48a09282e08a450a894f0636020450040a1a936005a014c237046a0bd41528e70804b08dc11a8e5923b6391c16e89fc803f005c1f68366802f08e411d801708160fd200bc01f004a005c89684050812107c0148237046a0f6404582890f6e15cc8ed4029804a44b420f883e802f08e411d8017080a0fd200bc025047208ec1fa841f0812005c01483d9107e022c0cb878f0ae63ee2012c0a1003e10841fb84050812088451b8a2101fe10a44e4866b0cc608dc11d82350ffa1fd43cc8a31147a0e8c512841b04f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cda095c5fd062903fe205861b01fd04a60e19274824f4fbc6b8412582360c4a090c131125d047638a90f28223044408e8b8102ea2f7208ec16d02e2315a088cc39179205bc6b741018696480c123401b853e04da00bc0170035037e00b80de81ff005c08040d7802e068200cc0170031034e00b85f2818b005c15a40b9802e0f32059c01707a502c600b81388153005c3484095802e1a32048c0170cf9023e00b8676811b005c0de407d802e19ba036c0170cd101ae00b866080d3005c3284065802e08ea031c01707c5018600b85b480bf005c0df405d802e15c202dc01705ed015e00b856e80ab005c27e402d802e00b2021c5e5043900fe20e828e807710742ff828e806b151ca3c40338bfe20b4737402f8c36111a00dc11f023a00b40de941c80170ae402482b28013006c82680092062002c2438f1d0906411423c80632075003e0ee821c801700d480b801b209a1cd482c86bf00da003c36f800b06161c92005c01b209a002c39f9045093240ec35290610ca601b4004903100663c7401b802f1cc2398c7cb86c1103a206c8b291dd0a2a1444395930725ca1334301855b0aa60a84060814a806b006c826873f208a002c01a8499207500d60198f1d00be006c82686a7001240c401b802f1cc2398c01a88fd120a52f402e872923ba49147f390251f364b9404781ed00d23e5a01ac01b209a00bc01f40338036413439f90450966002a017c0351e3a006c826805b005e003c139801b209a1a5c024819f04aa0a5c1a99024805f09cc00d904d001240c414c8281051a0a5c78e9017200e40940178f6b121e1cc47cb812520b100be005801b209a3994058830720b200cc81d849d005d00ce005850909664112005c00b1e3a00cc01ac01b05324132019c033120a491447e8729006a40ec004903100163c7401b801b209a1b047cb835506e24164362827d202d00d6004903100163c7401b801b209a0184a3f88ff120a45949229307011e13340919175007500ce00490310036413433f92310d9a40ec00d904d0d4e00ca005c055202e01cc02192b31f6e002c02b903b00364134004903128fe23fc8b283570069010e005801b209a015c81d86a500aa405c0049031053e0a8c8039025008651fc48c84ec80870a7c8038fe700d6006c82686a5001240c439d80430cfe3984731947f11fe23f48b2919d23ba495498f9281261a119c26684bd0ab63dac168862b247e02a4268400b80364134005805b851a401a005c055202e01cc00d904d0092002a02bc03300ab006c8268281001240c400d904d00aa3e5c33f8f9b0e5223f4094405580aa41140a385550ca6418202ac01b048500fe00490310cfe04a201dc551208900c60f5870c801300240189261209900c604684a5001201542c28937006100d682e87a720c100ce9289016805f1ce4822400b84e60a5c017400980364134046801b209a0024803803100ae4b7a004c0091f2e006c0198065001e3c740059017209a00d481d84810e7e0184822850d0e6a3dac82c80b7028a080201ac00b202e413401a86c5061649a2019d04d00624b7404640098066002478e8497095200ea004c03308ea0024803800b202e006c826828d1f6e00fc02d86c10a1a01b440e8f6b001e467434a84f720e6236c96682d120ba0e3c01a406d8036019639d904c80670024803801b209a00cc78e805b0e76003c0b48f6b0a1a019439a8481002241642d5903a8067012c03280331ed501961468681024e02cc16d834f0e7613343a6800e806705a4018c73b001d00267db869d006200e40198f6b1e3a01f481d850b208a12a400440318d3a015c0368f1d01220a7c039803100ca1382048c06d1e3a1a7400d904d202e3e6c433882f00fa40ec285904509524b7409a8009001e13347b58127016651c203ec01b209a13e435e803480db1a7402b801b209a3edc732812b053201b40eb81c9204a3f9c03e90171f3621b4922812d27ca411423a848104e240ec2d4824080fb0e5c14e882300fa2274032d03b0d7e0192036c06d012202e481d409180ae1cec285800f25be4112036c29901a6405c09a925120761cec285800f09de4112032c51720b100ee81d850b208900be0d3902480371ec4830400b801640ec00d8f1d005e40c4237904d011a006c78e800b207600bc818846f0075018e1708034805f00bc0319044805f00bc7cb801b1e3a002c81d873720b20d54251824280c700bc7cb801b1e3a002c81d91bd00770b8482680358e6a4162017c00b2076006c78e8075005e04bc82282e120b2466439a904c805f006c78e8043001640ec03a802f208a1cfc94d904c805f006c78e802f1ed6019417f8109001640ec03a827504b2127417084fb0292416418984731652219c8ce822f001e13d4595843f165a16ec7fe402f80ca1a2c00d8f1d001640ec13a82db0352049c0598859069e1ca426a8473208a0b8482c401b801640ec01a8063206201b482686b7005e121482287d3237a3f9c7cb803b0256006c7b5402f80da413403190310d1600d402f800b207609d40178f6b00763e5c8de9045027a1604364885b20b2133426982d1012a003a01dc12b007501b60319031001640ec39d80910e6a003c17c92f120b1018e02f800b207609d4031904d00da11cc7cd90591f2e0d5405cc491011b1cfc822406d806a219c394919d06f6) (ReplayFast.packedGroup 6 0x2a22110c04103922a7c0178ac70c0a08842f285e90472094e12f8a64847315a493f842d0866103c79c8239242e094c462857702c20dbc10783ef01ba4ed434342538c5a1634219842f119a0a042cd8275039a0a82110c605008210b4219843105b228cc37a927314ca103c95e821502c203042bb825309c9072630e813f808200bc56386050c5a15a42c6842d086610bc04981cb20f205842bb88c505020a842e940938ad21634020842d086609d49f7828114ca23140b88576805f105c30f8569229a41cc04987d70f4e00ba03fc041051a27bc03b81c90b1a15a4147862d0f7601042168433027e0a8c03f8ac70c0a088203fc58d0ad20a8c216842f1e7e0104147861f082e48e496593011e6e073c0ee8f070c0601fc0ab8a9f00d6067209fc58d008215a42e9828f09420a943018605153e04fc56342af811a4c7209fc58d008210b42e984b3085e128485880f1054604fc4b942a58c5a1eec2168433085e0a040ee88c50aee071c814428f808210b42178e9d051e377a151c041085a10bc8148f11051f12842e941c980820a344f780770392180c3028a9f158e0104078897303a71fe405741c98c5a15a42c681c904ea072e2168433085e07340e981cb0b35072631687bb085a10cc14081dd118a0722146c0770ad21634020842d085e0a3c1468e9d0ba612841518dde851b15a42c68041051a174a151c2a504e90a3603b828f051a17ec24982a2839307242bb42a58bf610b4219842f039a074c0e58654854710bc15083e509563ae43998ec511ee1ed40ec8e8c8543124c2568de2851f17ec31687bb085a10cc218828103ba23142bb81c722a101d603a945512510a362fd80770c5a1eec2168433051a0a3c110c28103ba2314110428f8ad21634020842d085e0a3c7508e9d0932174a147c5690b1a0104217828f05423ad2147c4a50ad2163402085d2851b01dc2fd862d0ad2163432088e7050209d6020842d085e39341508e488487010c83c41bf918e3f7203bc077051a45c44fc4077808206fc56589ef2226042492d807703460104217843102a62b1c956860504be29940358529153d06fe0df842d086610bc11486250bf61fd44fc898121ae2aa4293863f11ce23a446688c70b3608860e38576837f0104219842f037e27bc11089f8837f06fc121828f00822b2c3128605086610bc12f82750e4229ac3b888e7119a166c0d181a514f60f0493d42a18926174a147c7f5051b041c388932b0ee210cc21784310c5616644698815269e148a13ac433085e4e4c8b0872084870104219842f158e2b44110c6250d5a239c46682210b35078e12d838c837f10b4219861f082e06fc31285fb06fa090a0dfc0411596054e92d914d2472006488940418b7a1ff402081bf02a62b044f481e30c6108ee2168433086209d20f1c7a321e106fe0a980410b7a2b0414681e30c0e10b421981bf04750a360f185bd02de05d44d991d514c108ee0a985bd00822b042738711054222ec21784310475054e15081e3085e10c4916829728e501060f1828d008207e43039473034609f2020c28d0c5a1ff402080c50b962774218828f245a152c469810912962054152404182a6010415182af018a2782157c153051a18b415788ad119a0a3e219842f051d0abe150842d08622402151c0c513e9010614680410e9e18b40f1842d086610bc2ba88c5119a0a3e2cd81a328e5054e146862d054210bc2188153118a45a41474153851a18b4150842f0862054c4698815051d054e0f186050bf20a3431687fd085a10cc21785990ef60a8c20580410e9e054c0b09079103e2762151c9f5232e29e2146c5bd051a1eec15081e3085e10c40fc86070c5e04dc45d828e85431ff429282a10bf21f42150c7fd0a4a172c29782a315261f442de85cb150a18b430989dd0b9e0a82151c5bd0b9614bc54285250f2e18c48d18a8f0ee2184c3dc89dd03f218ac12e42a18f76078c0fc82a104ba07741e3881f0ee2068c9fc42a18f7610b4219843103f2222c12e88c90ef615dc0b7899e853f106c3bd85991026487214bc1a302124ab2140c43308621eec316888483c717140f1425d886610bc12e41e38b9e26bc2de8281156e1e5c55987b9052e27940f181f9155a0fb453881a50c56077214bc281081217143558ab685030a0406285c513c90a3e38a8518851b03144f4428183f21eec2de85c5155a18b4a39945b0346078c0ee427d8f7618b40ee42758c06137c129857684e72a8c86b897a84e318bc44241dd886610bc0ee426f822601742154261a556148a12ac53b04a908063dd84330862080212fc42d086639bc3aa91e884bb04dc9424255885a10bc044848a848f45a446242458f7610cc218862d0b120f9a121cfdd042508ee9a7851c845f0cd49cf4205883a080e29487e2840305f4317858883c718343038ab283bb04dc467859a83af421437a892f115e13920e5c8cf037f231c2bb41bd8c5e10bc2188715281d06a654d80f113d1069e38a85370fc506862a084de833f1b948a9418f8dda4bca0bdc587111505a6991896a82ab021c1d981e082a715ec2eb857e828f372c6e98c79284a36320a1c03f0bb20ab209ec12b22be0b3a09cc609062904de2188433105504d62019176826739bc22b89310bba22d43564131817244a405f412fa66a491c13283ef0ee250b4187412d83e6)) (q (ReplayFast.packedGroup 6 0x10e03f8043005e27a40de8815127a01e203fc043005e01fc4f4418d885e10c4299851880ff252c02089ef0c5210bc2188637043e020408489cf0e3a05f445f852280f34b0487a89d88087010c4fc405d885e10c4313851a808700bc4f4804113de240c92d805d0fe227d42ff8627008501762d8932a808700bc4f480430b6218d2021c109008227bc388842f0862148c29985ac805f10bc021802f13f2496c0d1807f0c7248643fa85b31d8900be021802f00ba01044f787bb00f206b44ec877107b606d4419407f8086017402089ef0c4a00bc0ee87b913ea1fc48d381ed1c850176021804113de17ec4f285c9005d010e017805d00fe473c021418b8a4e10b4218863f11b223a44aa88a10826474426f40798c5a10cc217829e8087062c02181cb008210b42189287018201e44b98a9f0342010499f8aaf085a10cc45688b1126a23242ba874f0eaa19945328acb07320f9c539407983164a1c060933f0086072c21684310c4a06340f389670a4e01e20f3c53520f21794217843104860a5c10f418d8c4a03042168433085e10c44b58a970a7e08820c5c043039610b42188161031a062c11c81e7018208ec312825d152e14fc03c425d847618940e5842d086615dc46388e904be18fc29f8a58847701045578a9f0a5608ea11cc18b031a08e44b541e7a2b217940f34043808210b4219842f12f62a8c563853f0c4a17f412e8161031a2acc2bb823b118a030406688cd1472166c20981a3008509769438041158e17f4312853f085a10cc21784310182088626f88ad119a166c0c1c1a3048501fe017807f0c9249641f480e901ba060a0e5c0410bfe182454f418383060a3203fc02f00ba01fc91c92cb02fe024c110826f02a6072c55b8a710f760972137d23902c210b4219842f0aee231446588cd115e4e4c91c817f229a0304965842d02a6072c137877b11a229ba137c42d11a22aa2110d23902fe05849658041085a10cc2178aaf0aee054c0e588c5159629cc466862d0ef61662049c04101262abc3018a9e80ff010411085f90baa176ca20911700fe2b1a110c041085a10cc217822102c206240bf826f158e2acc0e481cb0aee444c53c88c515a223343bd939284df08840bf818902c210b421987b904de15dc46288cd04e50a360e4807d043109ce0c5804104e605a4532427382fe062421786550346072410c426f80822abc0e481cb222629c455b825d8ef606b212ac42d0862075a110d28701d2037403e8242812717ec2fe8a9680ff0104557807f14c90176017861d00ba10ac108817f0392086410f81b3012601f20e4c1170391072e957806f0393044c016405d805e01742e481c90c4a08840e5896b233608e60b48960839718740e5884f042228ac83c915902fe039403e817b063229220e5c1c90c4a08842ff86250c3a10b4219842f086208440e54221956625ec10885fb0c3a10b4219842f0862072e83c915902c203942bb807d0a6a231410c91690212146a0e4c041158e01048cd8a6502d21724557417b80d208620b4c60504bd01fe3dc842d086610c4302875502f501768e7802f808200bc4db805d0bf617fc4d793231379017602089b7085e10cc02e87712726204c47586250c7e010429989b680bb01744e0925b034601044db8625086610bc218859b11a6205431c9355043e1c44084852280df045c953405d808226dc3128041136e10bc21887150a6616b428c402f8b1a00bc03f862500ba069403789e513b24c8c4fa87b90bfe4f5c4fc81ad0ee205a20d6c625086610bc9c9825d10260f9490e4169878e17fc0d183a71fe617fc3dc8433085e10c447388850b8e242474681cf1c9901be02e802f00dd04c6216843308623ac4757915080df068c037824280f301e431f406f834604c420481a5043201bc058882114e104c6204804d0087010c10a40798bc6137a037c1a3003a01ec03c806f026206741bc8a70826310b42178169039a04c20b4c42d085e161479f41318b0a40a202ec02f00fe04c421784330c4a166c40988eb035a08a40e5805d21ae05a202ec42f086618942cd88131276088454b8967229a48e406e805d02a6045c95381c884434534060861f085e10cc312859b119e228421684310bfa0ba427241cb8c4a3fcc2fe85ff04e5072655483e714dd022e0459112835b01fc312842f0866166c40988eb0a66191a098c9e5026206b206bc61701ad06b60d689f90c7210bc21986250b36235c43f87f526464f5c90c89f513b21dc43dc825d07ca0e2c31e89d4835b10bc21986250b36204c475893b119e441c13e83e507be4c8c4fa87cd0c7e1cbc3f041318bfe04c209fc63901fd04c699189f480ff00bc02089ef155e01fc565863900ed01fe020807f01a74c8c56340938bda04c2045c11704dd01fe020807f0c32456483c90d701ca25cc02e808b11a620540de408b8c5a0104219842f0b3616640d181a50ee208645398079078e0e9a03fc0410c3210b42178431153e1824045897300fe14ac8ac80c109be22b41408e9d035a3a82045c609008218b43b48a330dea18642168433085e10c48ac907901820374272805d115a045c466808b043101fe30c858520f101de20480d2805f0104219842f00ee1eec316828d13de01fc0178ac70c0a072454f822112e604fc04985e5039608740d1859b03ba234c15088ab04aa) (ReplayFast.packedGroup 6 0x174a0b3c07900ba004c05c89c126462adc0b7862702cd024e05c862700f22b4402e801301721804219842f0c86239c46681870346166c049418780f2496c56840f78c2e10b43f881870b063ac203cc0b90026180402e843308624b2479d405d802602e4113822500f225148e792a912f625bc312805d0fea496c99581a301ed017600981f9086210cc05c8601044e01e41128945239e25ec3dc92a912de18944448815130209144b192af021214cc02e407981a601e486280b9002610cc2188ad10c4e4b2445d818c80f3034c00980b9044a18040fc8079138208044ca87230102068c13e89b280f31ee400980b90c0207e4219843125520f6c03c8169110624fc49888930e8628fc9a18a1e82d302e43128629158101e63dc8013017218040fc843308621d24391842102360b5431181b307d622241889237102a1c44919852500f103de3b880f681a702e431380130c0207e4219842f0862444c08487f5020e4cac38887870a462054444878901a63b1a09bc76d0731034e8bc85b300f63ef205cc04101722abc0698041026e2b2c31787bb002607e421984310c1a05a44418927127e43d44498a731466062e20388208173004c02080b9136e05bc303842d086605a4462857682d3010409b8acb0f76004c0fc8433086209c205cc0130c0e010409b8acb03f244c453292a9239e2aec56382810eaa231405c4137808205a455d8137158e496c0d18639043e04243f7862b086610bc218932b020e1dc438882610b45061e20592ea83031e443f64169808204dc56387ef0f1104de020823515761fd4083932b0e221dc4009860d0f7207e4219842f086218ac44480f7102a068c9c8852281ef004c30687b903f210cc217843124e102e6009842d086605d42be40918c6e06f4481407f8ee24862021c13723c500be07280f7005900668ad801920f1004e0178043002602e403f81a9012206042e089450bfe18a431b890300ee4ed408489af02d2266c03589a90a7e18fc473916900b906060c092a9030e263c2098856830f060421592a904f626a20c0c62902c2062c0c08187032618dc0dbc1c9043d062e2ff81ed118e23a431f85bf0b8214b44d14181935e06240bf81c9036d02460d485ff0c521eec2168433085e10c404891510302435c7248e4d092611140f341818bfe190c47688ab03ce05840b3842d085e39247268585092625aca1e8a80812318a411480910c6e240c03b821d12d606ec0b48961031605840c881ed00d223140c0895a831718dc9da807712d605a44b0806b12ce17fc0c5409181224a1c07481ca8123024402681cb81ba0252048c16121ae45642f2861903ae2a5c481808103964ed4089809083af456430c85e502c210c4960890301024ed408481130122072c5388a4908361c7429387e2839705a40f68a45030223120d4c6290f7606a454d81d714c205a41fe8aad290618640e589b3045225bc29382d911b228ba0e5c5ff22fe072c92c41d78f7618a40d48a9b032a2ab42ff842d0862149c31f88e91142231c26f81dd03d9072e0608255145d06a62ff842d086610bc21881a91366435c4b7822922a2190c47688ab287a2a140e58a61032a09d20e5c1690b8e2ab20d4d19b14c205a42e48aac80ff00bc0e5821313662afc05c8013008601fc4b782290c524c8c55693db02cd01fe0178043002602e41098abf00fe06a20c6c715031901fe20b8629085a10c42fe853d00fe18fc0eb8aac8427010c0df80b9002610bc48192c1021229e420d88ee83af23a445086d509b9072e00980b90c52010c017842d08664aa455f9239229a41c40b080c1155a17ec2bb88cb118e22bc474863f0a6a23440d4896e82cf10b421985fb02ce1ab205cc0410086004c0178abb008210b421881bf158e10240e58a330c6e240c03b8109043a2abc0dd8605017225cc1108213250e187406081d7153d08863028041085a10c40b0801903da456c4658a9f115e1bd406684e48173010403b8aaf276a10bc21887490172292c943862f0e3a0584291824703d9072e02081bf158e010431b890300ee087455781bb044225cc42781cb00822a7c218825f14ca4ecc0348a4b0a560ab2110c84f039601040e493b304a507b621684330c0a15da0f3c637085a10bc4819287016e087404a80510b5e40a20eec0c1230506fe31b8903229a48e40dec019043906b69c6915a8027010c00981a18fea45c2049c235157d01e621784310c4e1462009c02f0086004c5688ac100f22aa40208acb0342260429f85ff085a10cc21881ad0182137c45888c90812024c55b85750eaa0d9c53541ada306010456581a1130214fc2ff842d086610c437684dd116223242bb8093156d06860208acb0bfe0104565842d086618dc4818077043a4ed40848ab7037602e4293805d250e06fc45d4079805e2b04021801315a216e403c40938c6e01da03cc61d00822b2c2ff842d08662adc049875514d601e449688c90e1106162b281bb030a41da049cab700822b2c2ff842d086615d4464892d00f301045658177109e28fa009c7f900f2105c26187e715522b0495480132596025203cc04100f21fbc5658ac10a7a01fc2dc8ab680ff17f4216843100fe50dc26f407f885a10cc45888c905d501e620b908d24ce130c372874f0fce13340498041085a10cc2188acb156e15d429e84411195))) (q (q (ReplayFast.packedGroup 6 0x344a12ec3271a2d06f619483271909062605c817f031209e412e8227037909e6287824683130c841938cd882ff1d0c1234139844e4f1c8af8138801f0b142098189001e05ec034807d2792087a007c1af02fe003a105c3fb041509c6201860d0dda4dcc8d24255889a13fa108c2550025079e2a98f7e837b02e412387430a6a09c410885ff07b6110c4748849220e09e420192b5264a4f0c97983b501820584372874f037a33a4a1286fd03ce1fac2f841bd8bfe110c4738935079e0e640de827ba1ea33d213cc62700ba307a108c61d22b6084483c80e502fe01f40bd42758bfe19148ae908484e709cc06680cb183d09ce68280c918c109c6385844904df1bb43778d048313062407a928684db05f463a40138026225a12ac0131011091e01d80b9048e1ff44528327175d091e123825484c3101c162927d2269095612a803b0172088c3fe863d0b8a066c7dc825f82da05bc6be425d864e307a12ac03b01720c9c0988c1e84a71bb43049351115a22bc49a892f0e1e238a123c0c50075091630687e483af10641c5413784464d22047c32f071100ee01d8bf51b9e02e4047813718e2153c1948cc6826f1834201822326924fbc6898d85080e0b143f2885112661f34372912b0d9e0bbc02783f5047a0cb490f83b3075e331c6d280170581023e01d80b90642355201dc0b903ae00ec09b808f048a06845c342458c4e0912047c1a1017208a431c85ff27ae1fd490c91c9020e1e1c38f806d0a6a1e7c123875d27de0ca46068627194a330c09a86e5011d091e3fa85350c4e18f411485ff006a191460f855719d104de01d81d7017204dc5fc8629048a2e1c2a78329173509162a385ff044e4d243228761175d08e645282138f6a44d209bc03b0172075c09b8201a2e21ed435741bd8442345a09bc547026e101c11481bd045244ec4748212837b4fbc16284070bfe31d461f86290e2a43ec1fe948322ee06ac4738c610dca313449a912b0d9e0f1c89b80e701f20fd43b8808d067206f41d34137840208a42ff8c1f1a2e151c6618629042604b4682813511d2342c3728849220e440c99293c3076a33a406081610e9e10141e881370be20dac67a845107de0cdc0d587110ebd07b68ad88c1242a0394046817a83cf4a44685403b83ae00ec05c81a103ce02e411487f5020e18e490c878727ae47243df81dd04724d2466181ec811f32e464c9425065e0ebc660921f011e113c11e869e83db4bf493486e30dc207b420382438ed63c0c7d2833c84730c8461741ed817208a4682827911d22124992933701821404685403b83ae02e401d81e786422f0201dc0b903ce07b411c884f00760c846ac403b845218a401d8d271a8a08ee1fe94828473151c11485ff047231d46c48557042508e6314864511d221241248c2f2206349a0f6c0b9045217fc0f682218c4e00d20f6c54703d9080611480350c524d2463a41e78a6a0f4435783d1080a08a40f38201042623a4424910710c64c9440292f2842708a413c4201845217fc9a481ed9a2e092466c41e7845217fc617803f18e9075e0eb80b917ee151c3fa862703ba361c8b8869b18e507763fa863c83af02e45fb81d70a9e0ca466441d78a8e3744314822918e6180432288e91092440c9f78d86828714d40a141cb8c0231ca0dec267005906a619a886281f703ec8a94193866a09b2069c3e904d902e60c98b1d01721ff421483d901a5064e09880b98172064c0d08afc8327010c05c8b6b044a2b9c0c6c7f5107d061e37a908502d30b9c96240b981722cbc5b78b6b030e2c740b4854f01a5061e5b790c516da05a44278b5d0bfa1abc4278b5d08120f444108b3f16961bb41fe943921e905a657e818716da05a458e8043044a2b9c46a83e902ee249c49a832521ea2c2c1e48b4a830f010c11291cf15cd05a602182250e862b9a0b3c71d0a4e203a07bcee902f902e65b78b6b0c5202e457e84db127224fc88388b501ee2db42ff8177163a213c7738b5c81ef2dac05c867315f902e6021822515ce0c6c3a18b1c8087010c07b945b017103de5b68167018a2bf40b48b6f0fee139c0c38b1d0dde03dc14d41878262059a0b4c62f0085059e02180b98c4e2daa021c04316d6516c0218b6b0172031457e40b980862dac05c81318ffa229205cc04316d62db458e86ef053602e45b787f709ce03de82b93d905b6402205cc893124e24d49a1913721ea2cbc3b880f71695010e0218673017103de88280d3864a2c2a05cc0b916de18e45b685ff0f72010c31d807716c6017487d8533163a239c474884f1142441c5ae8553097a1bb472884dd0ad6478205ccb6d00ba2c742ff8043109e2d7499d807991ce24d421c9482808701e43fc804280f301e458e840711aa02e49f78b3e8087229458e805d16da010c069813f16dd034e02e8b6d081650d42998715064a06ac2118b0b07862d2a021cb1d00862bf205ccafd286a2b9c049d2a32205009e20e802680f32db402ec6ef080214cc8bb404396ba040c2c540418b4e4cf2009c0d300f201049548013239e2b42009c16900ba004c05c860103f210cc21887b922a101060208093002602e430081f90f72189c02e80428083017400980b90c0207e4219843102ce010407b80d70c464542020c0b90c4e059c3f8805d002602e430081f9008210cc217843122a204c47638493046a) (ReplayFast.packedGroup 6 0x1c8a1fbc3e702fa30a21a9c293183d09ae9659227247106fe0be8d32834f41a48814137a20e05da013c1a7004e0fdc11c8ae3064e2eaa013c137034e08a401383f706a606fc1358b5f045f14cc0bb86271059009e09b81a7004e020415a4137834e04dc11a8bed0c5208bc1fb823915c62eac01a81bf17d508be0d38137046a2fb43148b8307ee08e457192a5175504de11a8027010208e40d3822f16c2342409b81bf00ba371209bcc67026e43146e2422f804e020411c81a70c7608bc20481bf0a66154c2a7840f275a3c540438327190508be299822e8763021c1d881de88231fe4208422f810218a421181910c8a23a442488e7126a08e4117803525163194a0f90f5189108be03c822f21ea33c2211c19106a62be41ff864528f223a45af884926464f345ad4413a2ba05da1becaf90fca2cea177c4370c8d0b9e3f283a11ae901e603c8c1a856b08941148af8843f2eac571928b170504ae2fe8b0302562da20d3c2ef07ee0b9c11a82ef07ee18dc013821f02120df496082b5097a104c948935308464b2c5ed81a717fd108e5c681a716fd104e56f8aed0e2a106c3f1437da58208e456c8ba7097a08d45da81a78836069a177c2350a4e18dc01382ef043e042496082b5045208941fb82390c76154c1be92cb0e161d94874854f08124eb47a781d90f6a42aa1becaf5100e2c0a177c53305dd058e0e0816285df43141fb82390c761c2c9cd83f7081e18dc2fe821f06fa042422188e722d21c54177440f84721c2c31d8765089104be1e1812e87ef18dc3a4802687bf0ff41ef432d865a0d321f7c3cb04ca028c9f043ed887e246a17dc2c505f50f8e077823687bf106c084837287a71f949698cee81bb05340a780450209009e11a802707a60f8c1ef8bbd044a08a46158b2b037e037431b92c11a92348c03b8d2f0142350a1f1c3d3004e2fb4112822918ce2d840df80dd0c6e4b046e28d7b00ee367c0508dba87bf4314100862928920f5e06a817c87a7009c1e983d7178e08941148c35166a06fc06e86372582357c69680771a7202846a943d79206042429e86290bfa0a2e38a828a87a7240c08485fd0c4e149c38c828a879f17f445a889123210f3618d8c24874f08941148af08747514456b439396fa089c56e438f971a089c576438995b2089c5bc43879716089c5754169a10a1bd40688168870b31ec1498c24840f18a416187dc825705bc18282070bbe1774426884b115e2324271812b0af10cde99292d31a3904ae372812a84b7311412d8c1285f7102407783a311864a1a173c53f05cd078e1d881e284fb10743dd942e84d718dc135419183225122135c1bf00ee5102095c74f0acd01e63f28ce4804f01e4013812b0c7608d439385330e32410c2df854c8027467c009402780f2009c135945326460cda135c5330e2a06ac13540278c52107438e87e1127a205401385d912060424299851e84d74b046974191a6464f12095c2351a9501e62938079064e09f41358239218a08d40c8407984fa09ac11c90c51622337411a8cdf0c5201e4095427d84d6431413e82fb06320df611a82390e1618ec029940320810bee13e8239046a0dd20c8c191166509ae2df863b046a18dc481821d037619642a687270f6216bc0e4904305f609aa1bdc2d31a5900de8179015006e3c621bcc6ed0de22eca1bbc77316060344591437586362c8a185c7810e2a1c645e3427f844a0c2a0f4c54504fd04b6112812c827b089c09e412983d204a219ec73d0679018e3f7806280bb189c02e42478f8a091a1b8c227198501d624b807486df0b141604237a26a0b14203823686d7100c37e43578c5e141a1aac7ef0b6d0b5e3dc82d683df07140f7435384722c621a7c5350549086e29a8ae283232c445958191166906de2fe85fb17c906463148274830b2bb418c8bb481d3011c0a540dd8c6e06140c880e901ba072402f821a832318dc0c28191036d0a2e2d687808323103c0c8820e80a71bb468e404f82ee371200fc25700a6013c00f426383363ee201bc03704c50a1614c828b211109a61628269050a0e4a1a5c3d70571099e13391ec846f08dc17643058c020c120a0c64710720502142c7c105c21b3a13bc5cd04ee0a147fa42779ffe09dc8084347876a1f1c3768c668687202c19ec7310e76437a13cc40722f647b413c9141227e498c2b64279858a48dc8bd801d04f1038e0718094866f17fc2fe8d48862b18a426d8907127d0c2e356915f266d0c1e299943e85ff18ec2a98533208d0bf66c78dcd280e31ea17bc2f716d10bee81a903f08f21204815804b1e290bde5818b45284a2dd2178d30b15f62b940b68b3c85df189c3c040bd8dc202f426542eb916a4cf2117c3c1045d0ba62938b5a85cf149c57142e18e021bec02a42db91ce24d489b42879e9a0a1c34190b0826705c409942b18bf60ac215ac637043e08740dd8068856317f46dd425b865e096c1c342ad8a6600ca152c52716c1059e20e81668547151c01940a1875e0282150c77122090a7e3fc817e82b30074008819c8047008c0ac924e853719cc0bf42978e2a1f8a031c56300c50a3e08182731ed90a063f78107265611c4140428d8fde158c083932b05031e0c036427d8bfa09220c4c627021e1c643c0417f817206240bf83271a2909e68a0833c831306242e782468313062405c817f064e)) (q (ReplayFast.packedGroup 6 0x43146e2804f0bfe20b2006c027001201946df82fb1b3e0694006816b18ce187c83c875902c235ec29983af014a191a0b5c00d004e00240328dbf0c0212dc47488490fca1d646bd400d804e00240328dbf05f6367c0d28dc50bfe096c47488eb220e21140278d09001a03bc5b083b10a9e32fa006cdc50bfe096c4749107009e342447588451092239c43b81a50c4a2a9c633834704fe4f0c99292f305121d3c0b0816b01821b9437586e71af61e348a98cbf1a9607cc0f187770efa003217dd41f004e00240328dbf1b8a17fc12d88e91092441c0208c67068e4f0c3f2874f02c20e646bd42d98c52106c3bd82d90bae4cba032d0c500ca08a40048629004e0bec182834506ce0d546ce8533086a1dec0f28d79032a36e21b3cb4907ce10d40d2877b12762cec409819522422d6a1aac5ff0c5203bc18083e719e20d4e29981b0868b05fc6de8d9901de106c68288e3066f44e40bb4305844a18a4a248c61189203541f342fb8012019402082fa860317fc06a42fb844a18a4a248c650a6618fc474910702ee062c60d4065804e002403285ff1b7a5104a248409032a35e421a88211b390196013800905f6096c473893507ce23a488380651b3a05dc11c8cf080cb0104013800905f6096c473893507ce23a4883884900ca31246ce932511264bcc26d80c119e21b948a98d2e80cb002401382fb04b623a4424806518ca1f941698d7880cb002412d88e9220e239c49a84db02ee0f1c18084050352306c0328c2a8603441c0048177109244d403c42fb82fe36f417d8c6100ba341402080ee85f736f429990fb00ba09244748d0528ee351216cc3e7034a0b62175c2cb00590b9e173807883530f040d4428d834a448213ac5e111cd018e083932b0d7618e420587bd269a09d4031828d24d20b243b585670e8e3c0a05dc8a501750a960b6917285130ebc144425b8c4a190a0ebd1930059055e0d281d68013096c0ab82a50012189492d81a32226042431c85fd0a4e18fc47387f52432041c3b887110bc10a960048027017608940d0835318e5097629e882c82af097412d80090c72009c92d93b501761c2c3fa93d7243648641ce90570386093c0ab8795246a0fc205dc639276a496c88987bf08160e7c8d380bb0c21097e12f8c3f02e231a213ac40d0f7e1fbc3b393270ac61be41aa40258f6a009212ec1dd0011096e0618008806f0cd41d482c7081a1dac01b418385d624fa095d227282a0672004c00904b6009c095829b0c4a17f40c18229054a18fc47491070ce62dd4a1393ef1689060e013812b053609749f785fd0c4a190c47588450082060c2a7867304e9060e04381f303060ecc6b64275993a08ec667425d8bfa009c095829b0c4a190c47488c7081209741b38b4484bb18942fe823b16ea1fe4991926716d21d3c89141f3834a0ec2095c027025608a429f823906ee07cc202825d18ea30943128275215e31ea12ec53f0452097431284b725160c144748d1110924c8c19b41f3804e04ac11481f318ea3114312823b218a31ea0f9c12b047214fc11485fd03e60f4a095c5fd004e2c0c05c81f9044a12dc31288e711d221244639107054a063c5ba87f926462da4095855b02de4f342bb83e125dd096e004825b004e10c414d42d98ef6327a147c4db164d060e0f081df02c2060a12dc0090a7a096c31485fd0689096e01380b9045202e414f8239051d0026100800881df03bc16c92870bca1abc9da91a90439093688c907881bf0f8c2a782fa80831024410403787821d9c12693ff00c2023493d4009808210cc31285fd0012089429e863f11ce21dc01b8c53034a0c046298c3506361064612840708420eac1e883d904b500de01b837b186900de18d818b1849002601b80df00120c0614e8300801330d439387191cb6002206fc0370bfa189432188eb108a23a4424802701be046c391829d0346070c9b183d3020a43f40a583ab2841037e2fe86250c8623a44249107031e1f940fc87270012357c3ac8d2c801312f429e85fd0c4a190c47391690e3239743c0851922a20424a21858f04323c9400440378bfa189432188e722d200dc06f837b8e921c8c2f78261060343141c240df986a1c9c18d8719184a1e04203810908420c041cb8218806f17f4312864311d2441c42481f90fca063c01b82f90236037a01bc53d0bfa189432188e722d2048c31d837b0e4e12f438c8e5d0f021464821905b22a204242c787b10a9a156c10c8009209612cc2528f25006d10ce02084318c4a17f41f2c53d068b18fc13dc8e711d224d48b481bf8f7612f438a913711c614642c783e5105501062fe8027008231d41128627267a0d144748d171092101c3f2842107a23622020c6290bfa009c02082250a7a06fc62682c321e906fe01382250a7a18a42fe81bf0e921c8c2f78261183e18fc4738935226e1dc41929105181906fe112862901ee30ba020c62900824cf447388e9126a21240df829d04f64b4c217d0f518990a7608d8407058a44d48bd91ed081e450489f85e7053a4f3a0dfd0f5037d010631485fd0a7a4cf412488e711d224d4883804111c60f748d2941f18e5010699e88e9109217f402087e5085e1d2439182d30bde0984674442f85a6349a06fc5fd00821f94217837b01be0b4c677442f85a6363a07bc5fd01ed10b629384238ef60792207c11b27d6) (q (ReplayFast.packedGroup 6 0x120481a432b863a4fbc491839d062a1fac1c982e50c7614cc2aa839f288e01249cc80a728be13fa18ac393065614d45a2831515e50cae1c9863b0b7e191c01d88e711d224d4883817d19de0cac622431da7de1abc1ec831c855f0abc9d48218873b00341908adc863b0c741ce43b1a7de0ea618e83a887270e4c112822915e50ea6582831918f9050e5a181431b1d0c7618b831d16250e7e59c81431ae50b961728adc873b2c145c8814319390e664748720872f0c6c5bc402180421ab21c2c10f11cd0df647388e9119a441c9a08afb16360dee4498b66821f14d408785e086f318041eb43778e8a23a21abc60103f2156c0f283570b310d9e45a88b3220218fa1adc62907ad0d560bb8ad886970c8457643478c4a18fa048c091004d0d161de93bb254d050e1148142866f2c04577833709b50856580817715dd024630e90790122085219dc13718490cb611283ff074251f442481a311d2087431186ac865705dc31292a516e90c2e18d8cee860b18a413f42fb87ce2ee2176cbc500ba2e8a173c60120d109562a48117039202cc12a42c7858e3e72172c14317a50b062ff860118850ad63bd83e706564d02152c53d0ef64cb2146cc2507ce3062074d115009a03a2144cbd917fa1dec5fa427199020fa41e181b504e20e9213bc7b1069509c63cd921a83b349a432d914882bf3d247aa84791e8502761f4815e812f027404b802c832f00440cb418180de08640c0814c839f034410641cd839a07640e78f08839b3cf40e68fea84bf15249bf423784fa24e487a4181837202ca092c61b0821001e08d82650582001c092816b859a451206fc52f0e8103163338180803f105c30f90e7003d029625e87bb0c1607e40ba855b03a620ac42388c511760edc28f84d50aed01e606f80790b7a1714a2d80a517d62b8c5f280c517061ff431e8bcb1cde24c440b83b7019222945d540a58b8a1ff4a2d80a5018a05ac37688a5046d05ae3fe863d018a05fc31687bb15d62fc45c58bd10ab607e4065835b076d02963fe945b018a18f40b586090dda02945768bf3171a097c5e940a58c664ed4a3980c50ffa0e74a1888a50e1602920b5c0c50ffa18f45758bf117fe2e2c5e8860301960edc42688af0e2605aa12fc0cb0eaa1f3c89e83b6846f1c2c08180a581ae3e1203cc07901be0e0c0528bbd063604c45d540a5a45a0424a2d8383014902ee201840116f101e603c80df02620e0c11a80b5976a0c6c5e3407981be04c403c40a58e2a029405a83dd017502d63ed91a5124e45a405a41fd87fa100c5be407980f2037c3fe838328b61c2c0fe8379023b1f6c393811c814b1c540528bc482d70de4234407981be04c406f8079018a18cc91694730706516c9da81130ffa172c90d863d02d607f65d5831b177905ae2e2819b04821c2c0b584e70c624a0c35d92fd0386197408284530156093c36c823706f2097c06881fd1751097e7bc8f811df61bfc7b9423796f22e145bb86f1170210fc36590be83fb03440fe8baf08ba3f52108d3b12109074e315925281eb07e41dc855b06b5037e5f480f5080e037c57480af0a82074c5fd86ed04e22e241908bc327de153c3fa8821179e09e45fe83df17b1083e20d837283a7037c0e98ae881bf03d42038be900f2083c162913501be0eac5c4860b218a2fec3768403031e24b44978875115e11a406081fd22a608dc1768bcf047a0cb4172420f81ea2f0c2038421063e0f645ce40f597d22ec437880f51712182c1ff80d108d222bc49790c5234a2fea07ac0f51761081623488af125e4bca101c23502fd078e5dc877b178106465bf877b170d05ce5ed877b17ed05ae5da8bff17a62e3484e8bf280c309941e58061067504061f582cb26d9038e9608bb880f3431403c8be917f6038c5d88173171203d6192819081c701e45fd8be902d604045fe93ef179e509c4938935080e18244108bd907ce2fd40f180f501c5078e203820f1e5205845f7875511f60eac35741918a9e2e720b5c40700f22fec5f48b89031e249c49a810117fa208487a8bd882031fd403c8be917f61bb445293f680f301e4098870b02021ff49a28baa820304c438580790ffa4d7206bc0d7019a032c5bc40d795aa034456c40bb897a080a05ad22d021218bc18540798ffa01e2052c4bd040901e64528beb0e160de482b406384ea190202dc3af054a1f92027c04f03ba0032027c05b007301e40068639001200e415a804f004e1fc40c880d72432066c3b880a50c4a096c47388e9119a212405a806305cd02d6624828d18bd0296021823904be09cc0818f5c80f3002401c82b5009e0034013863b0076512412d88e910920df4a24825b11d2212447588450c4a02946b18c3b034a0ec49528c950eba01e2052d44904b623ac4228531189231940d280a1075e515c62f85c718a900e6006802700721fbc05d40398072016e0d0800c807300340048039044a1a8c61587f5114a486c60d8317181100e6a24800d009e009c02d862504b6239c46686390e9248643fa88e52226496c9da8771114a486c08981a3038602d4890859d049e19ec3d18795020a3ee42ae900904ee417c7b680390d12040202dc0270012013c0068c611aee05b43fa911324b63ee40e1805a80cb11842318210809f4f5c006c065001200341128c67004e36fc312822916c214cc02080ef1a12) (ReplayFast.packedGroup 6 0x14cc31f88e7119a01fc9a040cb8366473c0658d511aa64aa46a68cd71126249c1928935191e0f9c1388d308197473c0d9800902ea4aa431380cb06e200241c292af021200242ad84570a661c5431f88e722d2037c2e88d3e86e3189c1b88385855a355a1b8c1750ab600dc22b8d368197356429980ca819306cc004837106f2444c8e7810901920c6c60e40c98c4e0c6c6118e6f0e3214cc06443798366473c1e6817d1272441c1bc8c1d02ee31b21bcc3cd02fa24e488380091cde0dde18d8c2286e306cc00491cf068f189c61982ad18590cb68e79444836709d4391811b036606bc1a341e18c7e009c02788e9220e0784198832c868f02cc0a5434598e60f9c63d433789964e2a159c8e711d224d488383e705650cce591835316e90cc647388e9126a441c15b83e702ee2f6a196cbff176a104c1a3432b871e08a41128b02812f02fc04b431d8f8a05fc18e87c502fe05dc49888b50c4a3fca18ec62501aa0a3218ccc1d044e2c6a18acc23044e2c82146c28d044e2c5487a8b228617086c31f4231a20e0c144498230860b05dc628405380a6342217dc05d16cd0bd601a8c6c84eb1c8c0d981af05aa046c04c809f04e908c65a78231251633e2165cbeb17664b4c5c541e197ce2fdc8428bae82334f8c0f041158c4e1ab205fc2cb022a131c07080be812f152404b814f02a2046405942eb80ba3062172c2f50ea10b2630085fd17050a1614293bc856f2e9c1f38bb485672d3c0bb8b1484eb0bac91b421b8a7a086a12ec5ff0c022e2a118c547169d078e36b82ba83bb0c6c60f41cba1ae0a6a0d4c337160506562ff81ca82b317fc0bb85431059049630085fb1859043e49a82fa81ff00d46694039966a337c01a8d5e801300e40049131239e34ac07f81770e86334207fc039001244c48e78d2b0bfe01aa065c62519be06c46af40c986ce24c205ec25d031d00de1f3877b1276204c1ab400980724fbc5db8009007200dc9f78bb721ae309c3008225017a34ac02e90fb19a2239c452818b126a1fd468f90f51a5902f601c803727de435c6138bb708161fe499188a5084a349466883ab065901ae3139064806f00e401b8bb700d600260048d2280d700e401b8b250a8e2edc114806b1a5a18a405e8d2b28f208e466840bd807200dc0358d2d0c522c942a386730ff2309c937928b19a101ae01c8037176e2c94114863901fe34ac0d08c2702b24d246684037807218ec0ee806b004e00345e08adb178e2ef431285470bfa00dc5e2837116f606545df87270aa61c5431f855b097a3b3c1bb40379782189456d84d70d8e2dec37280cb079e043c49f803705f501ae09280c9178a2b6c5e3806b16f6089c9a48239174501ae56d8405012201ac14d81e3017903260d480c904722c42064c125166617fc59a8177124e24c449a88b504620e9c578825b019209262dc80b884631014048806b05360f9c59341a9887604942028239045208c40b288e910924ad466e81a911ce23a449a8849256a337c87a8cd2846308c46194243966601745884231844230520ecc1f3180501ae1a2806a817b065405e8bbe821f2b6c07bcb7b254a2e8a064cb2d060a2cd205ec53503c901ce92d81af0c72444c3df81a10fea47248e7877f0b9202f431093a6807303dc0c680f727de00e43fa88a5009e043a01fc4bb08c900e607b863901fe00e486b925b0346444c08493ef0fea4a0c90c823524361dfc45288e50ee21c44064803f0a66043c112827500e503de9f780f703b20c6c3a18cee83b303dc9f781d90e8605f449c910707b6473c18d8ce519da1abc0c780c883b303dc3a193ef0072435c3148379019103de01c93ef03b2101c21080f7063e0f6464e40f7a7de18a4118800d01ee2f2a118c03921ae05f449f88b527de00e40ec840708420f64118860121f6089418f8b9084630c7c60241d983b2435c006810e83b30c2c18d8ba5182e14cc30082250491034e069916e807f2f3461f8c991ace08949e04039a7de0c8401c803f04620c7c582403fa7de00fc18d8b1281930c6c60b403f807e00e49f7824324b6068c8e792a902fe18e431d87f52432041c3b886bb0e2214d49c693670e4a076426482b30a020322159c625288a0e1431f4243807e199401c403f80724aa49f791cf02fe1894287803f044e0aca01fc53500761804945803f19dd032615982271eda032c0648ce4807308e401c4159880e18e494191c90fea4864063c6390f7e4d6c164824280e7096c25b85ff1885019625d856080770564621403980e618e49f781a1072600ec56e8b13286a2bcc4af8039057e0ffc11a9283243207e407f80b9166e1dc45a18625096e10640d287b911ce23a441488cd1092441c19983310b42117c97980c7019e1ba4379806480774fbc039803b021f0c6c5d2403b834218e431d80390076163494187f52432041c3b88711021d056601a8c16807704fc11a803a821f043c5d2929116f9043e1c9863b007203fc01d862502b217fc12d88e705664a9467081a5021d0ace18c8c1682b3310c9528cec8287489c0ac922280e708e49f7807301d60ea2053c2b900162482039d3ef00e60f641d44073a7de0c741c982e502860e741d8892306560c542ff839305ca18ec2998555073e191c4749107056e0acc03980a70d86012c27f86e50f9a4bcc2008c16856f0adc81f8f1524a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8b60048d288327039c16340db867e0022006c1c50019013e0e2804e81b30efc0c9400381b6000c06c42098a7e23cc9e341598c4a0562103c627006507de11382ee807700ec57941e782b2315a0f2c175096106fe67c8e6f19e506ce3778dc483070db4390416780ba2dd208ac7551cde479c2bf40f598a239bc62540d5988a08fc60940d3927e22d4065c6271fe5032661c8b39256a338a04fc0d11efd02762f887eb06d501fe1ba8b3480e70b747ec40138b92004a021c5eb013900de1918cce8027143c0c692a9008600dc009807300fe180494884431a16239c49a83e719e606d40648771019d01ce01b807300262c6c8e782fa80ff4a446884043a55200dc6378c6900e62bec0098043065a110a021c8e7126a0f9c62581b522c6032201bc073002617ec03f84bf013e4aa401b81b501921dc402180cb02fd010e314872122c20d5a01bd3ef008600dc9488ce8806f18a49f792a5006e3382021c2070085032e14f80d4813f4fbc04f884911d21c8406592a901a50356205822c81a750949f7809f109223a4390837c81974aa46c4409fa80e2d149998cee80ff01cc00993ef2552189c03f8043187e14d41bd407f8bf64aa4313801300e6190c474910711ce24d49f7807f0bf6189c32181b50ab6239c4668935013e03243b887dd272614240f240c9878a20ca04fc627239e0a8a03fd3ef00fe39bc8e7834480ff31141f38c3680e70634009807f0012032430083fb00e644440da8623078a190c4748849041205840fb809f01a501ce06481f900fe002403992a901aa032c6d08d0b046e3532065c07300fe032406a86010526032430080ca81ab0ab46a940c980fe00240398013183a31bc61680d5189603249548c6881ab01cc03f8c2d18de4abc084816706f2317a064c62907ce24e449f827d116a176c1ae407f80e6004c9f792a904ea1c8c08d82d50c4e068c03f8601036603240a7814b0a4a0304322915f041503266b28d831afa35d420d82a480ff30f46378c4b18d20cbc3bd880d07220eb412c8c0b04ee0e02039c01300e601fc0049407109223a408a407f80e617ec00992a900fe032429981be8193189c6178c61030609b203fc0730012004c1bc8c350dee473c61940738bf6004c13a811b0c4e01cc0d980d5056a053ca03852511e501ce9f781b306e201fa009c07301ea032492d81a3255218e40398013278a473c13840c980e6032407ac319002603d41138b5b01a24f1417484bd239e2d9c84286f505c503d61938afa819301cc064822700264f1495480b90c4a079c8e7853304620ccc01987bb01ea0c520f3d2a90172156c9f78b3b02ea115c8e78b5e8193004c03981030c764aa406480b90a6a0a7c13981e68193189c0398013278a4fbc06482c3255e04248e782a30a660a2a161c013278a01cc954831c819330ec57c85350066473c632407381924aa4009863b00e50a3629384bd0c7e239c8b488cd0a3e1ffc9a040c980264f14064828d05864aa46da92a90a4e18a401e863f1a9a239c16a893521ea3682161d2a91b8d0a360648013278a0a34149c2930c4a0f92149c62505260f5c6a142938c4a09d408d82d51b2e053c1f3852505850a366dd8d110526473c6e640c980264f14064862701aa0ad41468384871f0c6c68a428da5520a341c785270c7e23a442483b9007a33621c7c3d71a890e169548d171b7e42741bed1cf1ba10ad695493ef1aee33a49548293239e361a06ac62701aa0a3415a85330f7605d42ad845703f218fc47388e9110a212446383b70aee133c01e91cf1a910ad606a81750ab6115c31382b511d23fca15ac849056a0ee48e78d1c856b473c6e2428d84ea046c0a7814b0a4a030431f915f076d03562ad862727de002413a872302360b540d1814f0a4a18fc47480d5056a4b2425e8d6281ab4fbc6778d7b11b2473c6c740c980264f149f7807f25520dc406a92af021214cc06481bf8c4e0a3431f88e711d224d48b4817d037e30aa06ad3ef00264f1403f83712552035460f831b185d0356313828d01aa0fda146cc67184a0a4c14643718c4e09d4391811b05aa068c0a7852506e20dee9548033239e31ca1b8c033051a0ad48e78c50851b473c63d40c998ea31840b38c2e80ff30ec0048c4525520b5461f842d186d004e19680c906e2089c00992a90172496c0d18639239e1894299863f00fe0df2118d3ef20ca0a32103c625168a00dc59b401386e2089c064801306322da431485330c7e23a488391cf06f5033e2998715040d004e26680c906e2473c2998227255202e49f782270c4a18fc4749107051a156c46384eb0eae1d4c019831510920edc067897702ea15dc4739169126a0ccc96483e704624abc08481e50e2a037c26091df0ef2004a146cb4311262c4a118c8e7126a23a4312823105190dc60c683708363151c0d8427184e205fa1b8c0c906e22bec1938c1c868b0d146284371a55203241b891cf02fd0dc606493ef0c4a0dc41e281b50a66473c15181e50ee220ca151c2a318890dc695480c9063b473c18e42a396060a8c63d431d8a660c7463d842318a10aa629a8b008193063406480cba39e032c154835b055b0c6c68842a9819606cc004835b0c4e0ab418d8d1c819706cc00492a9019618e492d91cf03460dc466b8d511a9a189429982a886e309c46ab87550c4e14cca3342718c4a) (ReplayFast.packedGroup 6 0x4c03687f1027e054c299804f0aa6040c5e58ba5013e2df2036c63900264fbc00c805b0c761fd411a81a12392041c0bf8393058214cc0368625011e00ec32280bb010a4d2409688e9009e04d467388490dca042a05dc01327de2f4402e8ba4811f4fbc00c8062810b4fbc621929119d9018e2998b130c4e51e45a140198186018c3968085009e08941148019042a50d403540858026018c889925b0c720cfc3fa823503424d3490c842903861e841ec93d50746093c14240638e5a031c31c805b05f2021402780190fea08d49a69219020e05fc3b88711114a14c429a864711d2441c03183051831018e32388e7119a18941d781a527ea018a00cd1130c3a006492d40858fea229402d8235031a189c29981a104ba1914474910710921fd40838639239201b40bf80c70c76023c04280bb03061f3401a8bad0dca2de4085c44f264a030408540c78e5a030c0638235034205fc2988aef00ba2c02063c0c300262b6402e8aea811f512410d802702fe189432288e910920cfc165821f03fa520a02dc72d001208ac027805b21ae023c06387f5046a30bc45281dc818f031c1159103109223a41128216818f023c115804f00b6435c063823518e5031e3008225034d023e115804f00b6435c0e287bf0b1a14c4047837f0c721fd49a68107114a486c9ad86e107aa18541a38c0b062e3072047c22b0a621894027805b21ae30cc31c9113021214cc38c836710fa1fd49a69219243631443b8808f1821016e101822b0012016c114826d0bfe013c31c81ad01b614c412d88e711d621dc42287f5269a08840638c1518521d740ec40c78c7206b43fa934d24321dc48e48157018e3062136c2030456013c31c81ad00b608a4004853118660aa43fa934d2432191c628877111ce0cbc1d78419034a206202dc0090c7208ac0e280db0fea08d40d0934d243247240bf805b0ee214c457a8419034a0e2c43c9107042a031e20380c68457030c0d0822b002609b45bd822715b6022c11a8bc084db004c13b808b063609b213bc22b00260c6c1c4422b83c2004c082822b01160174136c235175d08ae115801306422b62115c05d020b004c08241e180260bb20efd0d70179074e9f78adc83a318943148bf880c7069431280628217171c85b4085864e2eca02dcb2715b6016c57840638886018c47388eb021621dc4668845071a16742d081f303be157c04281d0811f0eb404741b7a76e4c5a0c0d21b084e10a41f583c7081d016e112860100b501ee8c7824100f6086202dc1a500b5018e312806282d312f40e988ad07d9056604580090a624c8c6198c7b086a31440c5837681ab30d421a8c2881530354612408b84ea022c00493ef023602f48628bd105462e940ac8bc9064a097c5c8408b817a09d405480030c7205a4427808b0e9210ac0b084b1054905a600186a3015205a40c081e5000609d45df831b01862eb20c0c003017a185431c87bf0b1a09d40c083d5098a1fd49ad4181a7ae000a0b4c00304ea2dec0618396800702f486b80a90006060c0db80030152060c13a805d02d209dc5e340038152000c0f28181036f0a8c0db81e104ea2fcc5da81590b8e2f8a0f0c5ff0f8a09d419880ca836f0a8c3e280bd04ea03bc0c88549175a05645ee419185461d242f685e50e4602fc0378821037202341f580b308a20d848a58502830302a400181e504ea05a40b9cbc7063609da0b4c533015217fc312803d04ea2efc11c8ba302b2171c5dd40038b1a02f413a81230456214c417800302360a8c5bc815917020c9412f8b7680072e3438a84cd02461c9c5bd83970636101c0c580f3114a000c21081910f3a3e1a082cbb306362f12054c105015209d435187f5178a229490d8bb3062e2e7a054c6390b1a02f430d828101521fbc9ad81070cda1314968846d08a9045e0798703082a44aa082c0bd21ae02f413a8117020a2ffa08bc6250b1a09d4087825d0a66033c01e8173178a062c0038bb3064a2e7a087c0bd020b186c3fc840b26021092077c11b0301037607880bc818b08ec5ff40bd81ba02f40d08275218a013c13680270c4e10240db882101de078205ec0dd04ea013c31380c5218a4fbc5be8bcb017a2f42062c275009e09b431381b7018a1a8c862816905460782062c275004e013c31d810f0e5a444c92d81090226045c0d180c5020a101c3b583950841031631086390f7e132c19b83d508da031422a410f84ea43140874105820a08c65d7831b17810416027826d0c4e06dc146810504610a965df831b17590a360278be500662faa118c28d17e1041601988d91759037611882010e46046c13a80270c764c8c151816903864d8c08280dd029612cc2a6416984ea1a8c15187490c46001c0b4428b976a0c945d04169809e0a94145832516ee05a45cf42a5809e2eac5bc80bd17650a8e351829383160a72118c009040208c2145c325172d08c6118827d8c721fd490c87a3085108c613a9323021f043c118804f17da2e345ff816904ef2ed418f840722d61082118c2750462013c313826d0079043e13a8027009e2ef45e08bc7178a09dca13818b021e249a13bcb7b178a05a45d142758e86004a139c0091aa650946af40bd8c0202f208ac6050229037e31580de84e31814489409188120242030c65f00c1086e10d807884db14cc03c41b7836e01e2118c04f0591)) (q (ReplayFast.packedGroup 6 0x5fc312864311d221240178275004e05fc027800f018e060c5c28ae5027a2f92017c00f00320bf40c18156805346fc009400f83be00dc0208029001e0064006801f0a6a191c4758845005d00a6014800f27de0064006801f0122019c14d82d9166d0106014800f27de0064006884f19de01743398d8e806f003c9f78029003e00dc02086290032003430e81c502ca239c49a84090122213c83c853522b6230414d80c1244e0b6410c81090282021c1938ce1025e31f2020c019001a213c1938cee806f00a400793ef00320034427867300c500d69918d8e805f102430e90790d5e230490a816107564f4c0bd4029801e0064006803700b2007c00c800f001a01041fe802905561b9407d86290bfe190c4758845005e187421a9079006a05840aa854f18fd0106020802f0032003c006854700b24c8c01b864711d621140148019001e003430e843520f2153c0b0815519510166020800f00320034033801e808300bc0ef8029001e024414d8435001e00640068409109e151c32388e9064e441c4108673037d00de04881ca805f077c01486290032003c006801f006e00bc3e285ff07fa190c15586e501f6024403382b3053500de0ef80290032003c006801f005e0ff415586e50dde03ec04f402f8812077c014800f01220a6c21a867310422d3a014c029001e07140ef8037005e01641fe85ff0c4a096c47491070f9a1b9401a801f0032003c00680fb04b623ac4228cfb03e6153c644402f83be00bc014403783be00a400781c5006e010402cc091048d010600781330032003400f8625109e019c2ff80190362344201bc1df005f1f140c44029805214d400c800f001a00bc427854f006e3472017c019001e00343fc835e805314cc0ef8029001e00645a883af005e0064007800d0c3a069432388eb108a0932014c1df0032507c5ba400f8ce600a42a3812300b60164020800f0ce608e400c83310c8d019e20481ec80b702440bf40598032003c3398bff00b2213c02e8bb480b3006400793ef17a6009c5f681d1018a00a409181528053077c014403981022fe2017c091017100a6204800f03a64fbc0148ad90a9e50a456b805d047e2bac3fc900880531024007801f0c7645c4427854f0d5e14cc2a993ad1e2a2b5c3d98299207d003e00f800f0025007e01c8629003e00240148601012500a601c90c5005e00a42998c330e2a01742ff81ab182a062c6144039a18a00bc00c801f038a00a409f8d590b7204da017c02f03be024414d8009003e00e421a8019001a06b4311884f0052016402d804101fd016e1938cdc80b300bc00c801f001a213c0ef8029048500e600f81df003200340d68623109e00a401c802f803e077c00c800d00120cfc0e293230285007e014801f04ea2f040488b7b0c0200645e387150a6606ac071401f803e022c31280290012006431d8727005e2f1c5bd818515b61c54299860101ee042c0d5864517721ad41e388e9178a0c2432690ac805f1724045801f002600bc00c87270c4a00a40048125017614d48e783db0c8a041c474805b1aa21c541849022805f18940148009003218ec61a81a1166a14cc300864511d2212410582cf0182352c9c285010dca1c0c09a8d5e803f1024045858d0052002419f80190c761c9c0ec80670e2a14cc82185530aaa18740a1884f22b6230423a844b20f215a490a8ba303c2007c07282af005e4d7c81790031e3201648288685047e17d2033c0190e4e18ec04785330aa6019a0ecc08b0c4a00a400c863b178e14cc99f808f1aa60ac42a98d4b0ab6394c38d41a18052002400c8d5300b630d207bc01301ed0616014800916f6016c5df4167875a0d8a05dc0290012022c578805b165900a605d841d0e3a00a4183893e818f2e2ca038bf081234aa404840bb8642059c00480bb018e17fc00c81850342069c00c85b918e9068600480bb02ce0064298819384720f320c2c1c5067e066c078818482cf031c3e280190176003486b884f02ce2c8a0c4c01902ce08e459141438c3a10248ad90791182050a078c17102da31ba063c32101760024063818901e200649918c7a831302ec07881c500120cfc0cd818902da00640c2418981e202ec0e28009067e066c00c8c6f02e2061639387191f6503c600c80bb001a435c3398b748177006405d80f104ea2e340c28aed04724a445da418580320024a128bf3000616e45fc4157803202f43e2802702fe18942ff8dbb05ee082463740f181e2006413a815681e3006405d8275171a2ffc004833f17e6066c0ba87f91f71016e02d94068177062405d80f10032213c86b818481e3062405d80f1001200640138bed03a208ea0c4c00901e200640c4808f17e6060c0488bf8831303c40048019017a009c14d8625030608ec6dd40f1803203c405d8157a6462ffa078c15700120cfc00c884f00262ffca04826b01e23e9410c415780320ac405e8027053618941a7864511ce45a40ab8b75031237120abc0bd02a71fe417f413f8012006461a8531178d04de00c8273186904b600c86010bf631ba085c04f00122ef409e8b7a820f002461981831859040e02e8c16818f0b9c88140b7832602dc88d40bba2fe004a04fc01315b204cc58d408f909e004a02dc8490731009e13a802680330064351805a810b23a409b8c1680db4fbc02e8ce88033030c00c863b27de) (q (ReplayFast.packedGroup 6 0xc9c5d140278a661f140bf86250bfe00f2010c0190169007e0ef800901b6086c1038021003e2b6c5de8bbf1e520304129401f83be1f14048817f0c4a0c8400f8ae2804300641a58bc6803f0c84a1d83fd15b9004e00780130452048c862801f04ea0e1a00fc275001e08a42a78329173d004e0098019003e00845808275017a2e2c9f78c43004e02fc1498723023602046118c73086a314403781b9011a02cc0a5809b064a3042013c7150a6618a461984db127e00a46398027120500a6314801902b2511401e40218026007c0878020804f04241b34021a86a507c57a80d321e9007e31480190ce6077c204827515d600348ad88c10c3a03949f79079012a2d0c14d8533086a1c545a7808d043204241b3893f02fa1f74599877100ce0f1c0954013801e004c1148019003e09d45ff401f801e004c11480190ce6473c5c640138032007c009801f27de006406e8275171a102c05e861b188a1ad499187f901d6066c07890ef01523f1200fc01916ea19cc581401383be31ea007d3ef0032007c0098293010200d4013806d001e00bc31480350806009c009801f010200dc01087c5017a006416c82ab0dca1bbc0148ce70322338201bc27501162f32017c035001e004c13a8027003e00645e98081005e15cc6c440358026007c0408037006a003c05e8027003243146c382d9096e35ac47388e9126a21240c88056806f00d4009801f001e180405e80270032363c08b8cef07fe43ec4748849279a4c8c6c14035802609d4013801f011602045e6402f801e009c00f80191092441c992817725e603040cf8cee801f003c01390c51886004c00f80190e92040c2f7872304c20a72015c6cf00b1004e11c802b006a00bc01b81390c5209d42ff8013004e003c2a393490c8a04d45d28ce511d223b43728849220e22ac9e19325076a0584060874f0be210f422580c901121cec2474037805e1f14013823900c500d60158629005e1f1401c402b805e009c0078019168a00ac622402f804e00bc01a8629006e2d0c952823919d900de9918012806b009c00c8035002500be0098027001e4c8c6214013807600dc2ff802f0c52009c007864311d221249e1823900260bc49528ce704fe2e9201dc0370f8a00bc3148039804e003c11c803a806f00dc01c82390c0200bc314864311d221244738935004e0174952804119cd017658983a11679015e6c0804188724f3201cc275006e00bc314802703a64a9411c8ba4806f009c0078c43005e18a4013800f187a17ec57985470c8a239c49a90f5283e30da015d349005500be00c8027168a151c007812d188a07dc015c23919dd009e00f8027006e00e43dd8629005607e430083fb0c86239c4748849220600bc001c2750032000c0408bd6805f106c19788f7110e1c4415e8360805700e401b8027003e4314017804108360b64040800f032a00aa020c00f003e0064628829d05d500e601c90c5006e009c007801f003231ec2ff87490c46190c474829d067500e630081a7004e09d400f8019000600e201bc01f004e02f413a80190c76507c07780810a9206442e9402f84ea003c00f8019000602045c3402981e6454a013c027006e00a42e4802f0c520104300864311ce23a449a8849220608e402e801907ce0adc95a8ade8083009c01b805d004e00dc014802f008217fc1fe86290c8623b445588e7126a0aac2e4800f07ce2bd45bf800f00ae171c623405788ba1cec0f440418b92003c5c58c5105b20172017c027006e17240178040805300dc013800f0052015c30083fb078e01a4314864311d22124883910304164c5c0608161010e08e415583b501ae1b943a7808f254a02745d5408fa20e21248818354810f1804314864311d2212488183c715d64a9489a8bb280d3009c01b802900ae00be11c802f00b9015e01b802700ae01762dc817e80af017401380370082062c2ff86290c8623a4883806911ce233449a80570652003c1108c0080af0f1c314801f04ca441409787710346056c3a5859d0e22156418782cd0b8e015c0534069801e085202ec0370082062c0078b01003e017488282a90ee20b6c323405d98460c8c608405b880e09a489a4041801e00645818c7b047208846124037a646009a017c0190c4a14c457692a51769009e0208629006e003c8629445008218a432188e9220e009c07a8239005e003ca2286290c8609d411c841b265e0cbc475884511d221cc42486f7018e2c046118171075e0fe40aa81190f5e0d34608808318ba08f41ec81e2804f003c8629445003e0104314864311d2212401383fb2206082c98b9407018200a406382f105564d2c37291531759009e0208629001e431411c8027005f016c57d4027a18a009c0bf800f288a010413a86290c8623ac42288e91092007c37b80c7160205c40aa81631821009e00790c5288a010413a819b0c52190c4749107004e007c0178afb18da0ff415587cb0dca1d3c1e3834900b2016e17a8c1c80b30b14203915307ea03e4073833900d2099c016402f84ea003ca2286290c8623ac42288e91092239c4668935003e1bdc2ad80c7160205c40aa802f009f04bc7ad9104808343140208627006d0106007801918de31ec0998275171900de11c8275001e180432188e91092440c98b940705e24a945d6402f801e302c0c18c10804f431400793c5004e) (ReplayFast.packedGroup 6 0x55c2e7807924e61ee410085cb0c7a309c69185290031037ea2d82010b9e0e0c6a88bc51866181c0b787fd0706516c1008c330a9622946a48cdd0a5212f41ff80d10de20d92014c0292556037a04fc09f0b8a027c2de8c1d02ce027c60f816916f20dfca2d8c2282d3173c04f4167982e19e404f41658fea035a0b1c7f50019056e100808682b31fe400641578dde1bb466a405380a61bc40d94047808e01149434153864e04da05ac325016904ce18d8132828f0c9c190812e82870cbc0b6942a82830cf41a187370e7e43b2001c003051104fe0018340827b000ca0d4079800601e209dc003028d049e00181268273000c9bb413780062ec209ac003169904ce0018b30825f000c66d412d80062f0a095c0031ab504960018dc0823f000c63b4119800634d208bc003189d044e0018d68821f000c6cd410d8006364a085c0031b4d041e0018da8820b000c6d64103800636da080c00317dd03fe0018da281f7000c6a740f98006372207bc0031b9503d60018d1281e3000c6d740ef800631c2075c0031b9d039e0018cea81cb000c5a040e380062f3a06ec0031afd036e0018d8a81af000c6c640d580062fd2069c00317b1033e0018bfc819b000c5c440cb80062fea064c00317bd031e0018b1e818b000c67b40bf8006346205ec0031a0d02ee0018d0c8173000c5ce40b58006326a058c003192102be0018c868153000c65340a78006332a04fc003184102760018c78812b000c62d40938006318a048c0031881023e0018c6a811b000c57f408b80063332043c003181d02160018cba80ff000c5864077800632c2036c00315d101ae0018b7080d3000c6a34067800630c2032c0031aa9018e0018db080bf000c6e1405d8006374a02cc00316e5015e0018d5c8083000c68d403f800636ca01ec0031b5500ee0018b548073000c6b84037800634f201ac00319fd00ce0058016805f14bc14340298c56156c36e402785e60b7416f8f6e8043000c67b877b1a25007e0018d1319b64e7468d40199a4a348469181f90c1605a2009c00319d634647378d0c801f000c5a08b71169a09c45b2400980060ff467b8d0d1a361d543028008801b000c0574009a7621f2a001c009003e4fbc13a800f001a08940458081179a00645fc801305262ebc4498927064a24d45cd90f5000e000a004c01f001e0034112808b004209d40098403047208c49608903021200245d18bb90a6600a2004c01f04ea003c00682250026022c11c8231027606ec05e8903004205f449c910725e61b9412a8179001239bc20e81090c6e0c6c5d6853300ca0a5a010c01904ea003c006822502e5007e13a800f001a07ec0098021048e240c084822504720e2400c832b044e007c56f841b080614cc37783728043003413a800f003207ec1958225044e007c56f877b0c02033a00fc00d03f6003c1128275003e0f1c89a838900320cac0098893124e24d4192913705420e8a00fc00d03f609d400780190656004c112822703f2002456d801f048e08e49608389046e2b7a00fc00f001a089c13a822503f6002400981e515ca2b6c00c832b0c0204342e38ae08027003413a8013001e089400f8081011643145fb401f801a09d4009800f044a007c8628104803f02f435a840708422f141ec831f173d004e007822503f643141c3400d8032004c2ff8275003e0034010802727de0a4c04280ca804f008405e800d0f8a006401380810c4e0a4c0178c75183e14cc0bb8033124e31a449a8191085d00be00c82930bfe1f141bf802f086a00d460c806b060900d600c82930c4e02f43e280ef032215240f38c1c805f17fc00c822f1849009e010800d0102022c5c34021801e00849f783928043003c00c832b0042003c11483fd0bfe1f14299802702fe08e4960890315de2bd408480298dde083a013c00f045218a421a863f15ea23a41e39107226a0852010cad5001e0c9c11c8388801b00240108027005200bc00c862707fa003401a8c2f0a664b0431b8903027600cc61493b50212044c0dd805f185a106c1b9829701661854228803e806b0084014802f02fa24e48838e6f047207742dc8177183900be2ff8019005e03540c580cb08263052017c5ff06b500a600c81931869009e007802104522bc4007822900321f1411c81a8804300645bd8b8d001200840458b8702fa24e48838e6f0b722e12010cad506422dea00fc2750026007c0ef800f0032153c010800d0452213c9f7802716260c945824027801e0064006884f03be1f14048817f0452189c2a7837f004e10d401485ff06a500a658d80671629009e00c8b23064a2c3a010c54f0042213c9f78027174a0c945c840278042213c0ef85330f8a02440bf854f040e009c014802f00ce05dc1928927275e2e4a017c325173100a620488c1109e2eb45c78067242a2e9c0b3817a804f006414540218bfe1f1401081df0a66024400c862702fe4fbc5e98bcb04f60c2a010c1df0a660244204833f040e0084013861900ee04049b6936b0bde08641fa839b26c5009e5f28ae5175a03340c3402183be10242a78019104209e408f80b115ca0ca45cc401f84ea004c20481df0f8a003c00c8091001205fc312801f001a08a4427915b0c3a230407290790e4e0abc010843506020a3c0468715078e0732010c01900fd007e04881df003e213c010802715b6)))) (q (q (ReplayFast.packedGroup 6 0x80408f83fb07b2078c11e81430ba2032a00fc02d218a001402e87bb000e042c20d8201023e07e49f780db065e0fec87a893910520af4053840f063e04aa003d0c5005a00140c580bf0002001c1f7831b0255001e8628005031602fc19280a6800b00b400f8007000a4fbc013401f805a001c002800104020c6c03383ef064a056a003c02d0052001401680010402020439193ef000e027404880ef022e084421a8093019a06bc04b4007805a4fbc08d8081000a00044498007124e035c8848112800f0b444498927126a001c00f90f500be152412f814f04a2170c045401f821e097c19280a8800f18340688006800b00b4100800527de007c01482930e9202043918041018a027c07a80e70c46068c38a8021065e07e4201835907220af412c8762803f431401693ef000208040c5812f013e039c08d872305aa03a40dc8137078e0fbc04b816d015e04e438583b31f91001601680010402431417c80292582062c00f809f231224e420191070f961d3c1e385c70026101487f8335172a03649ff836926f60664002865d004500b601680430fea229401c80ae80870c7c3518039018604ba01cc6a3063600e4016c7f5243500a63dc804303f2100c0168893124e24d4014817d057e041c18f83bb011643fc06b402d8086100c016812f023200a49f78407127208b446a8873220e04b40a1818f25e608f403486e528d900b6016804504260102022c04308060004317817d287624e488392f30dca011487f83d90dae028c21082bb0572101c3f58233017a152425c404580020c7c057808501e651b42a493ef0605010e016820100ce0c6c109809e805b0804452802d013e0c6c033402d914a1c9c09e8001080600b4020812f0c5e05f4a1d8939017a441c2a4807b25e500b64498927126a0c6c014c11921ea015a013c8931262205c49389350002183420183c7104200a41f4817d226e1dc41d281b50372009c11683ef0169009e192802d07de028c096802702da0832016c0b10172025c0b681cf010900a6000831b00ae0fbc192808a804f030406881510a9201a200dc4a11ff9001e3768204800308049f78043004a00a408d829301021c8c074852f000e070c016807101560f6421083eb06220c3489f91410bce0a9c00d803d004e000416e807321ba42ac1489040804f010c9f7802905260204003803d005a046c3918071038602ac86283d908420fac186801b0622450489f85e70302020c012852f040203a43a485ed0bca15340a48503087a1e9c0138045009643d406783af01ad012e08980d30216045c0b686ef01f9011649c893b220e22a4247848b0e76014422e92f301d500f60738041026e03d421a80c4805b00a49f7811b00860204391800703860a4c0c087b508420fac9f483eb083e0c4491b913f04ae1ec415d40078e46046c03781b9000e053c01e814a800f01bc3a485ed0bca046c410800707d602ac188830d008a012c89f91410bce0534281854c8053009402193ef0052029403290c50e4e04f4100809900fa00b418d80e70082027c05f918907fa05b4317817d0a5e24e449e8849220e205410687cd0a42030437281090296014c4818ffc805b04f410090c500ae04ac0978067045a14bc317840111260c94306816d124e24c4058893522d2205c1ec90f5226e1464290820d084204643b884bd021203041f483eb00de0e940dc806902963e7404d802c8133084c014406584260804862807d027a02cc0958067045a026422e816d08f2019408a85b901f502ce18d804102fa117449c80f5220e16e400940a58f6200a204cc12b025e019c29786ef0242224a03ec12d063604da014c8a5243600a2028c45d01dd010e028809903d607c40fa82190842087402181c880f71cf487540518b9e063401292a900f601f42a6852f02a2053c08d813d0e4e432c7a8847b090242ec86f805120f501f601285cf255201ec0c680b301da038403e82190e46051409e87270b9220fc3d880a5126e0502059c0250b9e4aa403d818d0296046c09e8727107e1ec405283db0b9244d48d682bb005102960af80a5090211ec86040a5a1a2121c8594053a1aa1cec868403d81661532014c029025e00e619280b080530c7c18d80ae804b0064012803700520a8c01a4029804a00dc862806308021bbc014810d05aa1dd406480f104021a8c04a82d30c1a224c01c893124e605b440b8105041a03440c8803c8053009401b90c500c608043518095228e00fa012c02504020252012d0c5005204340318403004a00fc317817d287624e401e8873220e224c97980350dca101ca3688d5047a4fbc0648143007100a60c5831b0069009618d80c3006900662de80190fee009421440198b960e0c393922d021251cc0d1945b0402006403d87fd0c7a17142a588a501be014c38b811d014a0c6c67e80291a05047618d809e814b1c5c316870b02120c6c87986ed07e2029468740538e16014c38c90d50636117468040df8e161c9c141838f04de43ca00cc5c50402173c1c180df0ffa152c452807902ae00646168d4319ae18342018529097a034427188b710a208340b6863d1a490066a2d87fd0a962294385838301be055c08e87fd114a152c06f82010706006431e816702d21f0c6178cd9213a349a0b4cc3519be427469641679a961f0c6a2401981be0e0c3fe854b114a) (ReplayFast.packedGroup 6 0x16e4003400b838a012a002d13f028100069eb80010016001499183c7005a108420380128017003c0058029008a008c01c802c80170804028800b001a00049a4802c801b04bc02080050b7203d4316820100a21834005934327de24e407388490fca000c0008054800b0014005c001005a0804006822325820024001400584020004006802d27de00143a1941f001603e49a480ba8017002c009c327017d002e9a4942501cd00161008001001a01149eb83c70ff200ac0e09297000a002c01a80ca80170804000800d27ae01143fc802b03820f1c94b8005277204249f7813b005a009c1fd9425279a211c42887150c5e24d48b48933064e1e049a1832900260494095800b014d00169f78005005a03e466193492786040c05d884700b624d4033402b80024fbc9eb8201008a1fe409d8005001a00b4001817f009e03e4661934903fe4f0c08180bb0dca211c0158935273a03ea027c201000200349f7802d004e0fec3169425279a156c423884b126a2334422939d02aa04ac02780a680cf01f407b4037806e00ca01dc03b00ce40b4031903680cf01c4035902880ab0024016403782da00da019c001005a00cc9f78029005a0154022405fa152428403290a480ab1fd404e8055064e027a02ac051022e02443a180cd000e10d42dc80ee80a30004006c02d001a0ca4043400d80424f5c006802300670c8403340238786099488280230f3200ca025d323000d007e01b8090800f431400f804b00aa001c028808e80ab0144048400780a2001c08f405184460082025c00501020334069810101c6032c3dd841b03f218341fd832f04e21d547378927125a24c44438875102e0af41a8820d047a0b5c0609293026d007e862801f019a040407194250195007e00f8091006e008200fc005218a012c00f810b023e0ebc1fd8539279a03ac4238235126a43d402e404b81f2023c07f80dd009609140ff832f075e017c42386e50dda1bbc11e8935020602eca36802d001a1fd487a813a807740d48158065207d00d69f7942501c50086000802c8007005c0019472802f008406990c50196003c09b8003040203348a3925b002d00860078137004201fa007c019005a084c00640038006003c06a400380060064a2d817e8007000c3fe800f800200b40a980030fea033c0d193ef01c6101c89a882107560a540694003800600642e58044800700ec1208073001e00643fe855501021e6c3d887f50e2a433486390cb000601ec39391050171003e0d18073048200ec00c8201006a003400740358c5648b40848035002e1c5402888bd1026166c2ac90db00f2183c319945b227e450496888a52292015435990d90e76434a01ac4e70c621c443b88051255600d2040c27d002d01fe193802c80a7058c016401780322bb400b8131019d005e1938bb480170f2c1b7805304ca005c125800b0da20b82004c5cf00121d0c0a340098b9e00343fa85cf0e860c9c89880e7007244cc1f483c9081602fc954807f0b92002203fc123053e0e040de401180224a3a013c037004d01f60be80fa804b1234012407b8d96009203bc487004901ce297802480e3120c012406f89020092036c47f004901ae23e802480d311ec012406588f20092031c47700490186244802480bf0fec0db405987f6050a029c66d00c1006600c8000803b00740cb40518a42177c28e404b8c0a18340474045801a00b2021c0890049005600a801d015500fe34a91e4807711740124039864e0ca40574037806e062c01c4037806e4fbc089841b02c6035a01cc22327de039c00693490ff2036a01bd3ef006e056406d4037a7de00dc190822c806f088c9f78037080e003489d893911c6059201bc22327de4d24073402f897200bc01240358b4217742cf402d8402003a012c201007600dc01a802d004a00e4a2d817f006e19e42e28043007e2f845ee84b1179100fe01a85c50cf200e4a2d817f040200ec1118b5316ae0dfc59c40398b7a00d401b8201007600b60648223005900d601c80350ffa00dc10085c50086098a01cc679006b00b401b80c9040200ec006812702da056403193c32692211c01a87f5126a00fc0c590f5007100de41f87f9008a1ff4100803b255200dc01c804b01e2224c493893507ce1fd401f404b8e8600d2022c7fd00c500de2e087fd0e8600d4100803b01e2473c3fa8063007e224c4938935273a00dc010916f001e0fa419183c900ed010e0b0849f0221001600280cd01c605d40804005827e0014048403b812a00eca2d8c5c807702540218095008a316401d8b8106fe012a022c095258200e49548b81008a012e2e28c56808b025405080438cf230e201dc91f012900e6012810d168e00e41008c470446173c5ea4039821a00e4a2d8d94807300e41008c468073043433c85c51ac250946c8402d804a00ea014c3830001003e0148743001e4fbc072400f8052101c413808d005a04d4036816d075e0cfc02c90c5086a0924007402d831600a6014802d283e01aa016c0c70266031c014808d27ae01644498927126a44dc3b88325220a01fa014c08d018e04d4014842907b20c9403f40298fea1fe402c914700d5009e100809080470c340b5831280430f1c21487fd0001007ea1280cd000f028408b400582de0372000c02d0002007c0518005218a001c085805d21ea24e443993ef01b6)) (q (ReplayFast.packedGroup 4 0x7543da8042805b00dc016404ba4020116a53802e806b012c01a804500da3d5a025d0e1219e01bc7a9404580d600d2021c05f0086018c03890a68087428c035909e8083529c01ec021043900468c7886b0cb6004201cc4ad07e500de01b806b00e23f2a01bcfd300c63f3a01ad0d300c23d2a004c15d001100ce01990d3216a01dc7a54033806601940378f44801300242fb40339eae01a4861402d9fae3f440328fcc8003468c000402b8a960002013c49f00010096a398000804741bc00040218c96000200fc64f000100763078000802f173c0004003801e000a009c5c50001003e2de8000801b1ff4000400b8b960002004c0010b9605e2003cfed1fde01947f840018042001c00480170402002c19f80010019002e9f780070012038a003c01327de048c022800f053e07141008033006e007c193832100a60004003803d004a002c203801d004607fc1228cc30dca212c3678875004e016421a823d279e015a013c407021e009c08c4025824607140098201006e003c9f7801f00a600cc022829f000e002c01181ff048a1cec39e8731108e213442589351156211401583af020e171c3168043004a1f742cb81da80573ea43d98fae804f454c16280b7009a075a011c05d086a0004085401384460804019400f800207149f78201001b) (q (ReplayFast.packedGroup 3 0x2400687b7005e002ca53401f8012002c00687b700550066004800d0f6a1edc005800f00260064823904f00e2018481980751e3d0066004800d0f6a1edc0059047209e01ac81e40098012002c020400980320024018803c8013007c006800b001e005c00983c70012009200fc00d0f6a1edc00580328013007c01081c3251e114c32f84e9001100c6006800b001e005c05683cb0061008e35c8022800f01cc003400d801a10a2015c7b5006900a6022804b03d64a540158079294e00b401d81d5008600a497a820103d6490402480130f6a00dc1e0800f025100de17281ee805707aca53804b007600ac94a802d0006) (ReplayFast.packedGroup 2 0x80030016003c0098011003d00060018009001a1edc009803f23ca00e400e80010009000e00b800300420064004800d0f6e002c007801700260f441ec8015000e011c0ce8026800f00a40cd801b000e071c0164021801a00243db802f0042002c00780228043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33224 : (runProg 6 (evenMask 217) (s33224,get4 s33224 0) p33224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h24 h39 h56 h64 h79 h80 h96 h103 h108 h120 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R Z7406 u80 80),(R u1 Z3 1)⟩,⟨Z686,Z4258,Z686,Z686⟩,⟨(R u29 Z1509 29),Z5073,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6064,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3581,Z7542,(R u65 Z130 65)⟩,⟨(R u24 Z996 24),Z4563,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1828,Z5317,Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3795,Z296,Z296⟩,⟨(R u24 Z1155 24),Z4766,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1974,Z5472,Z1974,Z1974⟩,⟨Z2779,Z6753,Z2779,Z2779⟩⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,⟨Z1374,Z4911,Z1374,Z1374⟩,⟨(R u108 Z2164 108),Z5636,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3023 u60 60),Z7022,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R Z7439 u80 80),(R u65 Z27 65)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z4318,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5097,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨Z2381,Z6156,Z2381,Z2381⟩⟩,⟨⟨Z185,Z3642,Z7689,Z185⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨(R u108 Z1853 108),Z5354,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2575,Z6537,Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),Z3861,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4811,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u39 Z2002 39),Z5511,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2831,Z6793,Z2831,Z2831⟩⟩,⟨⟨Z511,Z4082,Z511,Z511⟩,⟨(R Z1407 u95 95),Z4951,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R Z2214 u44 44),Z5687,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3087 124),Z7165,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R Z7463 u80 80),(R u1 Z44 1)⟩,⟨Z904,Z4368,Z904,Z904⟩,⟨Z1729,Z5122,Z1729,Z1729⟩,⟨(R Z2457 u44 44),Z6280,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z247,Z3686,Z7755,Z247⟩,⟨(R u29 Z1056 29),Z4691,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5397,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z375,Z3886,Z375,Z375⟩,⟨Z1309,Z4833,Z1309,Z1309⟩,⟨(R u56 Z2046 56),Z5550,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6840,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),Z4119,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1443 124),Z4973,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5809,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7210,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R Z7488 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z960,Z4447,Z960,Z960⟩,⟨(R u39 Z1782 39),Z5159,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2509 113),(R Z6341 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3739,(R Z7807 u64 64),Z277⟩,⟨Z1114,Z4741,Z1114,Z1114⟩,⟨Z1947,Z5431,Z1947,Z1947⟩,⟨(R u113 Z2719 113),(R Z6672 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,⟨Z1350,Z4875,Z1350,Z1350⟩,⟨(R u109 Z2110 109),Z5588,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z6936 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z591 u44 44),Z4155,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1472 29),Z5019,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),Z5992,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u64 64),(R Z7297 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R (R Z7410 u64 64) u80 80),(R u1 Z11 1)⟩,⟨Z694,Z4266,Z694,Z694⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5079,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z159,Z3591,(R Z7556 u64 64),Z159⟩,⟨(R u24 Z1000 24),Z4571,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1837,Z5326,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1190,Z4790,Z1190,Z1190⟩,⟨(R u39 Z1983 39),Z5480,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2783 u120 120),Z6775,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,⟨Z1382,Z4916,Z1382,Z1382⟩,⟨Z2182,Z5642,Z2182,Z2182⟩,⟨(R u124 Z3031 124),(R Z7069 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3366,(R Z7444 u80 80),(R u65 Z31 65)⟩,⟨Z795,Z4336,Z795,Z795⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5103,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z190,Z3654,Z7706,Z190⟩,⟨Z1029,Z4619,Z1029,Z1029⟩,⟨Z1857,Z5361,Z1857,Z1857⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z358,Z3874,Z358,Z358⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4816,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5516,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6801,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z533 u15 15),Z4087,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1412 u95 95),Z4956,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u108 Z2220 108),Z5701,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3091 124),(R Z7191 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R Z7474 u80 80),(R u65 Z64 65)⟩,⟨Z920,Z4395,Z920,Z920⟩,⟨Z1737,Z5129,Z1737,Z1737⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6309 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z261,Z3710,Z7771,Z261⟩,⟨(R u93 Z1077 93),Z4704,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5406,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z392,Z3978,Z392,Z392⟩,⟨Z1323,Z4840,Z1323,Z1323⟩,⟨Z2069,Z5557,Z2069,Z2069⟩,⟨(R u113 Z2933 113),Z6852,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,⟨Z1447,Z4981,Z1447,Z1447⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5845,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R Z3180 u64 64),Z7243,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7496,(R u1 Z102 1)⟩,⟨Z980,Z4462,Z980,Z980⟩,⟨Z1811,Z5172,Z1811,Z1811⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,Z3759,(R Z7811 u64 64),Z284⟩,⟨Z1139,Z4746,Z1139,Z1139⟩,⟨Z1951,Z5437,Z1951,Z1951⟩,⟨Z2743,Z6683,Z2743,Z2743⟩⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,⟨Z1355,Z4888,Z1355,Z1355⟩,⟨Z2136,Z5593,Z2136,Z2136⟩,⟨(R u124 Z2986 124),(R Z6942 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,⟨(R u93 Z1485 93),Z5024,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6008,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u95 95),Z7312,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R Z7417 u80 80),(R u65 Z19 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4286,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5086,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6108,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z165,Z3613,Z7582,Z165⟩,⟨Z1004,Z4584,Z1004,Z1004⟩,⟨Z1845,Z5335,Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6504,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3842,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R (R Z1198 u88 88) u95 95),Z4799,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u39 Z1990 39),Z5493,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2787,(R Z6783 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z502,Z4064,Z502,Z502⟩,⟨Z1386,Z4939,Z1386,Z1386⟩,⟨Z2204,Z5665,Z2204,Z2204⟩,⟨Z3038,(R Z7076 u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R Z7451 u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5110,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z6212,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z194,Z3674,Z7733,Z194⟩,⟨(R Z1036 u88 88),Z4656,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z1861 108),Z5377,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2591 49),(R Z6567 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z364,Z3878,Z364,Z364⟩,⟨(R u29 Z1266 29),Z4821,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2037 39),Z5525,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6812,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z542,Z4096,Z542,Z542⟩,⟨Z1421,Z4961,Z1421,Z1421⟩,⟨(R u108 Z2225 108),Z5781,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7197 u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R Z7479 u80 80),(R u65 Z68 65)⟩,⟨Z931,Z4416,Z931,Z931⟩,⟨Z1756,Z5136,Z1756,Z1756⟩,⟨(R u108 Z2473 108),(R Z6317 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z267,Z3719,Z7783,Z267⟩,⟨Z1095,Z4731,Z1095,Z1095⟩,⟨Z1934,Z5418,Z1934,Z1934⟩,⟨(R u124 Z2663 124),Z6616,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3988,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1332,Z4848,Z1332,Z1332⟩,⟨(R (R Z2079 u103 103) u120 120),Z5570,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2953,Z6859,Z2953,Z2953⟩⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,⟨(R u124 (R u96 Z1452 96) 124),Z4989,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5862,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3205,Z7257,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z7514,(R u65 Z116 65)⟩,⟨Z988,Z4487,Z988,Z988⟩,⟨Z1815,Z5178,Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z6380,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3763,Z7844,Z288⟩,⟨(R Z1144 u88 88),Z4754,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,Z5445,Z1963,Z1963⟩,⟨(R u56 Z2750 56),Z6696,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,⟨Z1359,Z4896,Z1359,Z1359⟩,⟨Z2154,Z5612,Z2154,Z2154⟩,⟨Z2999,Z6951,Z2999,Z2999⟩⟩,⟨⟨(R u108 Z606 108),Z4172,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1495 93),Z5040,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u96 Z3294 96),Z7371,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R (R Z7422 u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z4296,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨(R u29 Z1564 29),Z5090,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6136,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z178,Z3635,(R Z7622 u64 64),Z178⟩,⟨(R u24 Z1008 24),Z4596,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u108 Z1849 108),Z5346,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2556 113),Z6524,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z332,Z3848,Z332,Z332⟩,⟨(R u24 Z1204 24),Z4804,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u39 Z1998 39),Z5501,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6789 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z507,Z4070,Z507,Z507⟩,⟨Z1395,Z4945,Z1395,Z1395⟩,⟨(R Z2210 u44 44),Z5674,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3083 124),Z7084,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R Z7458 u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4363,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5117,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6232 u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z7743,(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),Z4672,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1867,Z5384,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6577,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3882,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u93 Z1292 93),Z4828,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),Z5531,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2852 56),Z6833,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1438 u32 32) u60 60),Z4967,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5800,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7201 u64 64) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7484 u80 80),Z88⟩,⟨Z936,Z4435,Z936,Z936⟩,⟨Z1763,Z5151,Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z6332 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z271,Z3733,(R Z7790 u64 64),Z271⟩,⟨(R u24 Z1106 24),Z4736,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1942,Z5425,Z1942,Z1942⟩,⟨(R Z2677 u120 120),Z6656,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3994,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z4867,Z1344,Z1344⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R Z2969 u60 60),Z6875,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z582,Z4143,Z582,Z582⟩,⟨(R u124 (R u96 Z1457 96) 124),Z4997,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u45 Z2299 45),Z5968,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3209,Z7267,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7531,(R u65 Z126 65)⟩,⟨Z992,Z4507,Z992,Z992⟩,⟨Z1821,Z5186,Z1821,Z1821⟩,⟨Z2522,Z6412,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨Z1148,Z4759,Z1148,Z1148⟩,⟨Z1970,Z5452,Z1970,Z1970⟩,⟨Z2769,(R Z6712 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z482,Z4042,Z482,Z482⟩,⟨Z1367,Z4906,Z1367,Z1367⟩,⟨(R Z2159 u44 44),Z5623,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3016,Z7004,Z3016,Z3016⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4187,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5046,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7401 u80 80),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R Z7407 u80 80),(R u1 Z4 1)⟩,⟨Z688,Z4260,Z688,Z688⟩,⟨(R u29 Z1510 29),Z5074,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z6068,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z141,Z3582,Z7543,Z141⟩,⟨Z997,Z4564,Z997,Z997⟩,⟨Z1830,Z5318,Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z3797,Z297,Z297⟩,⟨(R u24 Z1158 24),Z4767,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,Z5474,Z1975,Z1975⟩,⟨Z2780,Z6761,Z2780,Z2780⟩⟩,⟨⟨Z489,Z4048,Z489,Z489⟩,⟨Z1377,Z4912,Z1377,Z1377⟩,⟨(R u108 Z2176 108),Z5637,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3026 124),Z7029,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7440 u80 80),(R u65 Z28 65)⟩,⟨Z788,Z4320,Z788,Z788⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5100,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2382,Z6164,Z2382,Z2382⟩⟩,⟨⟨Z186,Z3644,Z7691,Z186⟩,⟨Z1023,Z4615,Z1023,Z1023⟩,⟨Z1854,Z5356,Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6540,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R u24 Z1213 24),Z4812,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u39 Z2003 39),Z5512,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6795,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,⟨(R Z1408 u95 95),Z4952,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2215,Z5688,Z2215,Z2215⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7177,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R Z7464 u80 80),(R u1 Z45 1)⟩,⟨Z905,Z4370,Z905,Z905⟩,⟨Z1730,Z5125,Z1730,Z1730⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6291 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z249,Z3688,(R Z7758 u64 64),Z249⟩,⟨(R u29 Z1062 29),Z4692,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5398,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3946,Z380,Z380⟩,⟨Z1319,Z4836,Z1319,Z1319⟩,⟨(R u56 Z2047 56),Z5552,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2895 49),Z6844,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z562,Z4120,Z562,Z562⟩,⟨(R u96 Z1444 96),Z4974,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u108 Z2279 108),Z5810,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7212,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7490,(R u1 Z99 1)⟩,⟨Z962,Z4450,Z962,Z962⟩,⟨(R u39 Z1783 39),Z5160,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2510 113),(R Z6343 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3741,Z7808,Z281⟩,⟨Z1127,Z4742,Z1127,Z1127⟩,⟨Z1948,Z5433,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6676,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,⟨Z1351,Z4883,Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z5589,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),(R Z6937 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5020,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z5993,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R Z7298 u80 80),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z7412 u80 80),(R u1 Z12 1)⟩,⟨Z695,Z4276,Z695,Z695⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5081,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2338 45),Z6088,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z161,Z3594,Z7558,Z161⟩,⟨(R u24 Z1001 24),Z4572,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1840 u44 44),Z5328,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2532 49),Z6496,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z304 39),Z3827,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1193,Z4793,Z1193,Z1193⟩,⟨(R u39 Z1984 39),Z5488,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2784 u120 120),(R Z6779 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,⟨Z1383,Z4919,Z1383,Z1383⟩,⟨Z2187,Z5645,Z2187,Z2187⟩,⟨(R u124 Z3032 124),(R Z7072 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3370,(R Z7445 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z798 u15 15) u32 32),Z4343,(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,⟨Z1659,Z5106,Z1659,Z1659⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6192,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z191,Z3656,Z7707,Z191⟩,⟨Z1030,Z4620,Z1030,Z1030⟩,⟨(R u108 Z1858 108),Z5373,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3875,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u24 Z1222 24) u32 32),Z4817,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u39 Z2034 39),Z5519,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2839 u103 103),Z6803,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z536,Z4088,Z536,Z536⟩,⟨Z1413,Z4957,Z1413,Z1413⟩,⟨(R u108 Z2222 108),Z5756,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7192 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R Z7475 u80 80),(R u65 Z65 65)⟩,⟨Z921,Z4403,Z921,Z921⟩,⟨Z1749,Z5131,Z1749,Z1749⟩,⟨(R u108 Z2466 108),(R Z6312 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z262,Z3712,Z7772,Z262⟩,⟨(R u93 Z1082 93),Z4707,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5410,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2647 56),Z6608,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3979,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,Z4843,Z1327,Z1327⟩,⟨Z2071,Z5558,Z2071,Z2071⟩,⟨(R u113 Z2934 113),(R Z6855 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z568,Z4132,Z568,Z568⟩,⟨(R u124 Z1448 124),Z4982,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5846,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3181 u64 64),Z7248,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,Z7498,(R u1 Z103 1)⟩,⟨Z983,Z4467,Z983,Z983⟩,⟨(R Z1812 u103 103),Z5173,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),Z6360,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3760,(R Z7814 u64 64),Z285⟩,⟨Z1140,Z4749,Z1140,Z1140⟩,⟨Z1954,Z5438,Z1954,Z1954⟩,⟨(R u56 Z2745 56),Z6684,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z470,Z4023,Z470,Z470⟩,⟨Z1356,Z4889,Z1356,Z1356⟩,⟨Z2144,Z5596,Z2144,Z2144⟩,⟨(R u124 Z2987 124),(R Z6944 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4168,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1486 93),Z5027,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3261 u95 95),Z7349,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R Z7418 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4288,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),Z5087,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z6120,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z166,Z3620,Z7583,Z166⟩,⟨Z1005,Z4587,Z1005,Z1005⟩,⟨(R u108 Z1846 108),Z5342,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2553 113),Z6512,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1199 u88 88) u95 95),Z4800,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u39 Z1994 39),Z5494,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6784 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,⟨Z1388,Z4940,Z1388,Z1388⟩,⟨Z2206,Z5667,Z2206,Z2206⟩,⟨Z3051,(R Z7077 u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,(R (R Z7452 u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4351,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5113,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6216,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,Z7737,(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z4667,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u108 Z1862 108),Z5380,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2602 113),(R Z6568 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3879,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1267 29),Z4824,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5526,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2846 56),Z6813,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u79 Z543 79),Z4099,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1427,Z4964,Z1427,Z1427⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨(R u124 Z3096 124),(R Z7198 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,(R Z7480 u80 80),(R u65 Z69 65)⟩,⟨Z932,Z4420,Z932,Z932⟩,⟨Z1760,Z5137,Z1760,Z1760⟩,⟨(R u108 Z2478 108),(R Z6319 u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z268,Z3721,(R Z7786 u64 64),Z268⟩,⟨(R u24 Z1096 24),Z4732,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z5419,Z1936,Z1936⟩,⟨Z2664,Z6620,Z2664,Z2664⟩⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,⟨Z1335,Z4861,Z1335,Z1335⟩,⟨(R (R Z2080 u103 103) u120 120),Z5571,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2956,(R Z6862 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,⟨(R u124 Z1454 124),Z4990,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2290 108),Z5868,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3206,Z7259,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,Z7516,(R u65 Z117 65)⟩,⟨Z989,Z4495,Z989,Z989⟩,⟨(R Z1817 u103 103),Z5181,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),Z6392,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3764,(R Z7845 u64 64),Z289⟩,⟨(R Z1145 u88 88),Z4755,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1965,Z5447,Z1965,Z1965⟩,⟨Z2752,(R Z6700 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z476,Z4031,Z476,Z476⟩,⟨Z1360,Z4897,Z1360,Z1360⟩,⟨Z2156,Z5616,Z2156,Z2156⟩,⟨Z3011,Z6954,Z3011,Z3011⟩⟩,⟨⟨(R u108 Z607 108),Z4182,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1497 93),Z5041,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),Z7390,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7434 u80 80),(R u65 Z24 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4306,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1566 29),Z5093,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6140,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z179,Z3637,Z7624,Z179⟩,⟨Z1009,Z4599,Z1009,Z1009⟩,⟨Z1850,Z5347,Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6532 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3850,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4806,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z1999 39),Z5502,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2801 39),(R Z6790 u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z508,Z4071,Z508,Z508⟩,⟨Z1400,Z4946,Z1400,Z1400⟩,⟨(R Z2211 u44 44),Z5675,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7087,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R Z7459 u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4364,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z6256,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3682,Z7744,(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),Z4675,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,Z5385,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6580,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z371,Z3883,Z371,Z371⟩,⟨(R u93 Z1293 93),Z4829,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,Z5542,Z2043,Z2043⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6834,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u79 Z551 79),Z4114,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1439 u32 32) u60 60),Z4969,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u108 Z2272 108),Z5801,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7202,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z7485 u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z941,Z4436,Z941,Z941⟩,⟨Z1765,Z5152,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z6333 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z273,Z3735,(R Z7793 u64 64),Z273⟩,⟨(R u24 Z1107 24),Z4737,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,Z5426,Z1943,Z1943⟩,⟨Z2681,Z6660,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3995,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z4869,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z5579,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6876,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z587 u44 44),Z4144,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5000,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u45 Z2301 45),Z5980,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,Z7284,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7533,(R u65 Z127 65)⟩,⟨Z993,Z4511,Z993,Z993⟩,⟨Z1822,Z5192,Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3774,Z293,Z293⟩,⟨(R u24 Z1149 24),Z4761,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1971,Z5453,Z1971,Z1971⟩,⟨Z2770,Z6726,Z2770,Z2770⟩⟩,⟨⟨Z483,Z4043,Z483,Z483⟩,⟨Z1368,Z4907,Z1368,Z1368⟩,⟨(R Z2160 u44 44),Z5624,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨(R u29 Z1506 29),Z5049,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R Z6044 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u96 Z3306 96),(R Z7402 u80 80),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R Z7408 u80 80),(R u1 Z5 1)⟩,⟨Z689,Z4261,Z689,Z689⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5075,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2335 45),Z6072,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z152,Z3585,Z7544,Z152⟩,⟨Z998,Z4567,Z998,Z998⟩,⟨Z1831,Z5321,Z1831,Z1831⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3799,Z298,Z298⟩,⟨Z1167,Z4786,Z1167,Z1167⟩,⟨Z1976,Z5475,Z1976,Z1976⟩,⟨(R Z2781 u120 120),Z6768,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,⟨Z1380,Z4914,Z1380,Z1380⟩,⟨(R u108 Z2177 108),Z5638,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3029 124),(R Z7030 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7442 u80 80),(R u65 Z29 65)⟩,⟨Z790,Z4322,Z790,Z790⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5101,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u45 Z2383 45),(R Z6168 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z188,Z3649,Z7697,Z188⟩,⟨Z1024,Z4616,Z1024,Z1024⟩,⟨(R u108 Z1855 108),Z5357,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4813,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2030,Z5514,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),Z6798,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,⟨(R Z1409 u95 95),Z4953,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u108 Z2217 108),Z5693,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3089 124),(R Z7187 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R Z7466 u80 80),(R u65 Z62 65)⟩,⟨Z906,Z4371,Z906,Z906⟩,⟨Z1735,Z5126,Z1735,Z1735⟩,⟨(R Z2459 u64 64),(R Z6292 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z251,Z3707,Z7761,Z251⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5401,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R Z6597 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3975,Z383,Z383⟩,⟨Z1321,Z4837,Z1321,Z1321⟩,⟨Z2048,Z5553,Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R Z6847 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,⟨(R u96 Z1445 96),Z4977,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5816,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3158,(R Z7214 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7493,(R u1 Z100 1)⟩,⟨Z967,Z4451,Z967,Z967⟩,⟨(R u39 Z1784 39),Z5163,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2511 113),(R Z6344 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3756,Z7809,Z282⟩,⟨Z1128,Z4744,Z1128,Z1128⟩,⟨Z1949,Z5434,Z1949,Z1949⟩,⟨Z2734,Z6680,Z2734,Z2734⟩⟩,⟨⟨Z465,Z4012,Z465,Z465⟩,⟨Z1353,Z4884,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5591,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2984 124),(R Z6940 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z594,Z4163,Z594,Z594⟩,⟨(R u29 Z1475 29),Z5022,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R Z7301 u80 80),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3327,(R Z7413 u80 80),(R u1 Z14 1)⟩,⟨Z696,Z4277,Z696,Z696⟩,⟨(R u93 Z1531 93),Z5082,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z6092,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z162,Z3595,Z7559,Z162⟩,⟨(R u24 Z1002 24),Z4582,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1843 u44 44),Z5330,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2549 113),Z6497,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3829,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R (R Z1195 u88 88) u95 95),Z4794,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u39 Z1987 39),Z5489,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,(R Z6780 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,⟨Z1384,Z4920,Z1384,Z1384⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨(R u124 Z3034 124),(R Z7073 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z7447 u80 80),(R u65 Z34 65)⟩,⟨(R (R Z802 u15 15) u32 32),Z4344,(R (R Z802 u15 15) u32 32),(R (R Z802 u15 15) u32 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z6196,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z192,Z3671,Z7708,Z192⟩,⟨Z1031,Z4651,Z1031,Z1031⟩,⟨(R u108 Z1859 108),Z5375,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,⟨Z1254,Z4819,Z1254,Z1254⟩,⟨(R u39 Z2035 39),Z5520,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2841 56),(R Z6805 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z537 u15 15),Z4094,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1415,Z4959,Z1415,Z1415⟩,⟨(R u108 Z2223 108),Z5769,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3093 124),(R Z7193 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R Z7477 u80 80),(R u65 Z66 65)⟩,⟨Z927,Z4404,Z927,Z927⟩,⟨Z1751,Z5132,Z1751,Z1751⟩,⟨(R u108 Z2467 108),(R Z6313 u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z263,Z3716,Z7774,Z263⟩,⟨(R u93 Z1083 93),Z4708,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5411,Z1924,Z1924⟩,⟨(R Z2652 u60 60),Z6612,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3980,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1328,Z4844,Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),Z5566,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨Z570,Z4134,Z570,Z570⟩,⟨(R u96 Z1450 96),Z4985,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u108 Z2286 108),Z5852,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3182 u64 64),Z7249,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R Z7500 u64 64),(R u1 Z104 1)⟩,⟨Z985,Z4476,Z985,Z985⟩,⟨(R Z1813 u103 103),Z5176,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),Z6369,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3761,Z7833,Z286⟩,⟨(R Z1142 u88 88),Z4750,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1961,Z5441,Z1961,Z1961⟩,⟨(R u56 Z2748 56),(R Z6688 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z471,Z4024,Z471,Z471⟩,⟨Z1357,Z4892,Z1357,Z1357⟩,⟨Z2145,Z5597,Z2145,Z2145⟩,⟨(R u124 Z2988 124),(R (R Z6945 u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4170,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1488 93),Z5028,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3263 u95 95),Z7354,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R Z7419 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4290,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),Z5088,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6128,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z167,Z3632,(R Z7596 u64 64),Z167⟩,⟨(R u24 Z1006 24),Z4588,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1847,Z5343,Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z329,Z3845,Z329,Z329⟩,⟨(R Z1200 u95 95),Z4801,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u39 Z1995 39),Z5497,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6785 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z504,Z4067,Z504,Z504⟩,⟨Z1389,Z4942,Z1389,Z1389⟩,⟨Z2207,Z5670,Z2207,Z2207⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7078 u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R Z7453 u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5114,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z6220,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z218,Z3677,(R Z7740 u64 64),Z218⟩,⟨(R Z1038 u88 88),Z4668,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z5381,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6569,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3880,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u93 Z1281 93),Z4825,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),Z5527,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6815,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u79 Z544 79),Z4102,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1435 u32 32) u60 60),Z4965,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7199 u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3471,(R Z7481 u80 80),(R u65 Z70 65)⟩,⟨Z933,Z4430,Z933,Z933⟩,⟨Z1761,Z5148,Z1761,Z1761⟩,⟨(R Z2485 u80 80),(R Z6320 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z269,Z3722,Z7787,Z269⟩,⟨(R u24 Z1098 24),Z4733,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1937,Z5422,Z1937,Z1937⟩,⟨(R u124 Z2669 124),Z6624,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z4863,Z1341,Z1341⟩,⟨(R (R Z2081 u103 103) u120 120),Z5572,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2965,Z6870,Z2965,Z2965⟩⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,⟨(R u124 Z1455 124),Z4992,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2297 45),Z5956,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,Z7260,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,Z7517,(R u65 Z118 65)⟩,⟨(R u24 Z990 24),Z4496,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,Z5182,Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z6400 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3765,Z7846,Z290⟩,⟨Z1146,Z4756,Z1146,Z1146⟩,⟨Z1966,Z5448,Z1966,Z1966⟩,⟨Z2754,Z6704,Z2754,Z2754⟩⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,⟨Z1362,Z4903,Z1362,Z1362⟩,⟨(R Z2157 u44 44),Z5618,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3012,Z6987,Z3012,Z3012⟩⟩,⟨⟨(R u108 Z611 108),Z4183,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z5042,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u109 Z2325 109),Z6032,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7398 u80 80),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R Z7435 u80 80),(R u65 Z25 65)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),Z4310,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨(R u29 Z1568 29),Z5095,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6148,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z180,Z3639,Z7625,Z180⟩,⟨Z1017,Z4602,Z1017,Z1017⟩,⟨Z1851,Z5351,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6533,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1207 24),Z4807,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u39 Z2000 39),Z5508,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u39 Z2807 39),(R Z6791 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,⟨Z1402,Z4947,Z1402,Z1402⟩,⟨(R Z2212 u44 44),Z5678,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3085 124),Z7089,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z7460 u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z883,Z4366,Z883,Z883⟩,⟨Z1712,Z5120,Z1712,Z1712⟩,⟨Z2450,Z6264,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R Z7747 u64 64),(R u65 Z233 65)⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5388,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3884,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1304,Z4831,Z1304,Z1304⟩,⟨(R u56 Z2044 56),Z5546,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6835,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u79 Z555 79),Z4115,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1440 96),Z4970,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5805,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7207,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R Z7486 u80 80),(R u1 Z90 1)⟩,⟨Z957,Z4442,Z957,Z957⟩,⟨(R u39 Z1770 39),Z5155,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2507 113),(R Z6335 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z275,Z3737,Z7803,Z275⟩,⟨(R u24 Z1108 24),Z4738,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1945,Z5429,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3996,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z4870,Z1348,Z1348⟩,⟨(R u45 Z2095 45),Z5580,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2972 u60 60),(R Z6916 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z588 u44 44),Z4151,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1468 29),Z5014,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z5988,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3232 u64 64),Z7285,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7540,(R u65 Z128 65)⟩,⟨(R u24 Z994 24),Z4556,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1824,Z5314,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3793,Z294,Z294⟩,⟨(R u24 Z1153 24),Z4762,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1972,Z5464,Z1972,Z1972⟩,⟨Z2777,Z6748,Z2777,Z2777⟩⟩,⟨⟨Z485,Z4044,Z485,Z485⟩,⟨Z1369,Z4908,Z1369,Z1369⟩,⟨Z2161,Z5632,Z2161,Z2161⟩,⟨Z3019,Z7012,Z3019,Z3019⟩⟩,⟨⟨Z682,Z4254,Z682,Z682⟩,⟨(R u29 Z1507 29),Z5050,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6052,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7403 u80 80),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R Z7409 u80 80),(R u1 Z6 1)⟩,⟨Z693,Z4262,Z693,Z693⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5078,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2336 45),Z6080,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z158,Z3589,(R Z7545 u64 64),Z158⟩,⟨Z999,Z4568,Z999,Z999⟩,⟨Z1834,Z5322,Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6444,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z3800,Z299,Z299⟩,⟨Z1187,Z4789,Z1187,Z1187⟩,⟨(R u39 Z1978 39),Z5476,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2782 u120 120),Z6769,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,⟨Z1381,Z4915,Z1381,Z1381⟩,⟨(R u108 Z2178 108),Z5641,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3030 124),Z7032,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3363,(R (R Z7443 u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z792,Z4332,Z792,Z792⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5102,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6180,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z189,Z3651,Z7699,Z189⟩,⟨Z1025,Z4617,Z1025,Z1025⟩,⟨Z1856,Z5358,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3873,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4814,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u39 Z2032 39),Z5515,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6800,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z528,Z4086,Z528,Z528⟩,⟨(R Z1411 u95 95),Z4954,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u108 Z2219 108),Z5700,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7188 u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R (R Z7467 u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z907,Z4384,Z907,Z907⟩,⟨Z1736,Z5128,Z1736,Z1736⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6296 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z255,Z3708,Z7770,Z255⟩,⟨(R u93 Z1076 93),Z4703,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5403,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,(R Z6599 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z386,Z3976,Z386,Z386⟩,⟨Z1322,Z4839,Z1322,Z1322⟩,⟨(R u56 Z2050 56),Z5554,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z566,Z4128,Z566,Z566⟩,⟨(R u124 (R u96 Z1446 96) 124),Z4978,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5842,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3179 u64 64),Z7224,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z7495,(R u1 Z101 1)⟩,⟨Z979,Z4452,Z979,Z979⟩,⟨Z1789,Z5164,Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3758,Z7810,Z283⟩,⟨Z1138,Z4745,Z1138,Z1138⟩,⟨Z1950,Z5436,Z1950,Z1950⟩,⟨(R u56 Z2736 56),Z6681,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z466,Z4015,Z466,Z466⟩,⟨Z1354,Z4887,Z1354,Z1354⟩,⟨Z2133,Z5592,Z2133,Z2133⟩,⟨(R u124 Z2985 124),(R Z6941 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4164,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1483 29),Z5023,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3245,(R Z7305 u80 80),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R Z7414 u80 80),(R u1 Z18 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z4280,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z5083,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z6100 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3596,(R Z7560 u64 64),Z164⟩,⟨Z1003,Z4583,Z1003,Z1003⟩,⟨(R Z1844 u44 44),Z5333,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2551 113),Z6500,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3830,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1196 u88 88) u95 95),Z4798,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u39 Z1989 39),Z5492,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2786 u120 120),(R Z6782 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z501,Z4063,Z501,Z501⟩,⟨Z1385,Z4937,Z1385,Z1385⟩,⟨Z2203,Z5652,Z2203,Z2203⟩,⟨(R u124 Z3035 124),(R Z7074 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z35,Z3373,(R Z7449 u80 80),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4347,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5109,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6204,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z193,Z3672,Z7725,Z193⟩,⟨Z1035,Z4655,Z1035,Z1035⟩,⟨Z1860,Z5376,Z1860,Z1860⟩,⟨(R u49 Z2590 49),(R Z6565 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3877,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1255 29),Z4820,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5523,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2843 56),Z6807,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u79 Z539 79),Z4095,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1416,Z4960,Z1416,Z1416⟩,⟨(R u108 Z2224 108),Z5774,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7196 u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R (R Z7478 u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z930,Z4414,Z930,Z930⟩,⟨Z1755,Z5133,Z1755,Z1755⟩,⟨(R u108 Z2472 108),(R Z6316 u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z264,Z3718,(R Z7775 u64 64),Z264⟩,⟨Z1091,Z4730,Z1091,Z1091⟩,⟨Z1931,Z5417,Z1931,Z1931⟩,⟨(R u124 Z2662 124),Z6613,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3986,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1330,Z4847,Z1330,Z1330⟩,⟨(R Z2078 u103 103),Z5567,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩,⟨⟨Z571,Z4135,Z571,Z571⟩,⟨(R u96 Z1451 96),Z4986,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5855,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3183,Z7251,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z7513,(R u65 Z115 65)⟩,⟨Z986,Z4479,Z986,Z986⟩,⟨(R Z1814 u103 103),Z5177,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),Z6371,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z3762,Z7835,Z287⟩,⟨(R Z1143 u88 88),Z4753,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,Z5442,Z1962,Z1962⟩,⟨(R u56 Z2749 56),Z6692,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,⟨Z1358,Z4893,Z1358,Z1358⟩,⟨Z2146,Z5610,Z2146,Z2146⟩,⟨Z2997,Z6948,Z2997,Z2997⟩⟩,⟨⟨Z605,Z4171,Z605,Z605⟩,⟨(R u93 Z1493 93),Z5037,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3291 124),Z7362,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R Z7421 u80 80),(R u65 Z22 65)⟩,⟨(R Z722 u77 77),Z4294,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1536 93),Z5089,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),Z6132,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z174,Z3633,Z7607,Z174⟩,⟨(R u24 Z1007 24),Z4595,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1848,Z5345,Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z6520,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1202 24),Z4803,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z1996 39),Z5498,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2796 56),(R Z6787 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,⟨Z1394,Z4943,Z1394,Z1394⟩,⟨Z2209,Z5673,Z2209,Z2209⟩,⟨(R u124 Z3082 124),(R Z7080 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,(R Z7455 u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5115,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6224,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,Z7742,(R u65 Z221 65)⟩,⟨Z1039,Z4671,Z1039,Z1039⟩,⟨(R u108 Z1864 108),Z5383,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2604 113),Z6572,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3881,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1286 93),Z4826,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5530,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6829,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u79 Z545 79),Z4103,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1437 u60 60),Z4966,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2270 108),Z5797,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7200 u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,(R (R Z7482 u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z934,Z4432,Z934,Z934⟩,⟨Z1762,Z5150,Z1762,Z1762⟩,⟨(R u49 Z2492 49),(R Z6328 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z270,Z3724,Z7789,Z270⟩,⟨Z1101,Z4735,Z1101,Z1101⟩,⟨Z1940,Z5424,Z1940,Z1940⟩,⟨(R u124 Z2674 124),(R Z6628 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z4866,Z1342,Z1342⟩,⟨(R Z2082 u120 120),Z5575,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2966,(R Z6873 u64 64),Z2966,Z2966⟩⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,⟨(R u96 Z1456 96),Z4996,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 Z2298 45),Z5960,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3208,Z7266,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z7523,(R u65 Z125 65)⟩,⟨Z991,Z4506,Z991,Z991⟩,⟨Z1819,Z5185,Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z6408,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3767,(R Z7848 u64 64),Z291⟩,⟨(R Z1147 u88 88),Z4758,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z5449,Z1969,Z1969⟩,⟨Z2768,(R Z6708 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z480,Z4041,Z480,Z480⟩,⟨Z1364,Z4905,Z1364,Z1364⟩,⟨(R Z2158 u44 44),Z5619,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3015,(R Z7000 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z612 u80 80),Z4184,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5045,Z1500,Z1500⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6036,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u96 Z3300 96),(R Z7400 u80 80),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R Z7438 u80 80),(R u65 Z26 65)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z4315,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨(R u96 Z1645 96),Z5096,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u109 Z2365 109),Z6152,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z184,Z3641,Z7688,Z184⟩,⟨Z1018,Z4603,Z1018,Z1018⟩,⟨(R u108 Z1852 108),Z5353,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2574,Z6536,Z2574,Z2574⟩⟩,⟨⟨(R u79 Z343 79),Z3857,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4808,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2001 39),Z5509,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2828,(R (R Z6792 u64 64) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z510,Z4075,Z510,Z510⟩,⟨Z1406,Z4950,Z1406,Z1406⟩,⟨(R Z2213 u44 44),Z5679,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7147,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,(R Z7462 u80 80),(R u1 Z43 1)⟩,⟨Z894,Z4367,Z894,Z894⟩,⟨Z1723,Z5121,Z1723,Z1723⟩,⟨(R (R Z2456 u44 44) u64 64),Z6272,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),Z3684,Z7754,(R Z244 u77 77)⟩,⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),Z5389,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2614 113),Z6588,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3885,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1307,Z4832,Z1307,Z1307⟩,⟨Z2045,Z5549,Z2045,Z2045⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6839,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u79 Z556 79),Z4116,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1442,Z4972,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5806,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7209,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R (R Z7487 u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z959,Z4444,Z959,Z959⟩,⟨(R u39 Z1772 39),Z5158,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2508 113),(R Z6336 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3738,Z7804,Z276⟩,⟨(R u24 Z1111 24),Z4739,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,Z5430,Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z6668,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3997,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,Z4874,Z1349,Z1349⟩,⟨(R u45 Z2096 45),Z5586,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2975 124),(R Z6932 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4152,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1471 29),Z5016,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z5989,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),(R Z7296 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z7541,(R u65 Z129 65)⟩,⟨(R u24 Z995 24),Z4562,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1825,Z5315,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6428,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z3794,Z295,Z295⟩,⟨(R u24 Z1154 24),Z4763,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1973,Z5468,Z1973,Z1973⟩,⟨Z2778,(R Z6749 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z486,Z4046,Z486,Z486⟩,⟨Z1370,Z4909,Z1370,Z1370⟩,⟨(R Z2162 u44 44),Z5633,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3021 u60 60),(R Z7015 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z685,Z4256,Z685,Z685⟩,⟨(R u29 Z1508 29),Z5056,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z6060,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,(R Z7405 u80 80),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33224 ok33224)
