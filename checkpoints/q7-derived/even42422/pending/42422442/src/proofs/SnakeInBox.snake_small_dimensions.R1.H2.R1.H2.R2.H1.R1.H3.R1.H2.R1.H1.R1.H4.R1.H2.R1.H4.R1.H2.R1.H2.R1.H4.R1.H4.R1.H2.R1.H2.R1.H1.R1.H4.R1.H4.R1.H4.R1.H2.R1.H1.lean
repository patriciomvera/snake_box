import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s36789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358995) (lf 1099008061853302892) (lf 57349)) (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 1153055657374515316) (lf 8191210140077751713934)) (node (lf 1679437) (lf 1008916278163537948) (lf 1679437) (lf 1679437)) (node (lf 7315693637) (lf 882780298318929928) (lf 7315693637) (lf 7315693637))) (node (node (lf 13356032135) (lf 3375425) (lf 7674485122781442850828) (lf 13356032135)) (node (lf 61026049810471) (lf 116561655652436) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 7896125284738862252062) (lf 64327135158341) (lf 64327135158341)) (node (lf 15906676941) (lf 1071941932995690510) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 3162467) (lf 828752501322055700) (lf 12013707411)) (node (lf 12416639157) (lf 711652307095502872) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1008918473160097836) (lf 14564384981) (lf 14564384981)) (node (lf 69826975260759) (lf 1130531060825522212) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7895918115861830975622) (lf 954846689523949592) (lf 8781587017975575740452) (lf 7895918115861830975622)) (node (lf 680003) (lf 9371900836136794882072) (lf 680003) (lf 680003)) (node (lf 794719) (lf 963880283634581558) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 1130534361507938372) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1204363) (lf 3522845) (lf 7674476113383164837896) (lf 1204363)) (node (lf 1400995) (lf 139648916504616) (lf 8781695128555888640080) (lf 1400995)) (node (lf 130305886871693) (lf 9371954881531346681884) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944167) (lf 1130534357481406472) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3293511) (lf 1153022669072891916) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 963882483530252364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 13422149672) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958121) (lf 1130511268542185492) (lf 1958121) (lf 1958121))) (node (node (lf 86321931657363) (lf 3277173) (lf 828752501456273430) (lf 86321931657363)) (node (lf 1548467) (lf 1134990677302902808) (lf 1548467) (lf 1548467)) (node (lf 8265118743802991411352) (lf 1008905279020367918) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114783927) (lf 1130512369261789222) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573011789929414664) (lf 85766403620892) (lf 9445795905419894161444) (lf 10330573011789929414664)) (node (lf 125908377215173) (lf 8264852999531353325596) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 9372080996614564446262) (lf 1843297) (lf 1843297)) (node (lf 140204310388959) (lf 1130534361642156102) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 7969732104954111623176) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 139646432993324) (lf 9076861061328427384936) (lf 88859811084653856798556166)) (node (lf 6376005647) (lf 963857187447603230) (lf 6376005647) (lf 6376005647)) (node (lf 16040911015) (lf 936833944040112140) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 3342673) (lf 828752500919402510) (lf 13758472331)) (node (lf 134702591025301) (lf 1008923975214694486) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1008918473160097832) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 1153059503249293332) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 9076861016248450646038) (lf 6641530511650192507012)) (node (lf 1024061) (lf 954846689523777560) (lf 1024061) (lf 1024061)) (node (lf 2056415) (lf 1135019264605519918) (lf 2056415) (lf 2056415)) (node (lf 17249001657) (lf 1153059504457252902) (lf 17249001657) (lf 17249001657))) (node (node (lf 972878684850651272) (lf 1008892084880695324) (lf 8781587019075087368230) (lf 972878684850651272)) (node (lf 8486466154191170060422) (lf 954848888547016732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564909264) (lf 8265105227498765598796) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105599) (lf 1071971070926241872) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 8707800026287440527368) (lf 4764803079)) (node (lf 3154485291) (lf 963869282075697204) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 7896017198347805163550) (lf 15101206733) (lf 15101206733)) (node (lf 109412288176133265261412394) (lf 698139315632504846) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14026924173) (lf 3227993) (lf 1062950676659535886) (lf 14026924173)) (node (lf 11437512780695877238806) (lf 1144052852273938499) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 139646432821292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549875) (lf 747687700647411739) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517546408279848181766) (lf 89620398538776) (lf 1107986674409717796) (lf 84023517546408279848181766)) (node (lf 4228309039) (lf 9297978751853001097240) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1008916279774150708) (lf 8389369933) (lf 8389369933)) (node (lf 1153056760913395896) (lf 138005085356148) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 846763051944411276) (lf 109964250300446) (lf 1153029269095448644) (lf 846763051944411276)) (node (lf 119310502109321) (lf 7527082315773431414812) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990887) (lf 138005084799003) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1130538760896692312) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3326229) (lf 1108015258960576620) (lf 548871)) (node (lf 794655) (lf 10939121704) (lf 9445669822222513602628) (lf 794655)) (node (lf 51132727140421) (lf 7896125283639350624284) (lf 51132727140421) (lf 51132727140421)) (node (lf 6778560549) (lf 891797947497889800) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061028098481635332) (lf 3506497) (lf 828752500785184780) (lf 9740061028098481635332)) (node (lf 11142328850567594852390) (lf 123158725419104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610133) (lf 7896161313535881281566) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 1130538755930636302) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 8560027921910960783380) (lf 7748434236364146507923)) (node (lf 499763) (lf 7526983234382605828120) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 1008922871206674476) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975031351) (lf 1071946878649925659) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 1008889885857701912) (lf 8560262117887677497380) (lf 7896026205551422750854)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 7896125297933001785398) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131196) (lf 1107993270875504708) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8559928836122088685576) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 13423108140) (lf 9445795929609149972560) (lf 88255274378863047984037892)) (node (lf 121509793800333) (lf 819741997224230942) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986864231) (lf 1130538755527983112) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3440973) (lf 8781587004781436207116) (lf 11476787339)) (node (lf 64324987412501) (lf 1135019264605519939) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 1008905279020367912) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248919785) (lf 972862741596012564) (lf 17248919785) (lf 17248919785))) (node (node (lf 117108525670547) (lf 3277175) (lf 9002749780780306956310) (lf 117108525670547)) (node (lf 1564851) (lf 819738698689380376) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 918834384642424878) (lf 778267) (lf 778267)) (node (lf 140204310421719) (lf 1130522264866586662) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094462601) (lf 819744752848519196) (lf 9445840941416167948324) (lf 101715094462601)) (node (lf 8412670172896167502018) (lf 810733698323644444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321745) (lf 1144026468960944204) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099733975230) (lf 1153030364848504859) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 9445471630853560107016) (lf 13221568645)) (node (lf 100066766635142) (lf 116553870237742) (lf 9076897092324469669996) (lf 100066766635142)) (node (lf 7449698319) (lf 819741997224280094) (lf 7449698319) (lf 7449698319)) (node (lf 1908841) (lf 1044920335097200652) (lf 1908841) (lf 1908841))) (node (node (lf 13758603405) (lf 3424597) (lf 7969732108252646506510) (lf 13758603405)) (node (lf 9002857885867424759956) (lf 1135024762163740739) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 1008922871206674472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 882790749182656534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 7969741127546529169444) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 1143997876691910680) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 1135023662652096558) (lf 1728667) (lf 1728667)) (node (lf 17248985321) (lf 108864000450630) (lf 17248985321) (lf 17248985321))) (node (node (lf 221203) (lf 1134996726765027356) (lf 8781623047872106397734) (lf 221203)) (node (lf 128106595147973) (lf 1144000075715149852) (lf 128106595147973) (lf 128106595147973)) (node (lf 827427) (lf 9372081008709192351820) (lf 827427) (lf 827427)) (node (lf 17249050849) (lf 1153035864219058256) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 8781623031379431981064) (lf 2617434119)) (node (lf 128654337392778) (lf 1144013269854871604) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712329) (lf 7527091324072197799966) (lf 1712329) (lf 1712329)) (node (lf 16040943819) (lf 138001058480142) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155209) (lf 3391835) (lf 9445624756539425865742) (lf 1155209)) (node (lf 101717107859607) (lf 702645107706527768) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 963869282075574316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 101166075904027) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421443301511) (lf 89620398587928) (lf 7969876235535350530084) (lf 87421443301511)) (node (lf 8523341871) (lf 963880281621315608) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 8265060178308352278580) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 891820483057057819) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 954852741804097566) (lf 1044949475108126800) (lf 8117414155484147122316)) (node (lf 128107132035209) (lf 9297969746852769595420) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925315) (lf 1130480481410842632) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1130533264412213352) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 1130538762373087342) (lf 1138821)) (node (lf 794649) (lf 13423370280) (lf 8707800060372300988486) (lf 794649)) (node (lf 59928551661581) (lf 7896161312436369653788) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443613413) (lf 1130517864806744072) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3195205) (lf 8781388846397831544844) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 138551888470140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762089264516544363790356) (lf 8265105202209998159902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449927727) (lf 738671705165357076) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004497941) (lf 3309929) (lf 8560036929110215540756) (lf 29139004497941)) (node (lf 516123) (lf 9297870665461944008728) (lf 516123) (lf 516123)) (node (lf 123709622493385) (lf 1135030259721961516) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798732086116386258998) (lf 1107975676205760539) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 48929945346069) (lf 1135014318682636312) (lf 9445705833427346587684) (lf 48929945346069)) (node (lf 11953940565911115702338) (lf 711654505984540700) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8523603999) (lf 8265096208204882935862) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 1153059506470518852) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 828743704423596040) (lf 1409359877)) (node (lf 125356406513826) (lf 117653515894819) (lf 8781695132953935151192) (lf 125356406513826)) (node (lf 8707800064226900869260) (lf 1008893184392364062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798631) (lf 698139315498287116) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 3359055) (lf 9445777877827245113356) (lf 42333143932939)) (node (lf 11363716799950764785684) (lf 963886874261880867) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002018649834406036) (lf 112163608428584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941713) (lf 1062934734143586324) (lf 1941713) (lf 1941713))) (node (node (lf 117108525703317) (lf 3187075) (lf 7969741119849947774998) (lf 117108525703317)) (node (lf 1466539) (lf 963853888912719896) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1135007169977434158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 1130533259983028262) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280490633) (lf 109964250284060) (lf 1062950678270148646) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 963856087935942684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8657838161) (lf 1008923977697722454) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 972891879123910736) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 8781397851398063046664) (lf 11074183301)) (node (lf 1035927981061849222) (lf 123151745310766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322848423588385046542) (lf 963857187447619614) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1621353597059760168) (lf 1130534357749841932) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2080497675) (lf 3359063) (lf 9002749776382260445198) (lf 2080497675)) (node (lf 1499191) (lf 1144031966183538774) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1144037459110920232) (lf 119311441748119) (lf 119311441748119)) (node (lf 64329148440629) (lf 1130522263792844822) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47830836387863) (lf 3178881) (lf 9445480653445977653284) (lf 47830836387863)) (node (lf 16980091061) (lf 7822230218754297856024) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1144031961552699438) (lf 1810525) (lf 1810525)) (node (lf 16443580601) (lf 138003206307928) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269899) (lf 89620801191966) (lf 8781695105466144456742) (lf 1269899)) (node (lf 114912455614601) (lf 918820090991198236) (lf 114912455614601) (lf 114912455614601)) (node (lf 942187) (lf 9371954912317672259668) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1062968269717995608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 8781695088973470040072) (lf 10134560903)) (node (lf 59926403915789) (lf 954863187500105782) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 9371765731446508404766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68726792478797) (lf 1130512367651176462) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114358739894408) (lf 3539291) (lf 8707908115977032499214) (lf 114358739894408)) (node (lf 135801968320663) (lf 900805697581842456) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 918834384642424876) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 891802890870751259) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879239) (lf 819738699561877528) (lf 8560181053094384680996) (lf 118207768879239)) (node (lf 17114325151) (lf 7822338305145354944536) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 9371900851529957670964) (lf 16980353237) (lf 16980353237)) (node (lf 1007723) (lf 1130517868833275972) (lf 1007723) (lf 1007723))) (node (node (lf 34636696838159) (lf 963859941058854942) (lf 1153040264211726424) (lf 34636696838159)) (node (lf 8560226109437932765320) (lf 7822239228152575868956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1597603) (lf 1130484879457419272) (lf 1597603) (lf 1597603)) (node (lf 3260681) (lf 1130537662458789992) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1153055653616320539) (lf 1138823)) (node (lf 352291) (lf 116561319460904) (lf 9445804931310846591046) (lf 352291)) (node (lf 100344827939107644646129676) (lf 8265105201110486532124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443547813) (lf 1044920334828765192) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 3342661) (lf 7674593209172499939340) (lf 110511187370117)) (node (lf 12148170899) (lf 954875276826345539) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 9371954882630858309662) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654017663206) (lf 1130494775867523092) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801187861) (lf 3244397) (lf 8781623037976501747732) (lf 46732801187861)) (node (lf 352283) (lf 918817891967893528) (lf 352283) (lf 352283)) (node (lf 14564368537) (lf 109963242799150) (lf 14564368537) (lf 14564368537)) (node (lf 16577880279) (lf 101166211096614) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 711654507528044572) (lf 9445777891021384646692) (lf 1677893641)) (node (lf 97926681115943859833552900) (lf 900806797361922076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587351) (lf 9298122883533751631926) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634747966) (lf 1044943975603830854) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 9002677715489687502856) (lf 2483134469)) (node (lf 1368103) (lf 123151745310764) (lf 9003083083436616695896) (lf 1368103)) (node (lf 7449747531) (lf 819741997224263710) (lf 7449747531) (lf 7449747531)) (node (lf 15638257863) (lf 138001058463756) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3490127) (lf 6051198666989325418510) (lf 9887797112474035109892)) (node (lf 134702322573461) (lf 1008922871206674499) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 138551887888424) (lf 1761367) (lf 1761367)) (node (lf 2105553) (lf 1098963531162615828) (lf 2105553) (lf 2105553))) (node (node (lf 99516339626117) (lf 3416479) (lf 1071957876451164182) (lf 99516339626117)) (node (lf 1548349) (lf 810731499300438040) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 138551887888430) (lf 2056413) (lf 2056413)) (node (lf 16577896665) (lf 1130537658029604902) (lf 16577896665) (lf 16577896665))) (node (node (lf 972861642219094152) (lf 954848888547205148) (lf 1153022670817722406) (lf 972861642219094152)) (node (lf 118210990497927) (lf 810733698323677212) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191888) (lf 7896161338824648720460) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1729453183866994784) (lf 1044949473161969744) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 1105927) (lf 3522863) (lf 1044936277747367944) (lf 1105927)) (node (lf 57727112224777) (lf 139648916504622) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223437) (lf 6715425577628246376478) (lf 6510223437) (lf 6510223437)) (node (lf 15638257865) (lf 1130538755796418572) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 3490135) (lf 8560036925811680657422) (lf 10671480967)) (node (lf 65424633159703) (lf 1144037461594194016) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 112155286683692) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798452) (lf 1098963531296833558) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47832447049751) (lf 878287699444989976) (lf 1044936279626416164) (lf 47832447049751)) (node (lf 516151) (lf 9371756720948718764056) (lf 516151) (lf 516151)) (node (lf 6510321693) (lf 7527091336166825705524) (lf 6510321693) (lf 6510321693)) (node (lf 17248755897) (lf 129754721378412) (lf 17248755897) (lf 17248755897))) (node (node (lf 51129237020685) (lf 89620801241118) (lf 9076861025044543668262) (lf 51129237020685)) (node (lf 119311039013061) (lf 1134992876326207516) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990885) (lf 9372081014206750490710) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 1130534362850115672) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 9076861008551869251592) (lf 11208351879)) (node (lf 11068532857727317475340) (lf 1008913531129298998) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16309215443) (lf 1008916278297755678) (lf 16309215443) (lf 16309215443)) (node (lf 13429788191944845590604) (lf 1044920335231418382) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570207763) (lf 3440993) (lf 9445795893325266255886) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 8264843990133075312664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549287205854937112) (lf 1144014369366392876) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 139104664461493) (lf 936838892849070116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 918823944382414872) (lf 9445624768634053771300) (lf 100615985488007)) (node (lf 175930450886716) (lf 9371864807339775852568) (lf 175930450886716) (lf 175930450886716)) (node (lf 16980353181) (lf 9298167918430513791028) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1044942876092203076) (lf 2056427) (lf 2056427))) (node (node (lf 855771350710796430) (lf 1008893184392585246) (lf 1108015263054217324) (lf 855771350710796430)) (node (lf 630859) (lf 9371765730346996776988) (lf 630859) (lf 630859)) (node (lf 7852597349) (lf 747682759421771784) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1153059508886437992) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1130537662727225452) (lf 155653)) (node (lf 2080612377) (lf 1144001175226966046) (lf 7969885260326791331908) (lf 2080612377)) (node (lf 44535388921925) (lf 1135017067730141212) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693605) (lf 882790748243132424) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 3408193) (lf 9445372553860781031436) (lf 1122313)) (node (lf 34637770711055) (lf 116561655914580) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734814781461) (lf 8265060166213724373022) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980484301) (lf 1130534357884059662) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 3195235) (lf 7305649324896429572116) (lf 14161191059)) (node (lf 12416639129) (lf 6641539518842936737816) (lf 12416639129) (lf 12416639129)) (node (lf 119311441764505) (lf 1135019264605519916) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975260727) (lf 1062939679260966939) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7896026205551489900690) (lf 963853888912908312) (lf 9002947946860493013028) (lf 7896026205551489900690)) (node (lf 1614019) (lf 8265105198911463276568) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 1008916279908368438) (lf 8523620447) (lf 8523620447)) (node (lf 114852675792889672121417788) (lf 1098986071620747332) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3359007) (lf 6051171642093026263048) (lf 1335435)) (node (lf 1466531) (lf 10939121708) (lf 9445777915210640457808) (lf 1466531)) (node (lf 130306155323589) (lf 9372080982320913285148) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986815079) (lf 1098963530357309448) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3342663) (lf 7969876222341210996748) (lf 9597722763)) (node (lf 1482805) (lf 1008918477656555596) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 123151745138728) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248936145) (lf 1130512368053829652) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516071190675) (lf 3309941) (lf 7305649325995941199894) (lf 99516071190675)) (node (lf 1548459) (lf 1143997876691861528) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1135006070465789998) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 936839992360697894) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 89620667023388) (lf 9076870031144286797860) (lf 84122774184073)) (node (lf 117111478853765) (lf 9297870667660967264284) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338137) (lf 954875284611039308) (lf 6510338137) (lf 6510338137)) (node (lf 140204310257855) (lf 1130537660177088582) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 8707601867903835865096) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 98966985670702) (lf 9445795942803289505896) (lf 88859811120682653817520134)) (node (lf 7449747471) (lf 1008893184392396830) (lf 7449747471) (lf 7449747471)) (node (lf 16577781959) (lf 1130517865075179532) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 3162451) (lf 7231862345302922264590) (lf 112710479093899)) (node (lf 134702322458773) (lf 1008923970718318659) (lf 134702322458773) (lf 134702322458773)) (node (lf 65427317907527) (lf 1135019264605519912) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443662515) (lf 738675561106538518) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 828753601907441700) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 963853888912736280) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1144026463994478638) (lf 1826971) (lf 1826971)) (node (lf 16577798361) (lf 107764488560708) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 9445669805729839185958) (lf 1269787)) (node (lf 1035945575395639430) (lf 963856087935975452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214430691536) (lf 9298122895628379537484) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 17249067233) (lf 1130534362313244752) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 9445669789237164769288) (lf 1543626759)) (node (lf 3020251147) (lf 1008905283517022260) (lf 3020251147) (lf 3020251147)) (node (lf 15101206733) (lf 8264952079822667284510) (lf 15101206733) (lf 15101206733)) (node (lf 16040960235) (lf 738675560569667598) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171593) (lf 3277145) (lf 1153022669207109646) (lf 1171593)) (node (lf 11437512784544503480342) (lf 1144052856904466556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 109963242799148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662549) (lf 747687708499165220) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301523) (lf 89620398571544) (lf 1153022670683504676) (lf 87421443301523)) (node (lf 4228309023) (lf 9371765728147973521432) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1144024268595511348) (lf 6241755165) (lf 6241755165)) (node (lf 1108019664322756792) (lf 138005219573878) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990878240020267148) (lf 918823944785068062) (lf 936857586492899398) (lf 990878240020267148)) (node (lf 128106595131529) (lf 7822230220953321111580) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892547) (lf 138005219033115) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 1153040262265569368) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3162391) (lf 1130538762238869612) (lf 155659)) (node (lf 237593) (lf 98966985670696) (lf 8707836088069808390212) (lf 237593)) (node (lf 59928820162629) (lf 8265060165114212745244) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 1130512367248523272) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188972293469052934) (lf 3522881) (lf 7305649320498383061004) (lf 1188972293469052934)) (node (lf 11142328842320922066958) (lf 123158724870211) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51132995510293) (lf 8265096195010743402526) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735147) (lf 1153059502846640142) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 3211625) (lf 8781388850795878055956) (lf 1220629)) (node (lf 499755) (lf 7822131139562495524888) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 1144030862041055276) (lf 14564384969) (lf 14564384969)) (node (lf 65427854778423) (lf 1071946881670430756) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 8707836070477622345764) (lf 1253401)) (node (lf 1613893) (lf 9371954879332323426328) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 8265060179407863906358) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345000124) (lf 1130538759554515012) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 8707502788712033533960) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 112161125400620) (lf 9445804936808404729936) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 109961766305822) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927751) (lf 1153006725885853704) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3457357) (lf 9445669791436188024844) (lf 13624270987)) (node (lf 64324987297813) (lf 1135019269370642508) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1144013269854748712) (lf 134704470204565) (lf 134704470204565)) (node (lf 15906709713) (lf 1130522263658627092) (lf 15906709713) (lf 15906709713))) (node (node (lf 117110136283283) (lf 3309943) (lf 9445471638550141501462) (lf 117110136283283)) (node (lf 1564843) (lf 109961363685400) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 954863182198259758) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 1044926383417786406) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119307280507017) (lf 819740898585133084) (lf 882806693175001126) (lf 119307280507017)) (node (lf 7822338331541218279556) (lf 109961632088092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 70925010280529) (lf 963886881912307796) (lf 70925010280529) (lf 70925010280529)) (node (lf 9445881521099197104318) (lf 1153030366660919366) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 828753600028393480) (lf 10000375941)) (node (lf 126456052375714) (lf 117660831105070) (lf 9445831973799331790956) (lf 126456052375714)) (node (lf 6375923727) (lf 109961766354974) (lf 6375923727) (lf 6375923727)) (node (lf 197919140266084) (lf 1130531059214909452) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112710479093893) (lf 3473749) (lf 8560027918612425900046) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 1144031961552699427) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1144030862041055272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 882787998591647766) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 3473791) (lf 8707610890496253411364) (lf 7822230220957885309060)) (node (lf 8389107757) (lf 6715425574329711493144) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1144030862041055278) (lf 2056395) (lf 2056395)) (node (lf 17248985305) (lf 138001998348358) (lf 17248985305) (lf 17248985305))) (node (node (lf 1286299) (lf 1134992876326379548) (lf 9002983976757023670310) (lf 1286299)) (node (lf 110514274869385) (lf 810733698323693596) (lf 110514274869385) (lf 110514274869385)) (node (lf 942183) (lf 8265105231896812109908) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 1153059507275825232) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 9002983960264349253640) (lf 4764917767)) (node (lf 24741897609229) (lf 109964250497078) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843409) (lf 7822239229252087496734) (lf 1843409) (lf 1843409)) (node (lf 16040943787) (lf 882790748645785614) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026907785) (lf 3440987) (lf 8707800029585975410702) (lf 14026907785)) (node (lf 135802102669479) (lf 702645107840745496) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1008905279020367916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 101166076878884) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985504407) (lf 83567380381720) (lf 8781532974780047196196) (lf 100615985504407)) (node (lf 8523341855) (lf 1008916277895102488) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 9298077846437966217268) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 891820486613844036) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 954849988058832926) (lf 1062963873617641552) (lf 1302559)) (node (lf 128107668906121) (lf 9371756723147742019612) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925283) (lf 698136016694919176) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1071984265065775208) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1153052356893474926) (lf 1204357)) (node (lf 1297089471254331416) (lf 112161125400616) (lf 8781623065464292442182) (lf 1297089471254331416)) (node (lf 100344827939109294114947140) (lf 8265096193911231774748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676933) (lf 972852292208517128) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 3227973) (lf 9002749775282748817420) (lf 110511187370119)) (node (lf 1466419) (lf 139651399835774) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9298122870339612098590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735087) (lf 738675560972320788) (lf 8523735087) (lf 8523735087))) (node (node (lf 46731190542357) (lf 3342697) (lf 972878684514615316) (lf 46731190542357)) (node (lf 417835) (lf 9371657641756916432920) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 1144037459110920236) (lf 15101272277) (lf 15101272277)) (node (lf 13798700558169410289718) (lf 1130538757407031332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677910025) (lf 1144003925751349272) (lf 8707908128071660404772) (lf 1677910025)) (node (lf 11953868503918561476612) (lf 711654506118758428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321431) (lf 9298113876334496874550) (lf 15101321431) (lf 15101321431)) (node (lf 70927023792239) (lf 936857584546742342) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 7231790284410349322248) (lf 2483101701)) (node (lf 125355399856260) (lf 117658683621420) (lf 8781713147352444665944) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 1134993975837786142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 6912794663) (lf 1130484879725854732) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217674763) (lf 3408207) (lf 8781713105571002810380) (lf 42334217674763)) (node (lf 11363716799950764670996) (lf 963886874261880899) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9002984002601856041108) (lf 116561655005224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248886993) (lf 1130533258775068692) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516071190661) (lf 3219847) (lf 8707610882799672016918) (lf 99516071190661)) (node (lf 1466523) (lf 1008889885857513496) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1144014369366392878) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 1071947981182058534) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119309428007061) (lf 918823944650850332) (lf 1071957877524906022) (lf 119309428007061)) (node (lf 1630279) (lf 1008892084880736284) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095537232) (lf 1135030264822464608) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658083965) (lf 972891876976427088) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 9002758780282980319240) (lf 13221666949)) (node (lf 22542605918217) (lf 123158389325870) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879407054862) (lf 1008893184392413214) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 197919140266024) (lf 1098963530625744908) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 3154370575) (lf 3408215) (lf 9076536752677232869390) (lf 3154370575)) (node (lf 65424633258023) (lf 1135030262339436640) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1144052852273938472) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329300533) (lf 1044920335768289302) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447000599) (lf 3211649) (lf 882806693040783396) (lf 47832447000599)) (node (lf 16980091037) (lf 7896017195049270280216) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 1135030259721961518) (lf 6510321749) (lf 6510321749)) (node (lf 16443449529) (lf 127555698122856) (lf 16443449529) (lf 16443449529))) (node (node (lf 1286173) (lf 89620801224734) (lf 9003056034351061729318) (lf 1286173)) (node (lf 128107668906183) (lf 954848888547033116) (lf 128107668906183) (lf 128107668906183)) (node (lf 106994141370981130044981282) (lf 9372081013107238862932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1130533263338471512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 9003056017858387312648) (lf 11208302727)) (node (lf 59927477723149) (lf 954863182198366262) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 918844285750181918) (lf 14430150867) (lf 14430150867)) (node (lf 59930564993069) (lf 936833944174329870) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1204243) (lf 3318163) (lf 9445777878926756741134) (lf 1204243)) (node (lf 7010591510958326464662) (lf 7526974227183351070744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 954863182198259756) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 891802896575283236) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 109962102767640) (lf 8707755005684329529380) (lf 118209782161559)) (node (lf 139650796011678) (lf 7896125281440327368728) (lf 139650796011678) (lf 139650796011678)) (node (lf 14832803997) (lf 8265105214304626065460) (lf 14832803997) (lf 14832803997)) (node (lf 2072827) (lf 972885277557686299) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 963857187447791646) (lf 1062977067757174888) (lf 86441664369572064459407374)) (node (lf 8560262138234951729288) (lf 7896026204447548293148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 698140414741495816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1108013062084804712) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1153059509691744372) (lf 1204359)) (node (lf 417827) (lf 117660831105064) (lf 8707836094666878156880) (lf 417827)) (node (lf 114912724082885) (lf 9298122869240100470812) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 1130531058946473992) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490135177) (lf 3162439) (lf 9002758782482003574796) (lf 13490135177)) (node (lf 16308936883) (lf 954875284275494988) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 9372080983420424912926) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960233) (lf 101165002088468) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 9003074038853966594068) (lf 83418980732527781374738436)) (node (lf 1007659) (lf 954846689523728408) (lf 1007659) (lf 1007659)) (node (lf 15101272265) (lf 918833285130780718) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 138001058676774) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972893717) (lf 878288799225069596) (lf 8781713118765142343716) (lf 5972893717)) (node (lf 117111747322053) (lf 7526983236581629083676) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 9371909859828724056118) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634616894) (lf 1130531063107223622) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 828744803935240200) (lf 4630618117)) (node (lf 30239724216359) (lf 123158389325868) (lf 9445804941206451241048) (lf 30239724216359)) (node (lf 5436432399) (lf 109961766338590) (lf 5436432399) (lf 5436432399)) (node (lf 15638257831) (lf 882790748511567884) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 3539279) (lf 6051207674188580175886) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 1008922877850550356) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 139651399532584) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153052362330144976) (lf 1130537656821645332) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117108525670533) (lf 3441021) (lf 1153022669743980566) (lf 117108525670533)) (node (lf 499765) (lf 819738698689396760) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 954875276826345518) (lf 1810587) (lf 1810587)) (node (lf 16577896633) (lf 1130538757541249062) (lf 16577896633) (lf 16577896633))) (node (node (lf 972878684850667668) (lf 963856087935901724) (lf 8707755006783841157158) (lf 972878684850667668)) (node (lf 1035945575462789314) (lf 819740897712635932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 8265096220299510841420) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17249067261) (lf 1130531063778312272) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1062950676256882696) (lf 1006706695)) (node (lf 1333088032240467976) (lf 139646432993326) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 184724396580940) (lf 900818892124225566) (lf 184724396580940) (lf 184724396580940)) (node (lf 1908965) (lf 1153006726154289164) (lf 1908965) (lf 1908965))) (node (node (lf 86871016292486) (lf 3539287) (lf 8707610878401625505806) (lf 86871016292486)) (node (lf 11437260579116744491030) (lf 1144037459110920259) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 116553870065708) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781667380) (lf 1107970730551590934) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84022336846697872777953286) (lf 734173610880778264) (lf 1062950678135930916) (lf 84022336846697872777953286)) (node (lf 516143) (lf 900819991233216536) (lf 516143) (lf 516143)) (node (lf 6241820749) (lf 8264961099116549947444) (lf 6241820749) (lf 6241820749)) (node (lf 15638143161) (lf 138004548485228) (lf 15638143161) (lf 15638143161))) (node (node (lf 85837127663780156267462668) (lf 810737553727979550) (lf 9445795906519405789222) (lf 85837127663780156267462668)) (node (lf 128107132035269) (lf 1144000075715166236) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876163) (lf 9372081019704308629600) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 1098997066737025112) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 9445795890026731372552) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 1135007172595253302) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 1135017067864358942) (lf 14430134419) (lf 14430134419)) (node (lf 16980484331) (lf 1130531059349127182) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570224147) (lf 3490145) (lf 9445804900524521013262) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 9297861658262689251352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977304) (lf 112163608428588) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139104664330421) (lf 1130517866685792292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 918817891968114712) (lf 7969930278730879074340) (lf 118208171532423)) (node (lf 565315) (lf 7896161310237346398232) (lf 565315) (lf 565315)) (node (lf 9298167940976408625308) (lf 9371954894725486215220) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 1130531062973005892) (lf 2072701) (lf 2072701))) (node (node (lf 999886538786652302) (lf 1008913529518686238) (lf 1153051259328004204) (lf 999886538786652302)) (node (lf 15772262603) (lf 918844285615964188) (lf 15772262603) (lf 15772262603)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181)) (node (lf 3260685) (lf 1071986464089030764) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 1108015258624950299) (lf 286725)) (node (lf 253981) (lf 1144021518340046878) (lf 9445624786226239815748) (lf 253981)) (node (lf 59928820162635) (lf 1144024266984898588) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852564549) (lf 1130511267736879112) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188963496369373188) (lf 3440961) (lf 828743704692031500) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 117661167280214) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 9298077834343338311710) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 1098963530759962638) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 3309923) (lf 7674584206371291693076) (lf 12013723795)) (node (lf 12416622745) (lf 6715326495137909162008) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 1144026463994478636) (lf 123709622509769) (lf 123709622509769)) (node (lf 65428660084791) (lf 1062939682415673380) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026202252887867526) (lf 963877532842246168) (lf 9076734923155465437220) (lf 7896026202252887867526)) (node (lf 1630403) (lf 9298122867041077215256) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 1144024268729729078) (lf 6510338079) (lf 6510338079)) (node (lf 114852565098911132447113276) (lf 1130537660042870852) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3408159) (lf 6124958618387998687240) (lf 1597579)) (node (lf 1351717) (lf 4496670764) (lf 8781713142954398154832) (lf 1351717)) (node (lf 114912724033677) (lf 86864505929758) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047274567) (lf 1130537656016338952) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3375437) (lf 9445624755439914237964) (lf 11476770955)) (node (lf 29140480991253) (lf 1008918473160097859) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 109963242799144) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105583) (lf 936833944576983060) (lf 2105583) (lf 2105583))) (node (node (lf 117108257235091) (lf 3162487) (lf 7674584207470803320854) (lf 117108257235091)) (node (lf 1548443) (lf 83565971079192) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1144013269854748718) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 1130517866820010022) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 85766403637276) (lf 9445804912619148918820) (lf 101715094462613)) (node (lf 125908377247941) (lf 9371657643955939688476) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338129) (lf 1008918480139583564) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106334) (lf 1107994367903711259) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 8781388844198808289288) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 112161125400622) (lf 9076870070726705397868) (lf 88859811120685952352403462)) (node (lf 7449698375) (lf 1134993975837818910) (lf 7449698375) (lf 7449698375)) (node (lf 16577781927) (lf 972862741059141644) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 3375445) (lf 7305649321597894688782) (lf 10537246853)) (node (lf 6936804533563976614036) (lf 1008923977362178134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1144026463994478632) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1130493676490096662) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 7305658340891777351716) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 1008889885857529880) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 963886874261880878) (lf 1728715) (lf 1728715)) (node (lf 16577798329) (lf 138001864130628) (lf 16577798329) (lf 16577798329))) (node (node (lf 237595) (lf 1008892084880957468) (lf 8560262118987189125158) (lf 237595)) (node (lf 114912455614661) (lf 1008892084880769052) (lf 114912455614661) (lf 114912455614661)) (node (lf 942181) (lf 9298167931624653324364) (lf 942181) (lf 942181)) (node (lf 17249067233) (lf 1130537660848177232) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 8560262102494514708488) (lf 2617368583)) (node (lf 7181017131) (lf 1008905279020490804) (lf 7181017131) (lf 7181017131)) (node (lf 1712333) (lf 9297969747952281223198) (lf 1712333) (lf 1712333)) (node (lf 15906726091) (lf 1130494775464869902) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026924169) (lf 3342681) (lf 7969885230639977381902) (lf 14026924169)) (node (lf 105015777091751) (lf 5829873772398985314328) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 918833285130780716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662517) (lf 747687706351681572) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 83567380365336) (lf 7305793448880598712356) (lf 100615582834835)) (node (lf 8523341879) (lf 918844285347528728) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 7822338320538517733428) (lf 8389369885) (lf 8389369885)) (node (lf 1153056760108089528) (lf 140749837656192) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 990895282651873428) (lf 918821190502998046) (lf 1062958376059502662) (lf 990895282651873428)) (node (lf 128107668971721) (lf 7896017197248293535772) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892515) (lf 140754333728795) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 1153059507812696152) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 1153059509154873452) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 13423108136) (lf 8781623064364780814404) (lf 6509797401)) (node (lf 44535388872717) (lf 9298077833243826683932) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 936823494652682248) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188972293469052932) (lf 3547567) (lf 7674584201973245181964) (lf 1188972293469052932)) (node (lf 11142328850567594852366) (lf 123158725681248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 9298113863140357341214) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324271) (lf 698140415546802196) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29138736029715) (lf 3228009) (lf 828753600833699860) (lf 29138736029715)) (node (lf 516147) (lf 7895918115857467949080) (lf 516147) (lf 516147)) (node (lf 119311441666201) (lf 1008923970718318636) (lf 119311441666201) (lf 119311441666201)) (node (lf 13798732086116386390102) (lf 1130534359360454692) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1677910037) (lf 1134996726496591896) (lf 8781623046772594769956) (lf 1677910037)) (node (lf 55531042086981) (lf 9372080980121890029592) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 9298077847537477845046) (lf 1040479) (lf 1040479)) (node (lf 9445872513899808129212) (lf 1153029265336860699) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3244321) (lf 6051198663690790535176) (lf 1089541)) (node (lf 125906229436549) (lf 112155286855724) (lf 9445831958406169002064) (lf 125906229436549)) (node (lf 8707854109071898132676) (lf 918821190502776862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927719) (lf 1153059502443986952) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 8707836057283482812428) (lf 7453250302387237781643)) (node (lf 11363464594523139899412) (lf 1144026466477916236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002018649834406084) (lf 109963377033256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941737) (lf 1044920335634071572) (lf 1941737) (lf 1941737))) (node (node (lf 86321931657349) (lf 3342711) (lf 828753600967917590) (lf 86321931657349)) (node (lf 1564827) (lf 918817891967926296) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 963870381587218478) (lf 679963) (lf 679963)) (node (lf 140204310323415) (lf 1130531060959739942) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119309428007063) (lf 109962102800412) (lf 936849888703545382) (lf 119309428007063)) (node (lf 8412634141899923931268) (lf 918820090991149084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 1008922878186094676) (lf 6510288977) (lf 6510288977)) (node (lf 9408965512754617893054) (lf 1153059506604736582) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 7969741112153366380552) (lf 11074117765)) (node (lf 126455045701766) (lf 123151745138723) (lf 9445840980998586548332) (lf 126455045701766)) (node (lf 7449665551) (lf 918821190502826014) (lf 7449665551) (lf 7449665551)) (node (lf 1621353597059760168) (lf 1062934733606715404) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 918820095354028164) (lf 3490133) (lf 8707601871202370748430) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 1144031964036055126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 1008923970718318632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329415253) (lf 1130511268676403222) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 3506559) (lf 8781397866791225835556) (lf 1237015)) (node (lf 8389107741) (lf 900818891721572376) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 1008923970718318638) (lf 1663131) (lf 1663131)) (node (lf 17248985273) (lf 114361558589520) (lf 17248985273) (lf 17248985273))) (node (node (lf 1302683) (lf 1144003926019784732) (lf 9445705834526858215462) (lf 1302683)) (node (lf 119311039013063) (lf 819740897712652316) (lf 119311039013063) (lf 119311039013063)) (node (lf 843843) (lf 9298122900026426048596) (lf 843843) (lf 843843)) (node (lf 2105569) (lf 1044953871208480856) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 9445705818034183798792) (lf 4765048839)) (node (lf 59926403964941) (lf 918834390481076278) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 8264961087021922041886) (lf 1728595) (lf 1728595)) (node (lf 9224444023324234301610) (lf 882783600545136654) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1712269) (lf 3473755) (lf 9445669792535699652622) (lf 1712269)) (node (lf 135802102669463) (lf 6641530511643681980440) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1135006070465789996) (lf 1777753) (lf 1777753)) (node (lf 16980549845) (lf 138001058660388) (lf 16980549845) (lf 16980549845))) (node (node (lf 118208171548823) (lf 810737553325326360) (lf 7674737337554715590692) (lf 118208171548823)) (node (lf 12819292319) (lf 1135017067461705752) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 9371864822732938641460) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 1130512371275055172) (lf 1040507) (lf 1040507))) (node (node (lf 2080563215) (lf 954870333990141982) (lf 1153035866165215312) (lf 2080563215)) (node (lf 8560262142083443769540) (lf 900819991501651996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 1130481580922486792) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1130534363923857512) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1153059509289091182) (lf 1335429)) (node (lf 303139) (lf 112163272884264) (lf 9445777909713082318918) (lf 303139)) (node (lf 100344237589254090412032012) (lf 9298113862040845713436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676901) (lf 972862740790706184) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 3260741) (lf 9445471633052583362572) (lf 10268778629)) (node (lf 3691421747) (lf 139651399532611) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 9371909846634584522782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718443) (lf 738671711003901972) (lf 17114718443) (lf 17114718443))) (node (node (lf 29138736029701) (lf 3391851) (lf 1062950677062189076) (lf 29138736029701)) (node (lf 417819) (lf 83565971046424) (lf 417819) (lf 417819)) (node (lf 14564368585) (lf 1144052852273938476) (lf 14564368585) (lf 14564368585)) (node (lf 13798732086115580952630) (lf 1153011673151266852) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 5972893719) (lf 1143997876692082712) (lf 8781695104366632828964) (lf 5972893719)) (node (lf 11953940561512599404548) (lf 6641539521041959993372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114603743) (lf 9371900852629469298742) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 1130517868967493702) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 7969660047360073564168) (lf 4630585349)) (node (lf 1026919682161262724) (lf 117653516083244) (lf 9076861052532334362712) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 86864505962526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927463) (lf 747682759690207244) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217674757) (lf 3440975) (lf 9076861010750892507148) (lf 42334217674757)) (node (lf 101716973740197) (lf 963886881576763476) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 117661166649384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105577) (lf 1071938082556829716) (lf 2105577) (lf 2105577))) (node (node (lf 117108257235077) (lf 3375485) (lf 936849887629803542) (lf 117108257235077)) (node (lf 2056371) (lf 1134990677302935576) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 112163608428590) (lf 1810643) (lf 1810643)) (node (lf 17249001717) (lf 1130534359494672422) (lf 17249001717) (lf 17249001717))) (node (node (lf 119309428007049) (lf 918820090991370268) (lf 1098979475289178150) (lf 119309428007049)) (node (lf 12027736550504384708614) (lf 1144000075715117084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179345) (lf 1144037464077221984) (lf 123710025179345) (lf 123710025179345)) (node (lf 8658083937) (lf 1130522267685158992) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 9445480638052814864392) (lf 13221798021)) (node (lf 57727112241189) (lf 138549404860462) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879004368910) (lf 1134993975837835294) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1908967) (lf 1130537656284774412) (lf 1908967) (lf 1908967))) (node (node (lf 9961448981879698046982) (lf 3424599) (lf 9445471634152094990350) (lf 9961448981879698046982)) (node (lf 65424633258007) (lf 1135030259721961539) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 98959536537644) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 1062934734277804054) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327059) (lf 734172511369134104) (lf 891813892295540772) (lf 30238650327059)) (node (lf 138551150149788) (lf 8264952076524132401176) (lf 138551150149788) (lf 138551150149788)) (node (lf 6510321741) (lf 1144037459110920238) (lf 6510321741) (lf 6510321741)) (node (lf 17248887001) (lf 138004280049768) (lf 17248887001) (lf 17248887001))) (node (node (lf 1946329101) (lf 86865915248670) (lf 9445777892120896274470) (lf 1946329101)) (node (lf 119310502125705) (lf 963856087935991836) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892581) (lf 9298167937122211463254) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1071975465952673819) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 9445777875628221857800) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 1008906383028650038) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16309199059) (lf 954873082769211422) (lf 16309199059) (lf 16309199059)) (node (lf 59930162339885) (lf 1130517865209397262) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1543675923) (lf 3375457) (lf 8781713106670514438158) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7822122132363240767512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 963870381587218476) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443416757) (lf 891802894427799588) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 109961363873816) (lf 8781541981979301953572) (lf 100615985488019)) (node (lf 1056831) (lf 8265060162915189489688) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 9298122882434240004148) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 972885282054144068) (lf 2089211) (lf 2089211))) (node (node (lf 105014031999119) (lf 963877533244899358) (lf 1153049060304748648) (lf 105014031999119)) (node (lf 8560262142083443769480) (lf 8264961085922410414108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876069) (lf 738675560167014408) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1130538761970434152) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1153059509825962102) (lf 1335431)) (node (lf 1351843) (lf 123156241842216) (lf 8781623070961850581072) (lf 1351843)) (node (lf 130305886871749) (lf 9371909845535072895004) (lf 130305886871749) (lf 130305886871749)) (node (lf 9003074085041038983332) (lf 1062934733338279944) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803497552822404) (lf 3211591) (lf 9445480640251838119948) (lf 900803497552822404)) (node (lf 12282388627) (lf 963882481382768716) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 13422133288) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958125) (lf 138001058529300) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 9076861015148939018260) (lf 83418980840614172431630340)) (node (lf 94905178124558540946620442) (lf 963853888912687128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272217) (lf 954862082686615598) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 882796796832153638) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945329673) (lf 89620666974236) (lf 9003074047650059616292) (lf 48929945329673)) (node (lf 125907840344261) (lf 7822131141761518780444) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 9298167919530025418806) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186097745982) (lf 1062958374113345606) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 828752500516749320) (lf 2483200005)) (node (lf 30239724199943) (lf 138549404860460) (lf 9445831962804215513176) (lf 30239724199943)) (node (lf 7449747527) (lf 918821190502809630) (lf 7449747527) (lf 7449747527)) (node (lf 16577847527) (lf 1130511268005314572) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121271134789636) (lf 3244369) (lf 828744804337893390) (lf 9887797121271134789636)) (node (lf 101716973625493) (lf 1135023662652096579) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 954875276826345512) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1107970730417373204) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 3473789) (lf 8781623039076013375510) (lf 117110136348821)) (node (lf 499757) (lf 109961363701784) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 963882476215304238) (lf 1827027) (lf 1827027)) (node (lf 17249001705) (lf 1153012774474874918) (lf 17249001705) (lf 17249001705))) (node (node (lf 7969822186296669536392) (lf 963859940924637212) (lf 9445624769733565399078) (lf 7969822186296669536392)) (node (lf 963880284776317062) (lf 109961632120860) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942040) (lf 9298113888429124780108) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249067261) (lf 1062963871671484496) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1153022668804456456) (lf 1543577607)) (node (lf 1333122667058085924) (lf 918833285130903604) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14027432137) (lf 7527082316872943042590) (lf 14027432137) (lf 14027432137)) (node (lf 1908937) (lf 1152998479011733516) (lf 1908937) (lf 1908937))) (node (node (lf 9597722761) (lf 3178841) (lf 9445480641351349747726) (lf 9597722761)) (node (lf 11437512784544503578662) (lf 1144037463741677664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 117653515911212) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 1153003976569085974) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517438318590189256710) (lf 711652308504789016) (lf 1071957877390688292) (lf 84023517438318590189256710)) (node (lf 516127) (lf 7527091320773662916632) (lf 516127) (lf 516127)) (node (lf 8389369941) (lf 9297978767246163886132) (lf 8389369941) (lf 8389369941)) (node (lf 1153056760913527000) (lf 130854233006190) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 103914386137229) (lf 810734798842003486) (lf 9445804913718660546598) (lf 103914386137229)) (node (lf 114912455598217) (lf 6715425576528734748700) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876131) (lf 129752774959212) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 1130537661385048152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 9445804897225986129928) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 1135007169977540662) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8929188018558074372242) (lf 1144024267119116318) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906726093) (lf 1062934733740933134) (lf 15906726093) (lf 15906726093))) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 828744804740546580) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 9371648634557661675544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346960920) (lf 123158724870188) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 9298262528114529304756) (lf 972867689868099620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 918841536568459288) (lf 8560226089090658467876) (lf 118209782210711)) (node (lf 581699) (lf 8265096191712208519192) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 9372080995515052818484) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 1062957274601717828) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999903581552459926) (lf 1134996726899245086) (lf 1108016362565845102) (lf 999903581552459926)) (node (lf 13758980235) (lf 954873082634993692) (lf 13758980235) (lf 13758980235)) (node (lf 7047258149) (lf 101165472743432) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 1130534364192292972) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 1108015261108060268) (lf 548869)) (node (lf 253977) (lf 10939105320) (lf 7969930296323065118788) (lf 253977)) (node (lf 44535388921869) (lf 7822338307344378200092) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852564517) (lf 891787497707888648) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188972292462395396) (lf 3473729) (lf 6125057699778824273932) (lf 1188972292462395396)) (node (lf 11142112669538808283150) (lf 117661167542358) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 9371864810638310735902) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135037413930598604) (lf 1130537656418992142) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161207443) (lf 3342691) (lf 7969732111551181389844) (lf 14161207443)) (node (lf 101717040857240) (lf 900806797093486616) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101272279) (lf 963886874261880876) (lf 15101272279) (lf 15101272279)) (node (lf 69826975162423) (lf 1062939680268189732) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7896026205551489900678) (lf 1008895936929988632) (lf 9445669804630327558180) (lf 7896026205551489900678)) (node (lf 1663171) (lf 9371909843336049639448) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 7822338321638029361206) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 1107993268392067099) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3473695) (lf 828740405888663560) (lf 1335443)) (node (lf 29140078370853) (lf 98960543219756) (lf 9076861048134287851600) (lf 29140078370853)) (node (lf 130306960629957) (lf 810734797835272222) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047274535) (lf 1107970729612066824) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3391821) (lf 7969930265536739541004) (lf 13624254603)) (node (lf 64324987412517) (lf 1008918479804039244) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 918833285130780712) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958097) (lf 1130517865612050452) (lf 1958097) (lf 1958097))) (node (node (lf 99516339626131) (lf 3252619) (lf 8781388851895389683734) (lf 99516339626131)) (node (lf 2056381) (lf 810731499300421656) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 109963377033262) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 972868789379727398) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507029) (lf 810737553593761820) (lf 9445831934216913190948) (lf 119307280507029)) (node (lf 117111747289221) (lf 85764994301980) (lf 117111747289221) (lf 117111747289221)) (node (lf 8657838175) (lf 1135019269706186828) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 1130538759688732742) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 9002749773083725561864) (lf 11074084997)) (node (lf 127005875298439) (lf 112155286855726) (lf 9445804952201567518828) (lf 127005875298439)) (node (lf 5033746447) (lf 810734797835321374) (lf 5033746447) (lf 5033746447)) (node (lf 15503777959) (lf 1130522263121756172) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3391829) (lf 7674584203072756809742) (lf 13758472325)) (node (lf 9002857885867424759972) (lf 1135024764781297750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 963886874261880872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 138001058545686) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 3408255) (lf 7674593222366639472676) (lf 7822230218758660702340)) (node (lf 8389107765) (lf 1134990677302951960) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1008922871206674478) (lf 2056403) (lf 2056403)) (node (lf 16577667257) (lf 108863999754267) (lf 16577667257) (lf 16577667257))) (node (node (lf 253979) (lf 1008913529384468508) (lf 8707836071577133973542) (lf 253979)) (node (lf 119310502125765) (lf 1134992876326191132) (lf 119310502125765) (lf 119310502125765)) (node (lf 827459) (lf 9371954907919625748556) (lf 827459) (lf 827459)) (node (lf 2105597) (lf 1130538760359821392) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 8707836055084459556872) (lf 4764852231)) (node (lf 7181033515) (lf 1008913530995081268) (lf 7181033515) (lf 7181033515)) (node (lf 15101206729) (lf 9371756724247253647390) (lf 15101206729) (lf 15101206729)) (node (lf 15906726059) (lf 101165472792590) (lf 15906726059) (lf 15906726059))) (node (node (lf 1712271) (lf 3359067) (lf 8707754993589701623822) (lf 1712271)) (node (lf 105015777091735) (lf 702645107438092312) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 954862082686615596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 1130494776941264932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118207768879251) (lf 107212584615960) (lf 7674728330355460833316) (lf 118207768879251)) (node (lf 4228243487) (lf 954873082366558232) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 7896125296833490157620) (lf 15101305045) (lf 15101305045)) (node (lf 1153055660596461752) (lf 140754334187648) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 990895282651873420) (lf 918841536971112478) (lf 1153030368607076422) (lf 990895282651873420)) (node (lf 119311039013001) (lf 8264952078723155656732) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990891) (lf 698134917183275016) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 1062977065811017832) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 1130537662861443182) (lf 1106053)) (node (lf 794653) (lf 13422321704) (lf 9076861041537218084932) (lf 794653)) (node (lf 59928820162573) (lf 9371864809538799108124) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241445) (lf 936833943771676680) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778631) (lf 3178821) (lf 8560027917512914272268) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 138551887888451) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400632900) (lf 9371900839435329765406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438291503) (lf 1130485979774369812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801122323) (lf 3260777) (lf 7969741118750436147220) (lf 46732801122323)) (node (lf 516139) (lf 8264852997332330070040) (lf 516139) (lf 516139)) (node (lf 14564384921) (lf 1144031961552699436) (lf 14564384921) (lf 14564384921)) (node (lf 13798732086116386390070) (lf 1130537657895387172) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 13745439023113) (lf 1134990677303123992) (lf 9002983975657512042532) (lf 13745439023113)) (node (lf 46734412128261) (lf 711654505716105244) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 9371864823832450269238) (lf 778271) (lf 778271)) (node (lf 9335178535360133824700) (lf 1153029267149291588) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3277089) (lf 6124985639985762959368) (lf 872488965)) (node (lf 98967120789636) (lf 116553870237740) (lf 8707908156658962727000) (lf 98967120789636)) (node (lf 8117504253868195217548) (lf 954849988058611742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798663) (lf 1130481581190922252) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3539277) (lf 8781623033578455236620) (lf 1155085)) (node (lf 11363716799950764785700) (lf 1144026463994478659) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8117540287063797563540) (lf 1008906378532012072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105581) (lf 1130531059751780372) (lf 2105581) (lf 2105581))) (node (node (lf 99516339658901) (lf 3449251) (lf 7231871356900223533078) (lf 99516339658901)) (node (lf 2056383) (lf 954846689523761176) (lf 2056383) (lf 2056383)) (node (lf 614427) (lf 1008906378532012078) (lf 614427) (lf 614427)) (node (lf 140204310323383) (lf 1062940781927301158) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101715094446217) (lf 109961632309276) (lf 1044936279760633894) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 954848888546983964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8657838169) (lf 1135023667752697940) (lf 8657838169) (lf 8657838169)) (node (lf 2105473) (lf 972891874627551259) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 8707610875103090622472) (lf 13221601413)) (node (lf 1035927981061849222) (lf 123156241842222) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879407054918) (lf 954849988058660894) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1621353597059760168) (lf 1130533258238197772) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1171471) (lf 3539285) (lf 8781388847497343172622) (lf 1171471)) (node (lf 9002857885867424645268) (lf 1144031961552699459) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 1135030259721961512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329415221) (lf 972862741730230294) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650343447) (lf 3539327) (lf 9002758795676143108132) (lf 30238650343447)) (node (lf 12685058205) (lf 7527082313574408159256) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 1135024762163740718) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443580633) (lf 138002669437008) (lf 16443580633) (lf 16443580633))) (node (node (lf 1269907) (lf 1144000075715338268) (lf 8707908129171172032550) (lf 1269907)) (node (lf 128107132035271) (lf 109961632137244) (lf 128107132035271) (lf 128107132035271)) (node (lf 843811) (lf 9298167936022699835476) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 1130531064315183192) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 8707908112678497615880) (lf 9597689991)) (node (lf 33538124849165) (lf 918834384642531382) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 9297978755151535980574) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 1130511268139532302) (lf 1941613) (lf 1941613))) (node (node (lf 1712265) (lf 3490139) (lf 8781623034677966864398) (lf 1712265)) (node (lf 135801968418967) (lf 6715317487938654404632) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 1144013269854748716) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 882795697320525860) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615582834823) (lf 810731500307120152) (lf 7969885242734605287460) (lf 100615582834823)) (node (lf 17114325175) (lf 1144024266716463128) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 8265096207105371308084) (lf 14832804045) (lf 14832804045)) (node (lf 1007731) (lf 936856485035114564) (lf 1007731) (lf 1007731))) (node (node (lf 4228112399) (lf 963857187447529502) (lf 1071975470918910040) (lf 4228112399)) (node (lf 7969930299079227113608) (lf 7527091322972686172188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990819) (lf 698139315229851656) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 1099005862830047336) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1130538762775740532) (lf 1597573)) (node (lf 319523) (lf 116559171977256) (lf 9076861042636729712710) (lf 319523)) (node (lf 100344827939109294114947084) (lf 9371900838335818137628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547845) (lf 1130522262853320712) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3293509) (lf 7231871351402665394188) (lf 13490004101)) (node (lf 12282405043) (lf 139651400097918) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 9298167906335885885470) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 747682760227078164) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 3195245) (lf 1153022669609762836) (lf 46732801155093)) (node (lf 1007667) (lf 109961363652632) (lf 1007667) (lf 1007667)) (node (lf 119311307448473) (lf 819754091852234798) (lf 119311307448473) (lf 119311307448473)) (node (lf 17114783987) (lf 1153059504323035172) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945346057) (lf 734173611149213724) (lf 9003056033251550101540) (lf 48929945346057)) (node (lf 11953940565910645915652) (lf 6715326497336932417564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101321375) (lf 8265105215404137693238) (lf 15101321375) (lf 15101321375)) (node (lf 115457138711704186634747998) (lf 972886377069330459) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 8559955857719852957704) (lf 1409392645)) (node (lf 1026919682161262724) (lf 123156241842220) (lf 9445795934007196483672) (lf 1026919682161262724)) (node (lf 8707854109071898083468) (lf 810734797835304990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3457359) (lf 9445804899425009385484) (lf 42334217805837)) (node (lf 101716973740181) (lf 1008922875703066708) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 123158724870184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1908945) (lf 1130534358286712852) (lf 1908945) (lf 1908945))) (node (node (lf 117110136316053) (lf 3391869) (lf 1044936278686892054) (lf 117110136316053)) (node (lf 9224227824150015983770) (lf 1143997876691894296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 123158724870190) (lf 1810635) (lf 1810635)) (node (lf 16577896681) (lf 1098969578946330662) (lf 16577896681) (lf 16577896681))) (node (node (lf 828746454143238280) (lf 954852741669879836) (lf 1107986674543935526) (lf 828746454143238280)) (node (lf 127008023060679) (lf 85764994334748) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345441489) (lf 1144052857240010876) (lf 141302345441489) (lf 141302345441489)) (node (lf 8658067553) (lf 1044949469739221019) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 972878683709308936) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 138546787147822) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1144001175226794014) (lf 1712209) (lf 1712209)) (node (lf 15638257865) (lf 1107970729880502284) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480971) (lf 3473751) (lf 828753600431046670) (lf 10671480971)) (node (lf 65425170161703) (lf 1135030264486920288) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415255) (lf 100059182383148) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936101522781798484) (lf 1130533258909286422) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 47832446984211) (lf 702645109250031640) (lf 936849888569327652) (lf 47832446984211)) (node (lf 1564735) (lf 9297969744653746339864) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1144052852273938478) (lf 8389402717) (lf 8389402717)) (node (lf 17248886969) (lf 129754720993307) (lf 17248886969) (lf 17248886969))) (node (node (lf 33537050976269) (lf 107212987269150) (lf 8781713119864653971494) (lf 33537050976269)) (node (lf 128106595147913) (lf 1008892084880785436) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925349) (lf 9371954913417183887446) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 1071975466825269336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 8781713103371979554824) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 1008906378532118582) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14295916691) (lf 963880282023968798) (lf 14295916691) (lf 14295916691)) (node (lf 68726792233005) (lf 972862741193359374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 3408225) (lf 9076861011850404134926) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 7895909108658213191704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977364) (lf 1008906378532012076) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104664461525) (lf 1130512369127571492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 109964250251288) (lf 9002902910864219226148) (lf 118208171532435)) (node (lf 1056829) (lf 9298077831044803428376) (lf 1056829) (lf 1056829)) (node (lf 14832738461) (lf 9371909858729212428340) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 1130522266879852612) (lf 2056435) (lf 2056435))) (node (node (lf 122608365592727) (lf 1008895937332641822) (lf 1071986466035187820) (lf 122608365592727)) (node (lf 8560262142083443753096) (lf 9297978754052024352796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 1130493675550572552) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1153049058358591592) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 6051162634893771505672) (lf 1597575)) (node (lf 1368227) (lf 138549404860456) (lf 8707908152260916215888) (lf 1368227)) (node (lf 112713566560397) (lf 9298167905236374257692) (lf 112713566560397) (lf 112713566560397)) (node (lf 1892455) (lf 1130533257969762312) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3260743) (lf 1062950676525318156) (lf 1006739467)) (node (lf 16308953267) (lf 963882476215304259) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 123151745122344) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040927441) (lf 882790749048438804) (lf 16040927441) (lf 16040927441))) (node (node (lf 83418980840616371656237060) (lf 3195253) (lf 9445831925420820168724) (lf 83418980840616371656237060)) (node (lf 1564861) (lf 1008889885857480728) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 963869282075574318) (lf 14564270233) (lf 14564270233)) (node (lf 17114783959) (lf 1130511269750145062) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893705) (lf 89620667007004) (lf 9076861023945032040484) (lf 5972893705)) (node (lf 112713432342661) (lf 7895918118056491204636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144037465621446814) (lf 9371954895824997842998) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457101795695841518534718) (lf 1130533262130511942) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 7674584199774221926408) (lf 4630683653)) (node (lf 56628540203047) (lf 139648916504620) (lf 8781713156148537688168) (lf 56628540203047)) (node (lf 5436399631) (lf 954849988058644510) (lf 5436399631) (lf 5436399631)) (node (lf 16040911047) (lf 1130512367516958732) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 3293521) (lf 6125057700878335901710) (lf 10537246859)) (node (lf 134702591025317) (lf 1144030862041055299) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 963882476215304232) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1130538756333289492) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 3506557) (lf 9445705825730765193238) (lf 117110136283269)) (node (lf 499741) (lf 918817891967942680) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 1008918473160097838) (lf 1827019) (lf 1827019)) (node (lf 17249001689) (lf 1153012772662894630) (lf 17249001689) (lf 17249001689))) (node (node (lf 972878684850667656) (lf 963856087936163868) (lf 8707800042780114944038) (lf 972878684850667656)) (node (lf 1035937878814244998) (lf 918820090991181852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942032) (lf 9371900864724097204300) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002337) (lf 1130533262801600592) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 8560226073697495678984) (lf 2617319431)) (node (lf 1333122667058069512) (lf 954862087988478004) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14027432137) (lf 7822230222052832739358) (lf 14027432137) (lf 14027432137)) (node (lf 7449976939) (lf 1153059502712422412) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171597) (lf 3211609) (lf 1044936278150021134) (lf 1171597)) (node (lf 11437512784544503578646) (lf 1144052854756982908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 123151745138732) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101521842143284) (lf 1153059503383511062) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84023517546404981246148614) (lf 878288798956634136) (lf 1098979475154960420) (lf 84023517546404981246148614)) (node (lf 1040447) (lf 8264961083723387158552) (lf 1040447) (lf 1040447)) (node (lf 6241820701) (lf 9371765743541136310324) (lf 6241820701) (lf 6241820701)) (node (lf 1153056760913526968) (lf 138004682702958) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 121506572181645) (lf 109962102816798) (lf 891820490707484740) (lf 121506572181645)) (node (lf 128107668906181) (lf 900818891990007836) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 138004682096667) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 1108004263508508699) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 6051171644292049518604) (lf 13355901063)) (node (lf 25841409253391) (lf 112163609403468) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 7822338308443889827870) (lf 1744981) (lf 1744981)) (node (lf 16980484325) (lf 1130533258372415502) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 3539297) (lf 6125057704176870785044) (lf 10134659219)) (node (lf 101717107974297) (lf 711652306961285144) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764553) (lf 138551887888428) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 954852741401444376) (lf 8707800041680603316260) (lf 6715326495144419672198)) (node (lf 614467) (lf 9298113859841822457880) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 954873084379824182) (lf 6510338135) (lf 6510338135)) (node (lf 114852675792889672658419772) (lf 1130533261996294212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581552459918) (lf 1134993975838007326) (lf 1153052358839631982) (lf 999903581552459918)) (node (lf 1053954476615417994) (lf 963880281889751068) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852630117) (lf 138001058430984) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 1099008059235991579) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p36789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18bc25d83b4a7534e541da53a79222192a9d2c371274716740fe53a185b21d048c2539f8c9a20f29cec49f075d4e6e94e889c8947003c00d84a327330b040a35397a30a4de49cac8a127234e4432553938a7e10b2268c5f70ca107fe319837d218e3be40ff819f0b3a1342997c07d228e01fc8b6863300e240fc1be8077218e05ec02c8371033e134604587f510fe228c1da844d097646048c282b78c7a1ccc2f3869883ef03fc2508147056e4c0c0ee81df003a00641c18efb1df203241d885d90bae13440fb8269066d07de00c8efb1df207dc997539191e624429c7d31112114e361769184a62f0dec3028485072d13a61c283cb262d139e273853d09d14ac604092b0a71711cc27253898d7e185c2f95387890e0e5a9bec37b00d613149bc937d02bd49961c19264a70b01740af800301114da616c93688c9b21fc489864ca7070f1c32885fb22cd4e06019802f21194dfe1be83b502ba4df69ae889ea6f7065c25e8b68a6f318bc26283b4a6ef4d1c030937592224dce044937191e61fca9b7c1ab00e2027217dc64300ea0f0217cc2f906520bea9b6c06303da05729b5c063013e00329b4c21726c14d9e26a83c0a6cb004c007817ea6c7003c0c053618c4e01a412143bb870a0eea9afc83926bb246c40742cf80f60efa165c2cf06420b2a94dc08125354d6e0b6859b09c94d66098857309614d5e1a0833b067a33b29aad3550f6e1ed46695355999e1ecc66841878a7214cc1b787a88307061c00d8182a6a71c84970470f8c4617e435e864b121224c4492870ea6a30874026822ea69f03fc0a0533d88ce146c99e534d8042030c938534b8f9616fa9a4c93d10932474424484d911a21329a3c6250ca14d16130828c846f186c11b53438936153a9a0c325063e165c0ff425186da094299fc0ff03014cf63e685c0a4bf0a343b6925ea67721fc4894229842a00e41388228a67303fc0a35337814600aa940c1cd2502153a2e1c21f255d17062e185330b8121f64a7831d111a21f299ac2df26672524435c92f10d54cc61c18617076215cc255924ea65f0ffc2a741e78396079a23ac4750d914cb6499891ea65700742f95329805e00e4823532786fa01b41da492192362482992c21f0c8217ca991d2630fd5134608384d108f94c863208073049920c60438831263f24cc3f648bf91e622fa98ec89b12621faa98dc48f263324ec464c92f11914c5e02483aea62b0d6c1bc531386821dfa1cac37b07294c46498889aa61f0854114530d97324c2e1038af08eff1dac3bf50fd8332064c87e46c18eee1b02984c37b0bf60e52983c7f910651b06360854ea60b17ec32846fb8df61e2a981c0ff02854c061fc855508294bfe2ce83710f55499e1b692668e6315bc1cd842e8def1dd42cc87310f511b9e37b86e70be54bf61a586770f054bee47d88fd111107f60e681fc8f1b15d43c6414b8ee61e2c3c686bf0c2217ca0a2c1450026052a005c00b0006103405c52f9843a011c30c82bf04694bde02983aaa5eb00343eac7d50fa54bce33483fea5db01fc97652f18eea1c5c3d4853d0d914bbe4a188f4902724bc40952ed870a137c32183c2a5d713e4974d2b90fe14b9e2fe8228a5cb087c9724809870a2022972c2e9049d4b8e1818764a5c30dbc3d34499893212942a752df843e18ec12652dd8c42194a96dc7130b8a194296cc29f066d4b5e2b78432a5ab014c0a352d380a612ac0a348e3926224223ecc7d911c613e2968c0ff03091eb63ba87aca5870e1496152cf8706087402a802aa59b11fc27c49238c26109c1d84805926620123eec7dd12453a067418e810a9d4b2e963890aa593186c02a83aca58f24cc41852c5897213e2961c4d5079a0ef2960c3cf257f18e495a480989aa0f341e047e191ca046c3f08808a57b00ac056c1d101594aee2088cb0a573246c47152b7870a0ef295ac385077d497610f925ca5630e14958525d849e18ec32383f2916f497445b52b38eea094432086450f594ac632383bea55f191412752ad843e0942955c0ff02fd22c6458894511e94aa609d8129005504d60928135005507962b981e4a54f15bc25752a5870a0f0a951c3850c8e0f0a3fcc9270ff14a864a288b092332254403c91b100d219649389188fd31fa4432529f8ee61e3294ec93311214a6e323824e91a3251446847e58fca22da422c93910894a66468894512694a5e94a84ce91b323f446c47e38fc6235294ac8d911fa21ba946c1cb25194a4e448893311bd4a362bc928c8f4f1dd43d352918ca24a3e448893312154a361a981e6a517217c497893aa513250c49a52878442088c19b526b8ed649aa942c35924d9206649c8818a50749dc1bc5281820e07f242ec93910b949fe1c383890a9d49f62378492a4f711bc2655279870a18fc03f83bea4ef24dc441527597322c1c62d9273869e04bc927527183ce078c1a78146a4df0a3418982dea4db0a5416f526b8aca1e02934c1370381499e0e6816b03f9499630b83aea4c724c441b5261929e0de4445c7e91115240614688598fd221623e8c7d11202174a92fd2590f39497648e894aa4b70a3492cc94b10ab247442a484f928a213a92bc0ff005549560e681fea4a711cc2584937927224da411c945104520a647e8828928725144a152519286251444047e78fce207a0f2c1cb02620792927c1cb03c9) (ReplayFast.packedGroup 6 0x1fc03e8077265e45b40ff9146a677455c41d81f722f640fc045938322da190c03f873b25ca460c8a385f90c4e017c328933b28054e0e0ce803101164ddc2fc93849077449481f81f722f6065c8ab9383228e000404586270fea1fcc43f88f3122620ec32893690bf24e768c293858e76460a9c1c1f722f640fc0cb9157011619249d6916d07ea12f465a538186fa4ffa9bac91111e61fcc0005343806a4dd498252db80fe4a8a94dc4a7268507de81f808b03ee4a6c25c84d309aa4614892938325b621fc3fa881127014e0e16882d92766451a9c0c19327094b6e31192daa53707dc81f915727fa455c0fb903f01164e04892929b2706461431193f100fe022c96882d105d2451c10b93ef04854e0e94d81f72702449403f9157207e0bb49d8940aa53707dc9c0912500fe455c0d6838501161fd43f9929b10fe23cc8a389131076085c313824305a206140098651270617d42fc85fb23064e748b35411891a50361bd8396a7df20f443f89130ca217e4a095381a07e4e040c9940aa703455c04587f311e620ec94d914726d21d1c8c2529b8fea21fc489915703ee0e14045821f0102191c1e0929b05d64e029e9c21704854e069f7918483ef40fc045916d06fa189403081f709720ed4450889b11e624c448887eb268e17e42fd918322ce127c9e9938083ef45b48ab903f00c2022ca0691252822451ca0a81f705a24edc3a9883d230621fc48993f283ef455c0d68183207e01849c08087005a00d40189167220a07dc96853d3809e4f4aa0ad16d22ae022c3fa887f12264fcca09c753230550468ab940d224a087ca07c2e900fa0922a06d40d230a45b48ab903f00c20df49bc84c5113624c43f5819301122c7401881b3220950363a39156a7634b449d8540b800240faa04c87f0fea00029c0d381010d501e03e92af843e0bc495753d38706022c312934709a217d49e9917ea5b7244c49692daa80b087c94d93fb05a25014892887f032e1fd44089384a80b24b4489808b05a20bac8c2862325b54b4e982865122ce17e48c182c125a54fee10f93faa75b087c94d82eb230a12fc9d654038062067404454018e9a461a1e1c7f510fe244c96e91810c7e0f0a9ffc4bd07694cde0259336a7fb017c9fe821f228d235629888d5125e23aa9fec05f00ba451c89293fb85d24a6a9fcc0a70a9d4fde03d92a4a7eb1fd443f89130ca54fce2fc9346a77f19149df53f1a20a00c40cc8088a7df188c9c1464d8c9a1fd299dd33b0fe94fb607a819102bd4f8e0d793e2a6cf01fc9b353e9870a01fc26f83c0a75f15bc25849338c720efe1c28075077d0ebe25583ae922f24cc48b46dd8c0a123436e47ff92621ffa8bec02101b521ce0d893e28c63183431847d38f8a16542df463189424eba046c94510e60c72045d17d011601643e9808100fe01d48a39125207e455c3ad87450ea245ec8c29183032e0b6431884bf0d7a1c4c494892d123621fc3f8881101194f3600180848fa7022c02c917d22da455c3e9807100e644948a386330eb61d143a8917b230a460c25e93ab0d7a202e16c931e823b03d40c88487007e04723e9d17d22ae45b481f875b0eae1d148bd9187230a4f0c25d889b126223749e645cf833a122427c415d806203d404287eb1262202c3fa887f11461fb449987d306fa0ed40ae85cf01a2003225bc38527d1022e045903f22fa12dc9f5c3850c724fa61eb83bea767087c94d491f8e4e0be2448c1a3013912de045903f22fa45b48ab875b0eae1d143a8917b230e46148c1862f09761af425b912503524ed48a3806d27562274450889b126623cc4988891123e24ac46e870d276602741f191670c0a121436b87b109ed4ece0168049262e459a25bc62f06fa01ac9bc88a111e624ac38982d105b24eca259c4b30a6a12da9f3c7dd0db94f9607a848702be13e4408887f11c94f8e022809ca7c3066c88253df831a44129c6c4b909764e340c253dd807603d424381d502354f6e1c183aea7b315cc0f153d7807e121c07a839702be4f56447893110154f4e21583b0a78b0e0c02793c4a63f228498f8712a7a32244243893311be13f29b3c639070a0f4c9b353cf8bc6179401553c588560eb2214c429083e153a045d17d278a022a9e6c19f279716bc27d53c9883a153a9e2d3c50d5a45fa9e3c7170be54f162ff91830ea2455a9e1c0612755022e8be86ad0115240e49989030ba54c7e479892a811745fc04583850c724f0c8c291570eb61d5c3a8917b230e460c35e877d263e00d424293170dae1f763ee8896924b24c449253c38e8a455a9ddc7150109022e8bf916d00c24f0c8bd91570eae1d143a8808b230e46148c191470c5e4eac25d86bd0efa2274450893311e6247c49586d70db21c4c23f848509120a8c16c9167220a449402993baa7871d6c8ab53c1843e09329d8c1992209022e030837d043e18ec972824f224a0b44175918526f2131444d889f1262246c3f5880f011645ec0cb808d810a000c0af408b80c24ec40c980848003022c000808ca77f0bac12753bd86f600d41cb52d1834a4b429d7c383275d4eee0d29338a63f459c1e483be8e2b4c7c44847118e2a172c38853b9806a4c5a9d7c053275d4ede10b863304854ed631d92e4a767451c31d92aca76300b401a8031220a459c25083830c1a4ebe1ef83aea75b0c0c58e53ab86fa)) (q (ReplayFast.packedGroup 6 0x4f8c9ef415b80064d340018069049209348c282d9042e000c0da824907aa01d49f1809d01d244140168049211a03d48b381ed06f6056c9b587d5101945fe1c2917f000546064719180a2ff12e425f82fb230924ae01f84d091c718fc95a424d87aa0e1426982fa84930924126917b27c2000c4959125011609240c58ef9008a03fc47185f50bf217dc2fd918322fe459c255838302860ec4491842b24e1238e495912501fe000c038808b22da09348bd8249031618941be9157271a4ea21e1c6250786238c9a3492b849a45ec0ca82489017184c9e2424da2ae022c8b6800326ea441412691252686459c3a9933b230509368ab824d101645b240fc81f063a21ee47e887a849b451c0018073049a45b2450c2a3028d226e03983ae907b21fc41e424f8d261a948c042498492000c12781af22ad093e127808b22da4dec8bd862506fa455c4509125097a0ed444d889f1262246c46e880f09f6000c07190c703da16bc0b093a1230d22868ab808b22da4dec8bd800304920114312837d1df201c407f938d076a226c49888dd09f213ec23f9303028e0c0496892ab0b3616bc074918724e21d0441bc53509c10f0e10b837d106e226c12183b505a212e40c2424f8006451c039808b22da4dec8bd862507860ebc8c284bb2756228447989111256192c0018073075e461404585c50bf21c4c8c182d1049d0f0e0018073043e022c8b6937b22f60924312837d255e449425e83b5113e246c40780e3218e07b41e18160a55f000c03980450116192477c80ff013a4abc1f6876301d20e0c30b84ab26060ec42bb9270a6f709249bad37522d9231e0d88045118d4dd600181b1008a4dd48a391571016449403880ff26de142c28a92d10602051a9bac00300e60936071824ca07f075405c4249a07e09248a39157220a45b4001937b224a06a49ba537b811618941be84bd076a226c44f89311236237440784f927da122416c939ca6eb45b481f84ed22ae44140018ef926ea46143a0873b230e460c24480e90b8242342d781d516fa4f6457c537589764eac44d893111ba13e424491830e9a4f2c8c3534d81c6431a81fd15722f609248a3916d207e4494405c08b0c4a0df43a38753230a460c35e84c510164de281fd16d220a40fc8c180032686459c99d808aa68701241f0936ea67717e4312932f86fa00fc2468397112f4e4444b503f8ea6455a124d157220a022c8b68625000601cc1d79185049245ec25d93ab1142226c44f88f31262246c488892b11ba203c27c84892306093c16882e927da4492127c00300e60ebc8c2821f0116093c320918128021e4c32585c50e1909268ab916d000601cc1d79185011618941be8249224a40fc9bc4249800601cc10f82e9049140fe45088f312221d4c8c185f90c953bee0398985843e0922489c03f260a4a3c26848c780e60272126c24d218d22760718002849b087c226824d0c82460226cc645278107de97a889c800740fc8ab800300c24ff48b64003811640fc0fb8257228e087c001808102bb191c1264003811640fc0fb8257228e087c8ab8003281e4492001d03f0326022c8b6862506fa40fc0ae84b9076a227c48d880f113624c43f581f704ae451c26c8079218e0214001936c89b3022c8b6862506fa40fc0ae84b9076a227c48d880f03ee095c8a3821f118e000c26c48c7a07e022c8b6862506fa057425c83b51077226c498815f8fd602120aec08b207e07dc12b9147043e455ca07808b207e45b4312837d03ee095c8a3912502be01e4863815d22f6065c25e83b5113624c40f687eb279a4dfa0aec08b224a0574882903f03ee455c0af81b30946460c2fc916d0c4a0df412b9147272e1fce10f87f282bf4494045903f22da07dc12b9147043e455c324815f22f60fd49bd83030491057e81f8193207e022c0fb915702ba44140d9916d06fa095c8a383af230a4de444f891b101e131410f86491df226145b483f10942014c12682490baa0b441d8815f01e600ac0a186538aee4d320aed16d0ca6057441d918482bb022c81f81f704ae451c03c90c7031e13140ae483b811640fc0fb8257228e087c8ab87f385d619141254653a07e063c07a808b22da0df40fb8257228e087c8ab83af230a4de4262889f1236203c26cc15f07870b4412443af843e4efa0ffc939118d07de81f883b228e017c045883b228e189c1d7838503fe07dc8bd903f12264414329912509b2137477d91670786244447987f325a7067c0004efb8116067c9a146539076451c04586270ca640fc0fb917b032e4dd2489d03f03ee45ec41d91470116189c9fa940290770ebc8ab81ff097207dc8bd9405207d13461bd85fb270d0ebe0ff84b903ee45ec81f808b0c9245b41fa837d0c4a01841da88a1113623cc49889110fd64fcca019183220a4d1c98285f522ce0e0c02983ae8787014c0458efb1df2194426885f50bf245fc8c184ab0762248c9e441ffa07e022c8ab883b03fe461431183c3034a03fc997807f27f64b448a382d1042e017c121883d10fe244c969532f811607fc8c281f722f619248b683f5263b12ec65a43c383fe461441d915703ee45ec81f9105263a45b49fd914700be20ec81f81f722f607fc8c29105263a45b403f838501160f0ca01531d80c24eac98e940283ff20ec8ab81f722f640fc176933b220a0694968818300b2) (q (ReplayFast.packedGroup 6 0x10fc8b291712116440c01d917b123223f2964c43f22454af645e8892a28f451c95e81b521814af600591470006432495e92c3a196455e3ff90c522ae000a95ed0bb03160bec862806b097a18941da889f25674ae42d684fa85f742ec03a82fb122a434c85f82d9097e360418182f8a55f1ffc8c2c6a11de9451e0018907228e06d48c1444183f614f42205147920e002c0019147035e461449892ab087e448c93881ed17314aae2cb81faa4e3422c0ea9102a30b000c024843f21163bdc8c2916d03c615dc6d25185a1163bdc88181d5180145d6484864aa28f000c48391829def16b48b74ef5888610fc8ba492989564992483c075256d1ffe03a8906888307e40fd8329065614fc08492bc8403167410041d9887e45c20ebc3fd015903e67798ef70a9d03de20683948017002c0018071120e451a005d185002601c40019271255606040c2836d1252002a06ac927125d002e0f58045008601240168003001641fc86190b9081a4954299853f03aa078c2178bfa801710fc21d844122e23bc477a908b22ca440c8a2809f06f645ec10b8065111e224c3e787ff0ff203e407b800b01aa07640eb827f050621ea955c095230949c603892b6a4d74a3c982518580e24adc00191850139461e98285fb007e242c94e940ca30b06a48609183887e45528c0c75922f122fe45f8910a2f7103498446bf8ece1afc3b2516d88021034207916522e6459e30983aca2af1a844974929924e24a28a3c6a11251449605f802aa19f03fc99f818506da25162cb925492730b4439949318ada078a494c929125f10fc21e90ce925343142219174924f19049e0491d8bf64d1a006c8070019246e587820515f1245632383c0920f18e41e0419183224f92482c1cb24e123f60cd93dc91f7087c959408b8706022a479c383271123c61be937891df085497348ed8ed64bf237dc7730df5223622c93008f0b1dac3c2422b842a08aa0edc1c503b50e461bd839087270dec1c9439986f60e620f9c1c703e50ed61be83b48483085c12047998eda1e623cfc76d0f3d1e6e3b6879a8f2f1db43cb47818ed61e023c1c76b0f051e763b6879c90e322344384821911a208240ac88d102921de47e8876919b23f447d48b991fa2332456c8fd117121fe47e88ac8fbf21fc3ef47fd90fe1ff23fac87f0fe91f6e47987da915724744554841923a210242fc92f10bd20fe497883e8cc324e43304875927221d23ebc9390fad229e49c88a690f3251443c40fd928a03f2433c94510cd23ae48d8928905f246c41748bd924e22f2416c927105911c649884708f9f24c43e74661922a19822e9c9070ba523a648285d28a6323c429848e791d614c2461c8ed0a6121e6473853090ef23bc298487591d214c2238c8c308e10c7643b831c900321e418e47d790ea0c7207ec80101f900363eb800c8f9f1f3c00647db8fb600323efc7df001944160e593d8894706cc25150c780da4eda17dc38505f50b3e1c282ce84a3087c1284237843a08da301c21f264111d63bb84748453180c114508d870e4bca3c6c7730f193be61c192f6925b01fc96149238706248a404c07d25c91b2603f88088213073c08442698eee1b22110c22104d11e963ba87a48f531dd43d447ab8eea1eaa125c21f04950ffe1c383fe83c3072c0f041e38396078a0f4c1cb03d108d610e8234846308741184233843a08ca1d5c38307550ec61c183b08cdb1de4336478b8ee61e2a3c4c7730f111e1e3b9878687830e141e042a184460a8223ec38908f908be10e822e83f707340fd4201839a08020fcc1cd03f11e3e3b9878e913b0d3493543ad87060eb21d4c383075120e632193e8902301f49da480f80f24b7a37bc36f0ded0ef63ba92fe84930e0c964406780ce01b485f408b884a0eb2001c003011645b412480672699056e0b1802a8117056c04593fb22ad0e5e151934e8117451c001808b072e0e14001815b00e20ef426a917b22ae4f8c9f04397872e0e14001815b00e20ef426a917b22ae000c0ad81a900e23be404e93e30092010c8829167211a121c0ea8b6727b22bc21cbc003072e451c323815b00e24f021cbc00301170f2c8b383d522f6022c407415d81ae00aa045c00302ba022c31385fb22ae03a4846803b112e056c07f8003008a022c2fd837b072d203e045862700060f2c8b385fb07aa45ec3ea91048487189c10b939f04851f5644b892a82bb056c00181a922ad056e001815b224a0574035916d0c8e01cc9e047118e4e1d8a127c3d525690576001815b043e0924039815c848b0f2c95a415ba24a451c8ab815b22f606548c09125228e455c44e90c702b645ec034808b0c4e085c3ea9185097e07b40b0880f1022246c43f883911ca24b412293cb0e22093c8c35181a24a451c16c91850fab000c892914722ae01a412487d50796459c0ad917b01d21cec3a0908d2306461c01d84850b5e4c5c94984fc872f0e5c98b847f2732460a8bfc075254921ee298831d10f623ba406c069042e4fb49af93608fab056c8bd80030faa06bc882934d01ea01a4124917f000601d49b6880f123620e440680690492000c03a808b0c4e085c122828523011f560018069049201d43ea880d85b2461432192b48fab01a40ad917b049245fc001807501164f8c04e91050092459c1bd85fb27ad056e0018069049201d41ea815b0006) (ReplayFast.packedGroup 6 0x433e03881a90139422e3078232a0ff4b049134ef5890e5032417c61b04651fee07780e321ee489c845907f223a038c87b90cf246a03bc0749227216a066c0ea85ad087e485c8938ef52282442c0f687fb105e084a893c0e321ee03bc91380e9216a433c91a907f223a066c0ea85ad087e485c77a9127035247e2893caf112622daa885d07f223a03a485a803701c643dc04f81d501de489c0ec80b9241e1004024824925ee0eac8cf9241220a09545d550d382c212f43ecc7d9113d07de07a809f006e0df40fb8160a19f038c87b90cf07aa0f9c868d091242d433e83f911d01de03a491390b523f206d485c9241219e06348a0936f2686011c9078431233e103412a8cb0a19f447485a81d5162e2bc412a81e1233e0d3c862c047045d430e35b9226801b00fc1bd80f5001a047285dc44d242d42e63ad91f8a0ff42e490b8075008a41fc91a81b107aa027285cc0e321ee03bc848c43f244d3bd691380e321ee0f2c1eb92411dea422a83fd07f01de489a83fd07f2482038c87b843f242e01d49f5507f81c643dc276907f087e485a83fc45701c643dc83f908ba3b2180c2219244a0ff01d483f83cb1de941fe9f191f8823f225440381d5023d40fe097834f0aee493a77bc5fd0ca13bd6913920f246a3bd42fd86270ca2242c94e806901d242d2450c041281a08ac23f88a09deb09548cf91f9008e45bc88e82bd045d24be3138257048110de02f8257280510c62188537086d057607f815d267d2436935806891d717ec06a416180d64e02033c6bd262e1c4c47588948017058403390c50016000c301892e8fc30cdc052c66701490e4e25583b085cf19ac052c0a504410586001800b00e6249c77a8067801601cc951404388164c22005c00b00860f5c0b090bf218a019c319800b07ae43141f590c900060b9c85d84bd121a1f841da42e78006002c1f590c90b5a0f8c86183d7218a01c477b80e920fe00ec20683930336430485c92d105ce4cfc86782ed24aa434c299853f097610bc6e0439380e2398c1c9847f090e42e402290cf01fe050c4c3898b16ea194c015439389fa4a4c1c94ef78316068c85c803f090e13f446f88dd253a4c4498b93ab21a21cdc869490d8b5a065427d47d58b6246420ecc03f013e103481f41618016010c1eb91848087002c001804303b21f5485f90cb21924b241f0816121851f560ec80430016000c3ea92f3087e45948b885fb259203a406a908a8fab0f8497241d98086076485f90cb218a4b2403380030b5a1f5485d8195097a4b0a3f0d2b9113d1f5603880030b5a24bc86081a901d241fc3f0819b21724b4417690d327561a7498887d521991f863f090d3275612ec8a347e185da4b440c2873b217203cc868803703aa12243f041d98086000c979804300064b240ec800309da10fc77b8ef501d2422c34e9173081e17dc48647d59212064217dc32303cd06462fb864a8087000c03a804305f642fa021c00b0796000c02190cb2186189c0b0c5fb01d241fc06ac89700d1010e005807507aa000c8ab804308864a9431f918c8087002c1e5807507aa000c021819101d21f5406a806508864a94321863f224e468c848819503da0b6425f806927aa05823eac07501d20e143ea804525a203fc99f82e724aa4a9429e85330a7e179401580ad0646079c9a79303058212b23eac0750886035495286270bf618fc3ea910aa2ef242c325516f8b5a066c8b7419180ea000c0d481af00ca110c95286430c7e442c89391a305b212fc0c847e18fc213f2021c00b079601d40218002a2df4f44495516b8c7e4a928abc0750006110c952863f22b9451624484fca2470dc4881c59d24a90bee22192a50c7e453206ac443254a18fc8ca404388864a9431f916a8017010c001800b00e6245406a90c48087002c03992df001601cc48a82fb0006027401680490086011421f917122ca422c034840d013e224c3fc92710171241e095810891fb17e43284069807645ea005c00b22ae01a2251c6052819002e03487ff05f6002c001843f2246451447e81ed25fe06548aa875b22dd01a648390bf2196189c00590bb00d20bec0019103218a43048bb818d032a42e486493e3094643442fc87470c96434c484931111e145de5b484c5097a434c3a390c8a2db12849ed510380ea430407493e3013a41fc85c8049218606340ea840d15e21fdc5b2490785f6241c005800301d210fc8919171228a422c31381ed11fa455497f818d032a440c8b7804527c6128c8b691770bf24604486c45b117a243432552ff960e2cf40fc823b06da2d6a47ed2ff11fa2c5c65a815118554bfe58b8cb502a632b297ec31f05f94bde024860d075946168c28002a5e710fc8a251818b624602964c6270c6645c217dc0e905f54b0e1da9147913e4ae427d48fd86da07e22e4c29902110bee17d81b50b9243023fbc57703c5172600189070b9210fc84545c98006002c8a382fb0362241c47e837b2592018c04f803b081a10fc881927101ea02e43fb87f90f9e224c2e4839491fb10fc8b242fba28e002c00188fd20fe430c85d90c905f6431403584bd258600ec312917b27360ed2957c4af0a8a10ba47ec003255e23f2973c53f0b7523f64838003228e23f4022843f22ca45c48458ef722da00ec8bd8893117a116a47ec0030016451c48392c911fa4b9621f916e91fb)))) (q (q (ReplayFast.packedGroup 6 0xa0e3fd907921ee016c141920f006a021c9b88911084a106c982924088371fec83c90f700b60a0c9078035010e47e43f6929d083510968fc87fb20f243dc02d8283241e00d404387ed253a1b248ec86272482106e3fd9079006a1d6c3a89235262e4922141d3970d9247643fd907921ee016c802900900a6106c34f84a7246a18c49208425233e00cc043827f8bfa00cc313805b0fda1fac963926311de08ac49793d3052a0d0c13f828321230234421827a884b4e5c029869f094e48d4250841b216a43dc30d936d22da1094868469fa72e1b248ec87fb20f2094c12b919f23f24a4492044a7894e1fec9699078894f4dc4488869f094e490234fc7f12572106c85a939700a643dc00087fb20f218d43069321244e10fc90b83c927b611fc95f83bb00fe12e48a0819709f1106e36491d90ff641e420d924121ee095c2d593711222129e36491d90c4e1fec83c8257272e014c32885f50bfa17e48cf93432491106e87b9387272e183400080af00a64f6c1d684a70d3e18349cb8053075a460490b90f7083642428c0c60d272e18c4000863500a60f249ed849b230214fc95f83bb00fe13928c0d3970c1a014c1e493db094e460400080af0d3f1a7c219539b80623bd29ccc04d04654e5e8fc911d2722490436491d90c4e1fec83c8257006243dc02d808726e22444982920f0ca217d42fe85f9233e492402a9360a6bf186c9af53918d4200029c6c0512521228630488a0a713485c8a0923509ce12f458e538787920f6c8685385801e08d29c1c3370d871b0c150537fa53a1fec83c802f04620b962fa861b0c320b94907537b80a218649a1537991a6131a9bac04f075545b61e3916ca6db186c02a83b0a11b029c846536b8c4a00cc9b3c5fd22894d3e1108336a4e30cdc335c66b0441491635092408d93000432090f72782020490b843f0d4e489a326c64d0b5700bc15ac05b010d022e07f82bd028d00069b3934f2282022c85a92450b56490431082b50ff641e49b5805900be01848ec8001242e1b24913890d241e49c426a83c712291b2632387fb20f21b24938536b8ff641e404590b5005e0ad4043534f8ff641e404590b5005e0ad402e934f26cf49142d592410c420ad49fa5361857e08d29afc05527b54d3e0c98088a69b017401792dd92224dc404352db805e18848a2c64d010d022e3fd90790116016c8a2408ba5b616ac92092dd233e17f404592450c420ad43fd90792677193404452db8b56490496e919f0bfa491431082b525b619349a652dba676485c3fd907900ba017c8a091d9033e48d426a92daa69b022c15a87fb010e41e2991c7fb033241e296ed323223a49142d59241056a1fec83c819900024dc448892dca647013410e808b2676485c1c292450b56490431082b50ff641e499190f7014601ec01580ff22820174043937112224c14327920f0bf24d3492453238ff641e402d808b056a021c026937112224c8a979c285125d022e92285ab24824cec90b87fb20f200d49078033233e186c0459227006244740168621056a4d3492485f90c9e110c48890f726e2028c03d8001259e064c979408b878a022a9a6c61b26870b0c11a533ba48a113421e90f701c2489a991d2450b56490431082b5046617d432853218c1a0f6c045530180a624a2045c04f01154bfea0683950ab611bc20b88ab11854bce07f9140a58718348c052918c1e493615e8234a18701fc95f50b98c120e522d5d1f90d6e489c15a90b9246a430c3ab924d0b5645ee2e08cb6a1874b0c8cf90c30ff641e48bd90b5005e4a4415a9245010e1fb494e80f725e6483a07bc60901ed4bce1e4843d242d4b961fd866ca5930a5c17b52c38c1e08cc028911d00aa483c11887fb20f245ec85a802f25220ad48fc82bf25834924949c605091a503444c87f5010d45ee35b917aa5231fec83c805f00b6476440790f6a4e3067c91a517ba44e4914221914581be43da83fc62d00be0a14043932304810ad692282b5228a4904016800f0ff641e483f91d904a6467c8fc805500a2483c88e907f23b21fec83c805f0eb648d40ce80850fda4a7498b8751249145be3fd9079031e06748a09367246941fe40790f7089a41fc90b5145801e45ec90b843d089a489c07390f685cb504492442b5a48a0ad485a87fb20f24514172924122de467c12991d923f220440c99140a2df183c11a916f23f1461603e92dea2df1fec83c82bd223a06743ad9234a0171fec83c818f23f20af488e42e58ff641e412b825923b2467c172900aa28b1fec83c916f242e451487b91852482095c8ec91a3810245c28c2c7fb20f2422c8cf825323b2020483fc44320fd46061e483aca28b1fec83c802f2302490435b9227101e4764129805f233e02148fc860f0fe208d495c82bd057e4474924875b0eae48d492685ab2289460603d917b8ff641e412b91d922e3191c9e0516f8ff641e421e9227089a43dc35b924104ae09648ec919f00f2402e9e085d504650ad63fd9079056a467c12991d904b24904407863b248a402c9e050bb8ff6064c83c500ba1ee020485d42b58ff641e48fc82b523b2095c8459240856b402c80382b485cb020403c9217089a43da15ad16f04664d442ea85d7056a4f0400c824b04420b9419b516f857608ba8b2d2910729455e46488e6a28f186411a51278a661392885c1670211) (ReplayFast.packedGroup 6 0x5142a29c0c925191efe2b585950f7e16faa28c353249d513e349828ca89b03240f1544b8f664f5a92dc69324b61e7aa24c84f050d511e322824aa88b0984069828ca827504c49d544386d616443ce54418b2a16f2a1fc85f055d50f609781e0a87718541194859851a2164229543984c24242362c6c508f950de3638424a86b02344218276a867034c143543180fa2612a17c343052a089c1568c4b04f950b630a8230a8571c843d453ad86c6071c18e880110d621549d654299052215aa13c23b050d509623085690fa5508e13b8313055d505e427828ca4eb186430a878e8f1b1a0c3c6452d8562216c431808d117214b42494c7b8cee15843c24c7786a64a7a63ac56111d931ce1a981e498770cf461d888306f20c3c186827b0562312e42f88469877211442e941698571b549594b07987631cc625835b04c230ac583818b18ee31e4107927505462e6461d822718ea1ebc3db85b118f60d4c946935100061ac494f4c75844e0cf41bc8883108a24dc13a80af251a078c63d81310aae4fc463a4c7398ee31e41078b9918760cf42a885770af231cc63d86770f6e1e0c4a0888b283e312aa10c379061a0ac2a0fc33d2629507619e827aa837042c2484c7d87f2105a63bc7cd160e316e235851d0b812c1e9868b07042231e463e8c7b0ada0d4c94680c9249e30ec19e87cb18e6042c0578b0718761e2c94f866f0d9648d437786ed18ee316c63a84f108de156c24988cb119e21243f4941784f60c4c158540b8f92492263ed30d160e084463c8c3b282e31f42ae940a98fb506463e835f067a506c1a78c5b06f2220c49b93f12815506e19e90bb015e0324639867711da24f4424827b04c2312aa0cc56d282b1f0ca0a5417a61a2c1c1088c790ada1ebc3d98c7d282b165423585bea827232424954118fb623a2a07c35f0f35502e63a94058a264f2aa00c46322dd4ffe4a693fd919a4fd622c85b2a7e30d1c36a8780a7df467c26553eb8a3a4f2a9f4c29705914f9629f8432a7c3042c15953df8c264f6a9eec7e9119d4f661a092830f014f5e1bc92770f054f5694a82dea7a3460420953cd85be4ccc3cd53cb8f9a4e42959c34725661e029e4c61707594f16320824aa77f11dc08453b78f964e429dac205041230029d8c20915194eb616d81ed050d4d262c79348a7531cec3d453a18cde1e0a9cec47309c54e5e11d82dca72311ac2e0538987f2114a973d2e70865401623e9004a70f2154436537f927e23342d9534981a607ca986d30d041608145835343a69209da99fc29504764cee400932390aa0a2243ec76d0e120a5443e52eb8c860eea969c58d07f24a4a960c6930f394ace94582b0a5271e7445b8452a52304f4927525790fe2532924c6ef0f1511b62368874a48b21dc4a652419192123a91ac5930a0e16f2913c6ed0f1521f643e879ea42f1c243cd520f8686156c05b91f98232076a8ecc5130ace16f242cc8591175467e46c894ca30321fc49f517d8c3208c28b7c3ff0a9d459e0299166a2830144117511d8dfe0bda87bc60f04614346118822f0baa003c9e050bb8ada079a85ac1a3267d41e63079009808e08ca3ffc3d70ffd401602581490396077c2a748fd80ee495a3fdc6330481109608082a085cb4dc448888fc850701dc8be818884df17f401987ed0fd64b1c93188ef045624bc1a1826104d7189c02f892f21764f4a000c4250506033c00086890ff641e48029009094e476402f82e5233e00cc04387ed0fd64b1c93180df216a4e4492086270bfa23bc49793d3045609bc13590bb852a0d84364500b8c4e3bda364c7d710a20a3234fc07b11c50b9634f800105ca485c31f88e3254a142c805911d26f649243fd907900020a0c25391d90d9249042fc862700a2109491a865112164a749dc920f0c3608d415e8762a0171a7c1729217000218fc14192a50972238c3fd9079094e476402f84250062402c90790bb24820f4c8b792350112121c97550bb8ff641e401880010506129c8ec805f084a189c2fd84d1246a13548a0818f2675134601894030e2a1342805c69f05ca485c000863f05064a9425c88e30ff641e425391d900be10941e283c7244e48d40ce940325661fc2172c0010506129c8ec82e52482183c805911d23f242ec15f924904661fec83c803100be109402a9293241d42ee8fc87fb20f2402c88e803105ca490430780010506129c8ec805f084a08d402a920f0ea24b02251c48d0945402e17292410d93014494891f885cb1fec83c84250d9247e4172911d00a24dec15e9249046a17e480542e5a3f21b240008283094e47643fd907900be109401880890fda0b9415f92490bf24dda172c7fb20f200c494e82e5046a01349bf90b48d9347e43fd90790d920af40cc911c8d93062c85d91410d924c8c88e46c98d3e1fec83c80010506129c8ec805f084a014407f82350bea0f0a34fc7fb20f20a0c03b914103260a0c03d92170d3e49048fc8001094e476436487fb20f20a0c03d92170d3e49040078425046a17d4805c61b241e00d49bb46c98ff641e4319805f084a0af415f911d249200c42fc933a8d3f47e4007860f050601dc8a0823520160a0c03b807b084a1d6c1829388884b0a0c00084a7084a4762253c079124d109600087fb20f2095c92242838ff641e436491d9272e0a0c129869f00a2467a20dc6270ca1)) (q (ReplayFast.packedGroup 6 0x18cc8639381076a0b4476a84b9050503de1eb8e1d005e080c73e80f71132203c3fa8f2f00be39ce129808687af080c0718e7c8407073c0e88ea51c3a3ccc7978443087e3fec7ce83850c7e01d495a83d71fce025c015821d1e0a39cc12a82029e673a9470e86031e653dbe0ea8eb087a7204431d85430a9202041d792b5254a0f4c2724f3d887e3e72799c4431ff53c8e3508fe69d4b020c06780af08ae03c2739c0950136396e9e792b49c833cbc12b8fe69c574af41ca4b078bee095c327492983a2073449440d583a2073458380d5125301e406d40d58a76150c35886af160e16fc356869d01c638ac0e581cd01aa39047e08fb91f923c8c739802f0c42017ca5d85af1f62396c3098f3300f624a40298ea503aa08245c74929878e0e0c0e781d100564f3c9ef949b12513cce0e881cd1f26036c9b5800f0466000a72dd1451edd03562a681cb0a7603547248ff71e5616c4a5d82531dfe1854119805500a210bc7bc8ead081a075460540d5839a23b406a8e5b20263cf4310890d297610f47c785ad1f560f1c7f140d58b6252ec12b82591e6638d477186210c2a52141198f3700aa17e406a8f1c9c5714ec2a185bf039615247078e191c5637e46f385b1295a52ec12a8df50c2a521411994a11c4601547018def091a12d40ea8c12a977072c0e694b99766081461854ad83a2073447683f500f6036aa54c25500053cf67fb82571e7939ce7dc82571e450d362b2834d0f052c1e358869d0a8614ec35780f1160e16fc7398fc1089a3e4c1c2807529512c1e07885430d5e14ec2df8b06a953073c0e881cd11da025c04d892900552c1e0e68b0711da024404d94a91253072c0e6892912aa08444e14b078a9a073c0e5853b03a2073421788ed0122025c04d8b07005624a44d98459138524a61058928960f0734a56820b160d52de4248886a96b150c2a480810c8e4fec95292b5078e3fae1d784e49e173c2c12c8feaa9671c7c27054b18bba00aa55ac4bd156952be18181730e4e0bdaa56c1cb039a266ca55c209138d51c608b94708407072c0e689d112c2080c4ce54a9839e07441c180490055529e3dd878aa94b189448654a38dc209a2a50c1cf0396014415e81b302814c1e25193b91d5102ee98380baa93f005c2f9549da62212e4a4c549b8a060f022f3c5e70d0d4dae030936aa93301841da5497839e072c028814285870b0c0a4549587060e141f9549389ca4a92a48c6230ca10b961728086a91f08144fb53cf839e07449e74da98f2636a2a46c5df0d0d522e0e688ec9ddf10441ca4e039c0601540248df49c07380c0238eeea9130ba49b251458bf64512a43c79f05a60a2237dc57106a21bea3ecc4bb0fb24eaaa42c2bf0461520e33e86810be552061c4838509c551fe3e383530af24ed494f86e10df151f62b980ab0146153c19381e6a8f74a3402593b0a8f305dc0bd802a98fb155463e46f98cfe19ec2f946e98dd21be42f9547786da166c0be81fca8eb4a342bc8353249e012c1d893310cfe1e3aa30c36d02d607e2a2dc59b02da07eaa28c451261b1f9446b51298b3605b40fe4b6986d21a4c92f430b86da05e40fc427d8d0610d213cc27d061609e25b3c50328b52c1e4c5820912bd24a64ad8209130d23b65838929041244a4a028929160e081c9868b6927622db41049129126203245b28b2b067a2d9c2b6924f069e2d3436a8c7b127a22ac49a86770ac21dac057945128c223b25b4d45102162c1c103892916ce4c34104912928ea23b6583820712524c3410491290ada2d941fc858f1656071c91a8b6908de11ac2ad856d0b7e17042ca84ed16de1db443b8879127e231424986cb276a2db43d988eca8eb15b423180c928e716fc29f8433085e014c9ef54718aba1b543c2931922bd5146583892904121f3489453b586a61e2a945c5072795457e23784f1092544a61038b6a92532c1c9f593b5041233f419e91292516358449480af019203146d29147196e089c8af80df1a6e034c860515f8d961d341818d83052a0abc430885f109224ec13e8c7b0cde36cc63bc57918ed24a665b94671b5a4a346d9855d0d960cf48af82271b4a15dc23281e3021604b449482b30862217c337893b0f094ec62bc9450a5171b2c19e834f025e50f492780af019215e4a388da4a2534ed49d8820919fa0cf489480af01923694945942328e336cc33b8c7b127a212469b946f867a518a945c209251636cca11c57906a61f1c3c5528b841203246d280c5017e2a2433b928b1b5a07940988573069e358428c84b1096611dc124880b075a00ac32d808f037201f465b82272653410c8c9825722954a2e33b820906ba071c36a8d61069e04bc18282c905960a4c112876b067a50d41308d36a25333f48948da5196e457e9468db30cee519c6d6833d22be07841a78d610daa089c63d893b127a217c4249422a2bf0cf4085812f1ac21b541138c7b25160aca894d4671b5a4a346d98cfd031610042bb846503c604b4097822f196e358411386d522be424c00181a5035e116c89490472652230402e87f5010951b62f386fca8d715e41a987c7253d51562bc9454a8d31c7c2cc87a8a8cf04c4882543d869e50f2a32c55526fe23b2a31c26104f551860e3858f07f221e42418418a8bf02bc078545d88de21e2a2dc131095d51660b881bea8af25243cd5455825e) (q (ReplayFast.packedGroup 6 0x38407b86ad1ea5055e10294aa8287266c10789fa81ef3bac12a8f1881c3011ca1d40b181d20352050c0a11f7a03dc0a18f7d01623c14304948b01423ef40708f9d03de4dc4488815707ca3f9c12c934682af050c7be948b03de1fb494e87eb262203847ce80831fa2055c1f941ef81c23e7403081431efa02c47828041010e021412c8f591fce1d6c0cf8fd082af4ee49e1815681c3050c7be80b11e0a0104a4580a11f7a0f341e78fd11fce09640f780e103ef067c04440e181c23ac40588f0501423ef4a4583cf1fce09641e68fd10106050c7be86090082072c3f69371253a4b1c48893b9281a08aca48900108fe0a8c8038145291602847de83cd25da1cec0df41ef81423ef402d81ee81c302c478280a11f7a522c1e78fe704b20f347e881431efa1824020819d1dea502444c40b182863df4a4580a11f7a0384007804700a2387475880b11f3a0f341e78fd11fce24ac44c87f5086e45c479740b181c2014475880471c3a00b40a18f7d00c207dc7e8827f0946400416187eb26220e5c47880b0872f0384a4580a11f7a07dc7e883e51fce011c70e862505861fac98894990972003c0e781cd1daa06040d68f588587522c0508fbd03ee3f441f280e1008e387403080511d6200b40e68087010a39040c5818f1eb2522476a427fa91602847de81f71fa20f947f3862501c2011c70e806100a23ac4016800f039e0734447889926221fd4a4c84b9010a062c0c781811da907de07080471c3a01840288eb1005a067404280e12916011c1d9814309da0fcc7be80511d62121c70e819d00c200b43f6929d094609fc80040e183ee4deca4580e11fce02847de83e51fa20f3c7ce83e91c3a01840fb8eb1033a050c7be848704ff1cdc3ec800083ef02847de948b01c23f9c1f48e1d079e3e740a18f7d07ca3f443078325066640049dc888f26224f0c80381f7046a1d1416441f7a71a3d62070c21d02863df4a4580a11f7a073c2a1853b0a9207440708e1d07ce0f447e88f9d03ee4004256848504fe525c04981a300563b54a408ab484ff02847de948b01c238741f38fd103ee050c7be83d11f3a18942fd821d039e0c9419981d1039a3ac401f8ef5111e4c440b08ed500e200ac2ed8235059206a4180817e83ef038470e92f91eb103860a18f7d0bf6192410e948b01423ef40e781cb03a200d40708f9d070a0f34087802b1fa2390402c807f09a23b54758819701121fb494e940d277211fc161900081c3050c041864929160ecc1f980e11c823d64a508eb103ee3fec22683de840718649b041f782863df4493864100fa092c3f98ed505a2000407a818f26f9038631281431efa17ec070864d01423ef40f7c0e71cf903860508fbd1c9a07bc0708e7c83df050c7be80a11bba070c0308035010e1fb43f5844b088e4a7498892ff2931050e0508fbd028603b4726414381423ef4a4583c51f3a0f7470e806107b63f9c31283d91fa2073c2a1853b0a9207440a18f05259e015430d81ef1d62080c720807900fa3d6473e8ed509c64d8425e81f7200212c42448ab0840702847de948b07ba38741ec8fd103de3ac40ce81431e0a186c02a81d1039e4b3c01783c51f3a01841ed8fe70c4a073404487eb26e2498c9888911293205849f984b91daa400403e8f2f218e0b449b081c1030507be0a18f050c36015411a82bd1eb1050e0508fbd29160f7470e802f03de3ac402980a11f7a522c1ee8e1d005e07bc75883db1fce09642fe83c51f3a072c0a1900127e6242c9a69377258e3b540c583970455050e0f78eb101423ef4a4583dd1c3a0f6c7f382590bfa0f147ce81cf039612ac0a1818b26ed07be0508fbd29160f7470e83db1fce09642fe83c51f3a0f647e8819d26ed03de0778e1c81631ce480340a1840639f479e80a10162393402780f7079601d472d4157a0021cdc80340f781420e0c0588e4d009e03dc0878f2f1c3a0f4c1018e7d00b6055c78280331bba070c043907f04fe3c8c7fd410f839e074410f8081005502861018e7d1e7a055c7828f7d0c1201041bd84570a76153421682031cfa08540588e4d1bba070c0e581d101d2387402d83d3010e20c43f687ef253a4b1c41680cd21725034115804b0812100c1a18eb109060a9408b8119021e4bd4050909104f607bc42182130b4a21e21e9c1571e0a094c12c8f2f1fce0f4c7ac48318c120104418930e87af244480540f79f3a03dc101c0b101be39320abc0b11c9a115c026854d039614ec0e880cd105e10b207bc43f1cf902c61018e7d016224a479740b187ae387402f823901ee00bc1018e7d016239047ac938d1d62055c03d80771f3a3b540c780850fd64c444788745200d055e07b938d1d62183c1eb8e1d005e073c0e892cf1efa066404287ed253a128ca429000816303dc10e83d71c3a080c73e84570a9a14ec0578433039e072c0e880b1259e3df42068a15175a00ac0288f6e816300bc02f80870fd64c4493187ed042e153429d80af0866072c0e6807b00ee3e7476a837d0c66431c1da815902ae30b45c780b125e93a9628a83f481ef0f5c70e802f040637740e18f0501ee3f9c12c85fd1d4a3cbc02f92db04de021a752c20307bf24a473e40f7840639f407b880f1e5d03de78280f71efa0f5c70e825307ae387402f802f040639f40e680870fd6498c98888ed039a0f241ef8f9d1fa2) (ReplayFast.packedGroup 6 0xa0416e4e15819e0802707cbd71c1308ec5d94e0380fa4f026fec59d24cd28c60938139005506061b782970cba1f0458393530e4228c43b286f70d2a1a5c1c982f505ee147c0589325005206026fcc46f066537d624691869be70d6c1ae8c5291f723ec03c91029bdf2e0c0ac8b0e9bd70cc419182c69bcf048c0154ddd83fa4a040c2415196be365c0a88c6c98fb0a6c13443cf879e128a63dc2c7059201441194b67946e28ec2f94b0785361b949784acb8a3e1d8a55ac5610aca302a558c299005528c6379875e8a8b15bc1cd854509591cbea0b88168e571cbc39549199232003c02492a507e927be1ae835918d926ee026908a93370d6c1ac8d2e92670e0c1c283ec925f013c1d849298042061248cc3f722fe0fb248ac0a9044123c62ce83710f591cae39585f2884f15cc21348a18d120ef241dc84928dd14c61a785308a8b15142164831826e12ca392c6cd12051c6e38d87250be520be43f884a905b0d3c92748078c4e2c1a401c1cb28f9194e0088652872f15fc1cb41ef810207ba3fdc62103211fbe2fc949081ef181c07b47dd868e51c23ecc47316cd1f3e22c8c7c84fb15d413e479984b24daa36ec05f25e51b0e01f8ef481fb072407e4471870211c2330c7710cc10dae2c8836a88470d94211431786a20c5a050c2110141193603687fa8b9f1864a4245a58aba4fc2251c03f0945153603890b48a930d2c63d45318ae64a42268c05322d90ae603588f0832b0ae40ca411f8c2e047a255c055105d112e2bc93b4888f0f8c97b44378102245211bc055046d109e92781e701464aa21b5c36b0f35108e2c49216883b1c6c392948287d316541b787a887cb0324a3343df8e420bda1eec7c107790f667238e450a9d0b4e4a1879d0f3214a4169808c878b23b41b882e2875f0d3c0f2439789de49ea1c9c59d06e21ea2199c3f90ab614c2192c16b06da0bca18bc6ef0f110b8e92a88ec85c31c7c3b042c38aee079a13fc71d278d09461b8859d077a1ea434b93c684030dc4100421b883a109c2a74219806a17ec9bb86250bf64d1c01a890b12124a74988940d09e252620f8c2e3061a0b820f7c647254a166c0e8c25103f9070e18b8315118506762c3846f28a213220cac1010d85063e02f892e82bf17ec44b93b882ab4a7496388a0823f014c1c9411d87c624ca087c07101fe068c0c240f7855608aa07ad39f0481035621f8e808163007c99540a183960734031c20f04122b92018c04d2875003605086ad001900b6028943a801b028406a80b1039e07340f78031044a1854a1d8051009a5214007802d00aa08c4151800d00c6380c70c8e151bde388c2fd8ef5090e225440392b91242047436e8df30d7a389c176817f0312062c962406380c603dc7568e491fde03d47bc40f784ae38d474b8f371e3a03d69dc819d090e047a031cfcd04ae3c9a006c0a10062185411882a303de521406a943b00aa0144259802d001e013411280b10a860cb42a4810f12520ebc49387ad09ca018c07b800d1cee39847428e6b01ea4ee207bced31d923a347678edb1db217ec9cd84870d7a4f9a006c05b001a3dd47548fdb031e4eec983400d801a12fc7f98f891d7a17ec9cd80f592320472006c1c3039607340068219043628c44dd89ef15960d240f8876d2869003607a8ebd001a395a07ac05b0966073407a8ead1d723a7c718862327721214033837b013e226464481550fbd03d60068e531c764ee435e83ce801b065c02d809f001a3e0c2e792e90109018e2a1854909ca00b47018e151bde379c6f98deb1c4e0dec08e848701ea027c03184bf10062ac43e7403183de035405880f7006224a46f5815f1c2a043c6f983af1c4e12fc2a1854909ca087c0e781d1039a07b40ca8b0d13ea06e4015830300a64974476415f816203dc018892901021ac413f403181aa07bc05880f7021e0e5c018815f01023e6403c83c5089a1a74785415f81aa07bc05880f7021e0e5c0188eff00663f340cb805d0a8615241d78ff309ca057c98893c325463e62087c1cf0a8615240e6807d280e0ba49fd84e1031100c606a8259016203dc0f782c30062003c4938f0b021e52d4779410f887a113400180e71cc500c602e80d504b23bf405880f703de0b0c1928e93033a00c41c1854d0a8614ec2a4810f01f2189441d8160864b184c1c18efd043e15340e785430a7615240e88053021e00ac07c807d0c4a3b0c0cb84bd02c2227c95c92cd27be0ec421183f4858703dc2a185490586020432393fb075e524a161c1cd07e623b20f7c0b103de0b0c6fe41ef816250ec35881ef001e249c49483dc81ab02c4192833301aa0f6430a943b00a208c4164874f03de24a41ef41ef83de37f21efc6b107b250ec00780d5124e0f767ae8f4d0886399a1ecc0d5016237f406a86ad058509fe7078e09087e37aa06ac6b10162072c0e8827f001e50ec35680d501ee522c066842b01020fc213fc27f2876013406a427f8eb609fa1e9c0db01e109fe35880b101ee4f048d193cf016203dc49480f12916013c1f840f784fe03dc70c43d18ea61d643c543cf8fba1b721e2ce7904b2398a1cbced304b23b0a161cf5304b23baa13fc27f1e56094c77f427f84ae096477141ef9ea6095c78c40f79bf209546fa40b18162073407b86031eba23b40f78f490d6210f47a641ef870a025c08740f78162))))) (q (q (q (ReplayFast.packedGroup 6 0x13c1d6442b885624baa1fc88306f150ae2ea83c0a82f04bc0e054118af21e3a28bc51707e9502628f83f488ef0fc41c1839d0be50a6623b8298a7e31854343510b88f6442a77ccc7517b10ea612483a91df2185c165460b8c16183c16343aba7be0eaa9f3d3e716fe13cc6e653e789ea13bc5c253e58ab215542a98c06953715542a98a9aa7bf0d3c09c804f03c1179e2ec85e6a79f0d3c72282c9058e087451841d18c8a501c0e853c7875a00542f951c59882324c33b8c80920f031c01542998532241a8d7c5dd0bd61a1a885c299221546262ea948ca2b323c41b8883903f92e3e104820f171d06260918188a28708241078996982b155c2ac855318294196a5883b09bcf012c6f350598412083c5cd40638422018a497c613125d41362088cfaa0970cfc19e8341178d40f6826903d04aa0964825503da07a095c8a1504da2b246bc1299058a0834194820825504b24132820d04104ae4522832d18920ca094c8e24a3d867a0d0451e53bb869e072c558d28715620cda161c0c90585279e49b8c7485bb0d6416e49d793ce275c63a8a00a72f0d849cb53b58aae15542a98dbca74315fc2634929803224a27fdc01b001e05220f9c58b02b207ca371c6e31ff545b62b8916ca2c345743c99160a73f0d7c1ae8c98a7370984144538b895650b49c0d35108614df62b886e70f154dde14a87d682a34d448a081e0829f053c0a847d98ae61f626f7c105066d053e0a78deea4e3008414e9270a6d715cc25750df86e2072c3ba8353250e3c6286bc12d03c10bbe1b88edb28d20612082c2ef0209409e86090df04b2409a363d0d72182095486f420384061864a4f42a18dd61e22082c1050d8e0a82999c29504c20d84146885310d60b7a8fcc22719a13ee61b287091f724ccc9cb4247848e0be21a2c3450abe47e277dc9851df601f40db5361838a071c5d053598ae212b29a6c94708de21d299ac0cf28c13b0e7618378a657184437e40cb8aee04b4065530fa4c2108a983c34125ff169493bd27726294bde0ac90b4a5eb0d947dc52f390ba0ab292ec11124b94ba68be942d0f114b6e057928ca59f0cec15840cb8196078a966c3410f054b1608b915e8faf09841a187d6a5830d1c3c252bda76251ec0a342a7908a1f5c153827680af0e9c02b52498e3e4922951c28d10b2214429487d6a5270a548bf5291852a0aba93dc7b3192d49be1b28fb90e12054c99a4fb98b123ee2881c10b2205497608b8c12a4b7143c39387649f833f045695007a00e35e2913c571244d494e0a990b4a49314049c552178d061e1a8cfc14d0dfe4a128c3c35906be367a8bfd43f06391a162ba8684a0271bb480946858d0a45d63758786a2e318e42f9516d8dda1e1a8a3c85f06390a961528274a28b146425651038d963d4a85cc7c11db542d61b28709266a108a03cd46102d601e4192428f853e1b8c23a428b851e0c3c14550758e4e05cc48f91a31e1541563378430a0931a841de50138a321d82803c7b31af5400605784309ff71bc42f94ff7809a451a36fc35124911b6e29f92548b8b1b7c2e286da9fe70cf413b413f874e04fc9534fef8a3e0fda7f3cfbd008e0b127c7c12f1f1e50f27f1ce250efa387a7edc43f21c53f461c584189f9b1ecc689414f82a6053c6484fc98f662b727e0c7b315b13ef61628f83046539de28f8e769f731c243cf44ff88e613fc2b7839b095905e60bc8175005519ae1a886ef294d02a6054866a9f631ecc64c4f198af2072c63b8f190cc60ef27d5c6ef0f76112a7ced19f098d3e6623d854e9d930db47644f9395462a9c0154f8f9f064e641624f8986de50aa7c1c2c50c320b227bec3f910b13de66e287b31b8d3dd6377844a9edf0b1c30a8c7a9ebb163492d42d384f64244425852f10fe105a11fc369109e0b4a11ec23f047a5042723ce4704e93d6613082749ea714049294e478216391a295c58725422344265c4530a56132a7a6c51f0cba1d9a7a4c6891c453cf63d98d5480f301e417b4f37a8520a1a799c6970f4d39f634a8e7c9e5f151c29c84ae9e5707040db850f03113c9e2ce927e9e47094c84c4f1d8b1a4a4a78cc77307260ef42ce863d029531f623c87190dca31f2785c50f09cd3c160fe807724a93ae675c905480f3191403c93c09dff11f42a74efd90ce205a77ac2970e420bd2779c6890f553bae03881849dc74f14a2387a69db71c841c94ed9890a478276ac4f124f53b4e42788671d9f0a243c982dc9d931c9c0be82f69d8722044a18e5a8e0f1c0c38387d122e93af6a2393b3130a01f42734eb9a092095483a4eb182a61c240f8417b82f607ea756c28706260b6a47dc59d06e223ea754c4a705e9398e7318d9c9d3f16741de839303fa495434486ff029a033c9374e9786821e02749c6ef28453a361a886ef062e19fc63d4e8586a21f1c3c64e81867e0cf45e24e7d8cfa4b9273cc6f5026e0b2a73bc65d07e939ae337827a84a30ef434a8250829749fc0a54e67819e0a1a731cccf0476354a730c6890dfe23c272dc58d2581395e03780770371394e0d681fc9c9b05c41dc84e69c93147c0de4e47844a0b2a722c2231561390649b93a09c7714cc9f242d385a60a22565c65d1595056e0b4815a9c6b098413b472f84c21cba718c371019e440a713c6f30595388e3e093529c3b058c9df4e198a0611cc9ac42818626) (ReplayFast.packedGroup 6 0x6b49ca44838ea618bc70b9339035a1a8c2fd8b4d08fe022c9908e251d7600d424584830c96242c484929d26224c246f0862f08ae1da42a0832f0eea526425c84c307f2148443a85b71166406c1718199019e3b445b7532188fe17ec317848d0c9624249888df1293212e49ca4ed18f26114a5a6c6a30bf6385c0d693390ea618bc1be85390a8e2d3492684b51da238946f890d3912e128a768d3bd272a52744474b4d8bf6175430a8809169a38948018f39277a4a3c4034b4d8bf61af4325890b253a4cb45a6940d07221b5c8698e1e8d471adc70b81ad26721d4c317837d0a72151c7f88e1b0c0a1af4768888f112a4c44490949909724c849ca84b5249a175430a88091fd23cb410b87d10cbe3fb43518ff90efa1b5a9cac46b0a414c8623f848d01163aba768c60509464ef4757847f0115385e2a0832f09b11cf631786b71f9e3ddc2fd873d1da24e5415c473d9eee1adc7e780870e7a385c01a85fb29424c841ca86b10d4e4a747e98fd9294f242c3fd54a18a820ecc37f854709c218bc3ba9305197632d4484870924c6431c65682e91e514c862a585410a72151c12b8f2910121ac42ea84479fa64e6499040878dfe1adc04386b90ec9021e0438446a8a3111443c44478d6e1a9c7f686b7089a039c73d40879e8a18bc2fd80870c96242c484929d26220ae476393391bfe00d412b86b126123c6c7ad8411088e38e2043c62f260a2424488931126e20ae47639339010e37fa233ccbb08ce3342a07c541065e0f9c99c84d8810f018401a8086a8171a9c7c0473d808e3ddc2fd862f0a72151c97c84ad1fba192c4858909253a4c4425182b91d563b4415e873ca673011c1f3936ea49b0144926532188220f62961cf911fca4ee480d46598cb217ca95fc54b0a7210bc018842c9ce339c42218fa09d0710f474152b78d6e3e6a94dc6b91c59480610e860f123523763bb87750c8623728ffd28f094547c67aa8f451ec237d474e51e787ee4ad28b8cb6d16ca19dc595513b806a010a871c7790eee0e14a284725922e1c9433c44d789ae0bc2869c671000a240a7fbc91d1fb74a3c5a642f18eee1dd432282f10e653d967bb87391f15022e028808a9c57135495b4b4d8bf64ef23f8c7790eea1fc248dc7790eee0e148b848e58d721d9a46fc02f0bee3bba46ec4d30e652266031891b1123081c1058ba08fff3c940368f948fe318fc34c473d83464ce239bc5ff090a102c1c846338bf617e47c244f988161804715845a89ef1ed4a0744db857a4d4207ac62701e913660fe88ec89370d442b5940a888f013411985d51c05107e15f8ff687c701c40228890877709c41428a2284370324218405d889a48aa02ac4f70e8a1cdc39e92010e8647c432d805520ba0f8c472805d227601c4223840107c6012404e8465031647b42d684fd08b622f4470405d8e7a1d1427b805520ba04748f3865b0e8647c439b920107c62394223804900ba01bc8718465087e47b202ec09d0316434c31984d9237101563a1873d0e8a47c446f913b032e017410d90a1005e02143a1873d0e8a47c446f913b00aa479c25e819709ee1cdc900865b0fd61fc498892b9264e058427c91b90c5623948ff83db23da129c7ed421b8e7a1d1402a91e709ee4c848f68fdb0e7a1d1427b874323e2237c89d805523ce12f439b92010cb61974472889911ba4c449938161237218ac25391fe80ab1cf43a287ff0e7a1d0c31b87370e8a196c27b88df0792020c8f8913b032e01549618457169a4f6c7b28f670436107c1dd929a843713dc32d83c90e7a1d0c39b87450106237c8f8913b032e01549ed863725862d3424d856f1eca3d9c95f821b0777136c1dd52bf8cb618dc21992eb257e0fec38c80b0969b020c8f8913b032e01549ed856f1ea60eea02ad20100a6015416581bd222e458c1558b4c91cb11fc24493db00a6445a46fc4f70e8a1cf446f91e7079220e246fc4f70e8a1cdc39e92010e8647c432d88df08fe122488b80530cba4f6a46fc73d0e8a018427b874323e2528447287f5033e237c850932123da10fc06f90e2a9431d0c39e874523e2067c27e85ad0ffd39ce0198e7291bf00bc0424899832e12f427c44f78e7a1d148f0874323e21cdc90084f720ba4ee444c87f5006a237c89d819700ba021246fc73d0e8a1adc8f6874309ee237c97683ee9db3235426748df9072237a27bc73d0e6e1d143a191f11db2478490084f70fff1adc8f644f789ee12e43ff88dfa3ce10f435091fe89ef237c2d684f691bf181446f929d07224c5c205840d008247ec850803122c54c9e3199326a93f0dc40fe4ed99db24802a4dc839086e0bca3eac7d50005525e82d915b04a646c2a4ac56f0959524e21b87272765494e14a9252a91b1a0ca09548b844e000aa42c7c70f0d504e3e3916ca70b19641f64f198b4a1b54a094ef5849626142ea93849cb70d4c78c465386023bd20c0c30103010d8e0e5865283e70d8c0f94e1d824a387255ac557156903de1b48e5a807b00f407b426b84ae09aa137c25704dd0f0e03683c2a67f0d8499f487d86ca21f20aec07702b90f0626a83c09a670d7c1ad83591a6552061639301058951f6108895aa0cb525483283f695072a1c2778a829cf30c1473c40198032003c066510b8246442a2c2c5830b0a15fc64a54718c2e0ec21e0c07f0781514632385f2925f)) (q (ReplayFast.packedGroup 6 0x286436c848b1fd11b663bc8777043a00c430a86591c95120e08583270a7202bc20681e9197a2eb424681190226329c58c83051ec1111e0168087257e0394a52891d23fe24ca072c6190e9e0394a5284472732393a223c7790ee61a1a072c7790ee61a1c7f44091810e4afc36c84590a2a144c65b402d810e4afc29c854701ca4dec04884ad005a111c20686d8888f00b4072937b0a8e14e404884ad010e4afc3f5937b1266237c23f84470a2a120a223c4471c3e3fdc7f44447806237a42238e4a9267400c0188e5491bf122c3f5c40b0db100b6072937b010e151c29c8091095a4afc0168fbf0fd6390c326c0e90c991fae20886d98a2a32c2223cfdb27e502460728051010e4afc1d98091088e1b6472187eb07e232c4208943b1f7d1fae9bd8fc500a21de43bb821d0c1e50ec7df84110d461cf650a86588db3021c018864d1f7d1a8e3b98cb3197212143be8fb50eaa3f2a326c087257e0ecc3b993990c1e0fc4302ccb9196219dc64e44478122021c22380e91c85111e0488087257e03940168fbf26f63f14302841108ce32c494e844712160fac48e8fba8c670c9c29c82bd035e051407481e68ba319741f6446780763bba048c0e50122102c206848b08cd16de30787790eee087480185b70be618d421e8ffc8b6f284450c83eb090a3f4a245c60f2732393c34d843d1ca1119e206840b0b6e119c659838f0906122c7258de900c24b7448e448b80623d6a241c541065e0f8c26c4467881610342db808707660fc471c803101ba0f9e21f8e7e8123039404392bf197a16dc0728447010e4afc50a8773198632c49bd805107661de43bb821d08ce1b54653851b0a3e330458c820d175a02441f383f081232854193853901224f3c05f81e688cf03949bd8f60888f021c95f8a1519620ecc3bc8777043a0fb41f3c60f0cb1039604392bf07663a9c1f38cb1088e039465e84671d560fbc24292f91d75119e3b98cb10eea1d6428d93551d81111e0438ea70a72151c25a8f2f0c32119a1f3c40b081a3acc0188e3281cb021c95f8ea707ce0394755844708cf1d3c75794a5273238ca223c0871d4e0ecc3bc8777064e1dcc19a821d1d760b242618235002e011c2f983f1087a18d475b43e7864e14e43b983350a8e185430c8f831d663aec25a840b197a330c36a8ca681cb021c1d983270ee60cd410e84ed1e5e039430c860f1f063aec1f684c281cb13b41d987790eee15042a380e509c23afc25d8a1b196a03ae9c285f281cb13b475387790eee10f475b863d0be6284432e8932810f1dd404384ed07ce111c31280eb26f63cbc07285fb260a244c48492632622058474784831d7e501c74c806d0486090499382d109720adc75b869308ce13bc665448389da0ecc2a085470dfe12ec2708469196903960758619010e4dec10e86b707ce3a8424184690a820cbc07282e2890713b41d983f31c0a0184a0187eb262219349e18f8a81d7111c31283e7010e13b435b83b30a721dcc2a384ad0c66122c7c2865112124c440b08ecd0906122475080eb07e6130c15e8f44890713b42a38539095a120a245c08709da151c29c84ad088e0f9c35b83b30432120c242848a888f0f9c04384ed0d6e0ecc29c85471ef6111c2568ff1090a120e65980ef07e5111e35b808709da1ddc3b9848287cf021c27686b70eee1dcc1f38447090718649bd8f2f0dfa0afc7aa44478d6e0f9c7bd80ef1c36021c27683b307e614e43b98547095a3fc424293b91b5e223c98893c31fea3d543a0848287cf1894077808707ce381412b8f1f0d4e1ac47c08f7f0ff6242498893c302c23e2ca038ecc87cf189435b808709da0ecc07783f30eee1dcc1f384470c324dec26bc2bf1e5e1bf2223c6b1010e189407784472006057c70f444781de021c27685470a7212b435b83b307e61dcc35384471c4a12146d78fe32535111e223900f0ff6242c94e88df089a395406f8e86888f18940af43e79bfe1ac47ad83e702be3d821f3c4ed0a9614e430c937b27323cbc74e84351c72121c2088da281d7011c193853903464c0c07581e681171ae43ae408781163d4404384d707ce111c35185f90c4a022c7b386b11eb61df4325890b122e4a74996873d1c0a128c6f88051169a19e42e886d9054608ba5a6c41101da37a239ec6a301163d1446f80ed1c71021e04580870e79135e045808709ae1cf639f8f6289af0cbc04586a3088e1b2c35b85410ee61d7c35880ef1ece37fc7ad84d90efa135c65c82571e351a8e04586b71ea9111e04386b7088e3f3c7f887391fe9111e04384470bf63d94319444781161cf4485929d088e1a8c7b0464da4c61de43bb8775142232ec2f986450c7a3c7c7c086930c99111e7bb8fdd0c324dec755803f072a152c2a085390a8e1ac4223473d8c4a192a351c08b010e1ce47b1448b81de3892045c08709161d4c0458747202d022e2458753010e1adc3518ff51f161894319940f1c52192c485929d09464ef475f847f0366022c2348e168d471d1c245c0870d6e3f3c7f086250e763f747bb8fcf09163aac2dbc2bd2281130e65c8cb30daa3292245c5fb21a5021e234808689073fe43be81ad8d623fa2043c0870c5e1adc29c85470e7a1d4c2418f7b1f0a18cc32586bd12162424996931105723b3499c8e05293206b423f84b50dae493430a8f7f0efa1d647c841ad8972) (q (ReplayFast.packedGroup 6 0x3e847d38f210cbe1af410b87d080cf022c9008f55010e019c900808b02be3fb432f8f7b0c0203947f883cd1f9e4ee42428893112a219449086b91ff21df433c85c508220a8c9a88e4a879b150419783cd125a13620afc6a7010d022e043808b2816022c043815f01de1a9c710415f8116021c0af802d0d4e3e820afc08b010e019c1f380e50d4e403c01a837b0bee1dcc3ba841f1e6a085c313825700be201c0af890b12123f6494e9263079a1d1c98493d3197232ec80886710e0d107e9d982d105d6404431186bd0c96057c4848fd9124a0f3438984b9086d0f9e04580870d4e3d7a045c08701160f9c03394a7253a134c20f8f451ea23d84495937b1d39134e043808b09a61b2c32488e489a7021c03383e70116529c94e841f879a019c2fb8541065e3d142338e3901be0b8a0d6c5f722ed022e1f380ef0c42019c2fb841f1216242494e926301ca06b40458e051c4a119c2518de909b637c2045c0e5253a019c2fb808b0dba3c7c79c8467094638dc26d8e988117019c94e80e50bee134c26b821704ae022c0c744d79e3e399423380df1c6d134e2fb84d281cb1ddc3b9861926f60392269cf851d0e119c06f8e5481174a74310865f0ee61dd4365808b0e8e1d04961877d0d26334a045c6cb253a17dc32484d30d7a240c50783cd0115134e7c58e8908ce037c72c441f8322019a1f3c62100ce17dc0168f6d1e96225c2338e3f083e4d447d182bd09463a8a1e7d29d294d06b62a085470c8e4ecc04093fb05d64ad495283cd09c9019e01680670d623e7a033d201035a1a9c19783350d623dfc7fe862101de387c01a8067079e0f341f380010e8e134ca4d88dc87cf1dd465d87930d7240321e7cf7f1fa6080c801937b12263aca101d26b262d019e35880ef1c3e00d43bc8777043a3d6c12b8f310c8e4ecc404820305a20bac76b900300020f3c1e68fd3097e019a1e7c6471012385a072c75309ad021e7b8802d1f2a48047dd85fb257e0c9c19a821d010e390c1ec8fbf08ce4a7448580e51f8a18649bd85cf22fa438c7f38f25100e3842072cf4f1ee217ec2088467253a242c1e783e70e8e03921f3c6cb1ee214e43b985471f6a12b42428dbc879f3dc42fd8467253a242c3be8fcb0e8203967e380d58c46192a043c02d1f2a48047dd8f71009a4d4411982a30c323f147a782bd1d4e17ec25183cf253a172c8bb402d810e039401680d51f7618942fd83e71f8a181472193511e9e0af49978ea68c0b021c95f80e5005a03547dd83d91f7e18942fd889708cd0f9e2e78f4e81ab021c95f83d90c1e00b4072808707661de43bb821d1f7e1a847e1862b0cbe03542f986370c763f1c79287ff07ce26ec721448b889a39d21f3c2170c020df4233888f26221f449d586bd1f6a1d3c7e240d5802e422a016c0d50d420394016840b081a021c95f83d91c9e037c1f3402d8916035401687790eea16dc302843f0c9a037c71b825701c637a2326ce651c5e095c0748dec8c0b392c06f843f1cf5122e06a80e5010e4afc1d987790ee61dd421f848b0d4a16dc3028fe91ff239ec796860108ce01b444793110d3218f47fa93ab1f9e3d543a980e31fe20fc43be8da68c0b111c07245b78c821a62245c08709074afc1ec40d5810e4afc3bc8773087a03549f88ffc888f189447540eb8cba29fa06ac43d01ca180420580d51c4200d41ca929d121603ac01a86b5202a16c427c40eb9fda18940c840d5887a152c2a085390a8e038c06a40e5810e3dc407280eb0d423dea1ecc7790ee64fc2075c0871ee200b421e843f1f0239bc2538f1f04ae038c70240918d323e02016c02d012238f4018864d1efd024601680911d424dec7c28051010e3dc495f877328763dfc2078cc30efa3e4435280e48123021c01692bf0ef21dcc04893f11efd024604392bf0ee6181401680911ef617dc31280870c9e242493183b30eee1dd41f683f101d6175430c83d91f16111c78f90c70a1624e2223c10b113647c21ecc02d01223dec2fb8625010e3dc43278909257e1dcc3ba844707b23c7c253843f1cdd03ae048808707660fc40168f7b0bee18943278909257e1dcc3ba80eb1f160f6422386031e3d111e988926306fa085c86393270e0a1c243e88cd30ce233121ecc0e51ee103ae01680871ee21de43bb821d01d617cc31e80e481d7021c0168f71257e285420793991c79039621e8f808123183c10e80e4805b021c95f87790eee087404880eb0c1e00b4205873d196100b6075860f012200b4043821d07b21d447a743d982161de43bb85390a8e12d47e286a3091a286432c40eb812200b401f810b010e4afc29c854701d6186425a83d90c4a111c6fa8fc4888f010c947891c87b33eec7f8840b091a32f2075c091005a00fc04383d9273203aa1ecc091010e4afc1d98fbb081632c480483f081d71804312864f12164a7402184671c85024604392bf0ef21dcc04893f11f7d03963bc8777088d0246016810b010e0ecc3bc8777043a024479780e50c320f6424184871966286407544838ef21ddc7e784478caa197450885f287b3152c2a085390a8e189448994a51fa600c41ec40e5805a042c0488f2f010e0ecc072864907da32cc243848d1fb90396016810b01223cbc04392bf0766120c499848d196628641f783ed0db216da048c02d010e4afc04880e5088e120c499848d1966) (ReplayFast.packedGroup 6 0x4a9a269c029002e0e0c1c4814902821bb42b89144822318dc319801f002e027432789c70c66134c28a81108c9f18dc327810b0c66262c55d811714ce0d3c07481e08c9f005c00f86370c66027408585150cad18de1c283830c6e193a32bc38307124daa088c6331316042c1c184d3022212cc37a8a668ca70d4c0f446378c66262c08585db002e18dc3a7875b151a145455d811714ce08cc1654637870a0e0c31b8a8c8c9f2a341f7c46907dd19361b891288c6f11a41f846338c1e18b628f8a8c8c3f15dca2646158dde0d4416443df852e0dbc1ef460f849a2a32300c601060629e41ac830514ce2a341c283830cba0fcc0d48605274a3f22302c34725061692300ca8d0bf7026c0e045d18ee6072c2bc927e8b97482420890aa8b8b2b5c33b8a3a89b7160426bc45928c9134e55d81131315128e35383bc89070dbc32944678b0613da20fd2ef0b6509361c2838308d209321f3c6fd0ecd0f660b684e2879f448c39943cd8dda0e0c1c49358849f166412743bf842225644d88399870a0e0c32e83958a3e026c1f943918a1e4d6a172c7c105dd0afe1c2838308d21742127c385071252ca126c09b07dd076604183f0835b11644be415f90420cca0abc5fb006a0e5438a82b48287180423340eb891a076420687f911260e62072c519096503562b385ba81232e3ca5c408b93ee034c527408782ae050a040c0412819019e322876280870584763403f887e3a0a016cf9b087a3fb2002c4ab00ce115c0028083005a480401f864701024ac4952850b07ed00fe01f802d24020014041806700863dec79680350c02102c10b8395111e3d540728ff10fe23fb4045862d010d022e73d84431fd9021e7bd860106f6115c03d87f11fda197c3e886bd1fea190c3a391e6808700fc00280670ef21dd40218f1f0c4e095c02f88071212498c9e98087081e38f49cc80df0baa39bc36e8090810f0b440169201000a020c0338457257e1dd46588cc507ee23747c587090a1632fa021c067007e001422b92bf081644ec94e890b100e3c6c07281910c46188479d8f350e8e06b201fc02d24020e1400287790eee08741e68f7f1fd200d401f8ffd0c7e17cc30c900300863cc4313825700be0b92021c3cd005a00fc0218ffc807f0f34016803f23463cc201fc3cd00ce00fc7bf840d1c9e00b49008fe9000a00d412b907f01be39fa01fc06708ae4afc127802d2402019c22b92bf007e001401a8083005a48040338457010e0fdc984929d121617ec0338457257e0f647ad874701aa0002043c02d240200140338457257e32c41ec8fe904ae4ac4798402d80ce115c95f802d010e0f647cf4087805a3db40438f9b00ce115c002808307e24afc3bc8775081644ec658929d04ae242c79085b70ff63e82043c02d1eda019c0438f9f0816001401a8601072a223c307837b0ef21ddc10e90f72116005c2f9815f1f460afc7a54087805a48047b6860f00ce115c95f87790eee1dd410e80310d3638fc3548fa1081a3eb407585f30c6e195c6d48fa6800b0014016920120f2382a002c06708ae4afc01680051eda382c1e68f9f01d238fc01d840b064e1504197853903ce13e4071925520b100160338457257e0014043808b07b2387a045c3cd011603a4727408b849a0efc04583cd0bf6019c034929d121601d4325862707223cc21e6c06708ae120a1dfc3850ef21ddc10e8f7f1f02185431f85f2849b019c22b92bf049a093e1ec8f7e849b188403385fb0c96242c94e806908ae4afc1ec8e4f01ba110c73f408b808e150419783d526de1362043c00500ce115c95f803f87b23fa2002c38500ce115c95f87790eee14e42a3821d000a022c01f8f7b1fda102c31f85f30c323fc41268fcf095a12147e784570a8214e42dd8086849b1504197824e807f1504197803f1f02093c10e87770ef20e1431f85f30c323e142fb85390a8e3ddc25686031e3e189c325890f25723d1403386331d4216b4244819b09f900fe023832f066a00fc9d983bf00ea0f54126809d26de06d417b43bf807e01d41c8c21d21c618649d98647254a1c442a0854727f63faa01fc067008e00fc1c88fd901d2394401d85ad09f10e4603a83d5013a06d47af403f80ce102c2fb838508ae4afc3bc87770a820cbc10e863f0be6186401f81ad049f0f5434f82e2835b3ce429c87730a8e12b479484851b7a1a943be8f40807f189c10e87770ef20e1431f85f30c3200fc44b9308807f00fc01d81ad112e0e4423f824f090a0f32127cf510c663aaa0d6c07507aa21cc0748e32811700141c280670ef21ddc10e8e1b1c42381431f85f30c3238940d68de901160644485929d094637c49a882bd1bfd022e0458e1a835b17dc034929d1216192c045c6271bf6010e0408926800b019c0028e1b1c0a18840458de9008601a2045c06701be110c6f6400580ce40242ea83bf000a038c2218e6e800b402430c808b0c420f540d68067000a093c94e8069079b03a472a424f879e1cda002c067081618842fb8fdd000a0e44021d29d03590016205837b0c4217dc32f87fb12164a7439280050085022e023823300ea175430c824f1fe2019c7bd840b0d1219bc22b92bf0a72151c7e784ad0d7612143e680878b5a36ea033c02d010e022c03383cd01de386a1e6d20101de382a033c08b010e00b403392b682bf187c31a86370c76)))) (q (q (ReplayFast.packedGroup 6 0x242c16080ff034a4a740aa8081009611fc99584f681631aac05886470c721a6c7a081f70d6638b234dd01d1ff23d042768edf097e0b64406869b0eb902c627686ab203a001478b85410a8e02c47fc85fd2922242493186d91dbe13949b484371e811b6635580b11ece1acc71681f710123d020fbc0051e2e40747fc85fd292200cc488937100be07da359cf670092433a058c7790eee183405892b48d571504197883909b11aa69588f408d374c04760464f8c7a1ddc3ba873309720ed22f1c90b083517462d68cb680df3d9c0028f1700de38b412c82531ff23d044088e1680df4f8c03a80ef00de3eb4295cfcb087e3a2a27bcf91201a001478b854b0a72397c21a82712099040e0819281063e493a1e6c33106460b121ccc01f178a08146214383844e09e2060c0170182241a186c017018a449213ed0fd2062063481d424f849e09f466484f3198d09f627a84f11999093e58d8b1f09de2c72126c01326c5037635586b30f1100a601480dd214e102c85140dd881e10449034029a43642b4206920a804b416464182051815007e104820f1721005e1e68025002e082400f89f5005223b200fc0250412093c186801713da193c2bf84ef01ba28143da801f0a560e0c127401f804a005c06e84b90ba2093a00bc01701ba007c3da8399152d007e00b80dd04fa1604127830d0c9e2a6c00f8ad11542116412685b311ea250c07b8a4a849b005c276824d1505007e06e801f0d362a5a00fc6a9002e160427b84230dfe007c1cc8a6a803f005c2f1801f060605ac9e082f88707005c1cc83828d532534466869b002e09f42c0824f061a193c54d8383150616ca127c69b079a093c01246a3a8364ec234dc399002d196646488a88be31b2ca11430d861a005a217c5890eda11bc2a985b311ea250c468879b0f2e131c1889450879b4fac00b4389928603da1c1c457070610ba1c3c4c520390afe337946a835b16543d240298a160afa00bc5f1004a1a6c1c48029002e06b49d88e93028e14541e641ad871206b422f8382835b084406e83870b0206b432c84ed057d1a6e10889768be300a400b93cb0a36144c4bb88ed041607342cb89b10be2241493f832f01be25120d6c211035919c63d88c748cb325f44b394651321195e75c863784a609648ea4633a0c6094c8e145f18ada17c2316d28918e9183e3e685be8c03157423781171e3117c69e5851b1361176e071800a8b8b3a4c95e442f88b229fa1c3c7b50f6e2b8a1c1c387070610ba295c52b0aae16cc47b89370412275a217c577085d14ae1048a00877f1d543a18392849f083c4d840dd81ba083c1df40dd8f8217c432785c507320c3412785db0b3a396c1de8393293e448c34486ff029a033c06e852b0f6e2a42295ca830b0229fc54384590a5623d42d9424f8a1e093a2edc399041227822e2c5db0b8917b6177949e8bb71f0433845c58f8200a400f85db1f120614104949f0b8917a6113800a8bb7167410485c58422257a269c7b71d2d0fb645885b2871308441078958870b0dc4a3441118d0631da06ec5570aaa2aaa012c0dd14ce0094319898b04163a4c4e340878dfe0db40b592c8804b00941c280dd14ce04441c18ad706820e244e385650416262c13e8ac5072a2aec23780870f0224ec464849309da183a1cac6f50a3220c21c4c0dd14ce2b5c2988abb0aba021c1c2865927b1021e01287af072a3f22012c0dd14ce04442f485db0052007c00b8025010e27ec1c4834f040e0b0c4c58f93025e0c142e283ec870b18cc1c28ad70d96262c1059423138d0e2606e8a67010e27eca2a8388870b037453381110bd2176c3bd83850f5e3f243be8395010e27ec327820713160c1409783ed8d0e44521cac029003e16741b881fd0c660bba1c2c3850706134c1f6839515190fb62f68533002e00a4012801f1316082c4e380dd14ce0d3c1618f9309a628ec63a8a8d1276204c234898b040e27ec088838507060fb41f884ed0106038c0fd814d034117b600b8029004a007c4c5820b138e0374533834f05863e4c3bd81e7147617140578c75127a2124a378a5289a719745464389840e262a06ec389138e082c4c580dd1576146430740dd8712271c105898b010e037456b82a30052005c23f81490c5a18021c4c0dd15ae0a8c08885e90bb600a400f80170bda00941c48abb0dfa1b5426981470c3e1a1c7c985c52235134e06e8ad707122aec36a855d022200a400f8017004a183c276850f158a11bc24988c91276193c96085c51f250e261c4830d13150e2651d85730396037456b820713f60e2456e8fc909a603dc52944d381ba2b5c4a3893718ea193c55343d981be079a1c4c7751e4d0c3609885190cad0a06186860481bb0374151863306a600a495e87c7244d03764e380870416262c13e80dd158909f61c283890a1e166c1ec40dd810e271c105898b0546134c31b833b022209f40ed881710ce037453c829505021eec2ce83710726467c0fe428194f2219c4a181c515ba1db41af92f50e1202341408a5281bb0c0ca30816b210a03740db427d815e271c2f485e30bb600a400f80170bda009413e8f93016e2d9a13ec387070609f2338d46906e20e14014801f07121f0437b85990e3e05fc275465986b6294a327c387070615dc232842f819210ba2e8c59f0ba118de1c183890ac6157c5538abb0a32) (ReplayFast.packedGroup 6 0xcd40398cad05e603fc47682e303ce3c1499b407385460204324802d00e61dd407a8cbb06be1dcc65c834101f6042c14a92b31ea237fc1bc86cb098622043b1813110ce1bfc58b8197250903ee040802d000a1dd407a8cbb0ee632e401e8327065e0cd41628ca501621b2c39a82f5195a0d943e68cb70aae4f6207ac0051dda095478d4081807a1ad40404035806a13e2058c0051dda3d841558e9c81130c340f34081805a3d52037c02b01460b8a035c05f1ce500b601e86b9007a01ac016874d007d00b6037803d005a1a9403580b1010203d402f80050ed203ec20d890b12122444963926326e2063c1b087411e26378c019822b11de022414a87d710d20b7c0cb87591fc103ee035803d005a1a9403780b101ea178c0ea81b500d600f401686a500de03d43138217258e03ec48141d5807a00b4352806b00de02c404080f505ae189c3b98775152a2a3c328890906820de493188810712063a0dac02d00d601bc05880810eea1c0c65d40fb807a00b4352806b00de02c407a87751976189c00287690ca22424488926326e2063c34682671e1a377c019822b11de0ad41a1826a81eb02c40028ee71e6a08542fe80f50c423bdc004890b0e823cec07d89030cbe06d207dc6bd0e9a3ce2058c00504ae0964773408180de01ac01e802d0d4a00140408f0d1e6a17f402f8242810301bc035803d000a03ec02f80b101021d0478940fb80d61884037802d007a001477380331dee242c48892c726e20ad407d8e37045206d63578f3081f700b406f8e6481eb001477380330c424d9a058c621000a017c9e9926312121fbc040874d1e1d02062fe824280df01cc035803d005a1a940028dfb1c4237dc31385fd04aa3bdc48592c700de37b406f80051bee37a411486af1c3d01ce2a0832f00e501be142806501e901ae0358541065e01bc70d807381c60b8a037c06b1f7600f401686a51fda00147808f2d04a601bc7e78fbb0a8214e42dd85d080df150419782e309b201dc21e8e2b1f3501b63eb8882807f00142fe85f91e1d00b601e86a500d64ac401692b1000a00fc0018f951f8601b412c8e1101c6122a036c77500d900fe958803f00de001421e8f0d0f323882037c0050a96150429c87750a8e382c07c8fa104b201b665d8693194100fe071803f1ce101864f38882805b00b47dd404180824b1c115929d010208541bd87730eea01843688db70d161f42035c757007b001478b8f6701623eb401e8ff900e601bc760806b1f2218240368fe50d86223c98880fb1e8206d499340fb9ece02c47d6803d1ff201cc0368fe500de3b040028f1700d63e4430486c3111e4c440ea8e2d090e151c29c84af102203ec44d8edf070e36aa0ead3c300aa4072036c03d03ee3fe2035c03d1ff23d9c3ad801701623eb401e8ff900e63d9c3068745203a18bc0378ec1000a3c5c3bc87770a82151c7f284e1097601ac542889f0be64d7431d8f4104a601b47168049219e3b7c16c93ec80e700f47fc80b11f5a3d9c03981b58e8a1d6c80e84bb1fc901ce01e8ff901623eb47b38cb500e64054315806b114620f407d8f4100da09043ba8693197503ee2a08547102213ac3a384e280d74c9c1da8f4100d6204476f4073802e00f47fc87790eee18d4506865b0be50186020929d258e020436a822a807b02c47d685410a8e01847f2803d203a138425d8cb5007a01840588fad1fca407425d85470a8213840028f17064e14e403782591d8238b40748e5f03d207545ff403d9ece001478b803d04aa09647a0889b1c5900f6039901501623eb40308fe51ece18940028f170bfa1cec328901b121624249639311007a05842268ec11dbe3a2c0d280ff05da01dc1e181851e8212e444d94991c5901ce0588fad00c23f943128f67000a3c5c3bb877500e63d0432080fb05d6226c39d87331c5a406c25c825929324e3c9f940fb802e1ddc3bc80b11f5a01847f280731e824c94320821f0c9215042a3901d09c212ec3ae86e30c2e36ac7c884871d8201bc65a4073800a3c5c2fe825500da01cc80e9491271e4eaa039c06d000a3c5c12a86250bfa106c121890905a24c44327406181623eb407d8e2d000a3c5c03985fd268e01840028f1700664b7207dc0b11f5a038c077852a80e73d9c0028f170a820cbc12a82591e8238b40718073036a027492a948909b102c60028f17016203ec7fc82550d5103ee058806f1d823d9c0028f17064e14e419a85470c721d4480d82cd055603ec7c884b5091a297c32d891a81f7005c76080051e2e406c1558335064e0b343bc87770a72151c306875b0be63f94258848914bd02c67b380b11fca03ec3ad8ff881f7150419784d901623f9407d86ab203a3d9c0028f17078217543a984d120363b043f792cb007903ee0588fe501f6080c4968ede84071504197814d09b103ee7e58f9101623f94355901d1bca1de43b487730eea32e465d8203196210242058403201a462434386ad193a0f04308869d1ff231d476f901b202a24fc35e87ef0f2a21dc48480fb090213042384203800a3c5c7c8860900821aac80e854b0a72100421686ad1ff2188c8b241f78eb63d9a058c6ab203a150419783350a8e13b40588edf09ca12fc21b8f4105fa0b646c040b181621aac80e81f721863fe20fbc0051e2e3e4430480411ece1ddc3b986230406244c982901b1d82)) (q (ReplayFast.packedGroup 6 0x2c605892e084930e541248e7884d71dac2ae8874834f165c0d3426780de31d2128c06f0b49091606b801684871cb4394803284830e24440422b8b321e9204cc56d2881024e04c80930055028e3c585330a761ea494380888097028c02580168453495410cc31f03cd038625580e10861085639083e88407198c31f803283ef1b0424c86fc83ab10c411b800283a3489ca098321063e4bc43d38697008d06d639092e2835311bc2bf84c8834f15a423185be832f05940b780c0831f0ae4262931e82f3013c21583b10c2e1e3a0b0c665014e0ffa00bc01711f9057600b93c682b7005c9e74157802e39120aac0171561050e00b93ba826b005c9be411d802e379a07dc017146103d600b86e281d7005c0bc40bd802e056a05dc01704a102c600b872a813f005c2134089802e09fa040c017083901ae00b871a80d3005ca3c405f802e04d202dc01728fd011e00b86f88083005ca41403f802e1ba201dc017255100e600b815c806b005c3734033802e17ca015c017005500be95a85df07fd00a601480ef0d6e1194073846b0d721ac4076846920d243bc91990af00b600bc01992bb241a12ac8c682710452327c41a821126e500ce918825904ae46348e491ef0fe6173c3ae4029a43a00a491986ad0d5e48c401980f5231a12ac0708031241a41a485782572392468c22392128067005c91d921d006641a407480e30b8243bc2d88a1d23de00d458f8095011e06a40d7913d088207b46184035840e082c6188bb3077a4a349aa4033a47648c490e8083007200d485780310b8246342d88cb700660fd415a91a326e20f5c8e44039a43a48c4041923b1faa3f5c2e085b1196e0fd41fb91a3095647248c6805f04de01aa01ac5ab0fda4dc494e891100d210fc90692130956468c8c6900b239100a601a9231243a00ec067803f20d2020401486b50072463404480408087166438f87a4808300cc90e84f9241a0f248bd4039895626ec90690af02861c542d54035807600a4337921d0c92055401c90af01d241a405e918d095600d49064039881e027c07d920d0956463401c8271017608a201dc66f243a43bc07180df20d242bc017803b24621aec3d78041231a12ac906815702aa13e2020d21d081e03d4058822908b622f4419403b81c641a490e86b5247616c402140298cde4874067803b24621ad491d803f20d202048d191c904a646348f784ab137643dc2e7938d0576483401484312472446425987890efa12346de403f8d6a19bc90e907901d246342e090af0112103c1388d010862047401f403ba43a03d42fb918d09564834020906901d2011c8578233045e00ec30c923901d6446415e91ee8083095c8e491a30081055e919921d241a102c91890ef01c6037c83483f7215e10c412b8cfb1a6a0a2c139835b10aa221c1bc4155a46648c490e80b1231a12ac906840b01f643bc07180df07ee10c465840fb82ae41a407490af121a10fc31392132346472207ad21d04aa09648e490692346038c01f40b1816242bc06f80e921de41a405ec79900660ad490993712346244440391c8816300e42078271045220cc3fc820f0179022635a86b7247616c490e40818d6a48ec35692330b6200fc021c80f01be4724857802f081e13e422d920d118212ac3fa806b231900fe01f90ef008310fc909403f887a110c872403d80ea0912016c4a125a900160168081007e03d4021803d141a150419788ed1e0a13641938539008232dc00280ff034e2c5c1068089175500161938005066a0b14652874b0161010628e8541065e0b8c1938539162e082c1ec8baa807f00b401f803d00861d2c0028335064e0b140588d190eea358c34980fb1ebd00fe01e802d008600141938335118e00fc3a582c6807f00f40168081008605543a592b1000a3bb42a0832f11da3c140e8803f1e963d143128dff1ec23d8c12c87ef1216242407d80411ebd0556197833500a612849ed85d502aa4b5400d80ff255a1cfc17b41558a820cbc0d384d881f71de43ba85b681f311bc039c55d1e31019e2c184d68087005c03380fb008601cc10f80810c9200b401e87790eee03e43b18645280e524c2f98f4b0c2618943528ec71ebe3d6c0b0938f0ff503e600b821f0ef21ddc30b90e3264a3d2c0028eed1ebe09646ff80e3089a39a2033c0732562005c07d8073043e020400287790a961ddc2a085390a8e019c07c862502aa19142f985f5268e24249888161280e3b120aac5470a9600142a0853901f205542708cb482ab001425c84bb097a3c4c1788ec480cf005c01680730eee1de410f804300ce185c2f985470a82191427080fb1ec64c747a5406f871224d2033c017010200b40398043043e19243bc877700de184c03385f280df00b47ad8017005a02042fe807301f6010c10f8541065e05547a580b10c4a4d1c029890b12124b1c988822902c238e4763807d01fe01ba0aac005066a0c9c01682c7194903ee0168f50808700b47a88081005a03ec0c78f450bfa3d2c312804304b237fc32586251216242494e93111256058474e83e31d8d010e31285fd04324d1c4898dff1216242474e81552622010a0aac0ff034601140aa418f800a3bb207dd2b100e703ec040802d01ea1dcc65c803d0f9a32dc2ab820f175601cc652812f04222c5a039c01701f6020401680f5141a0c9c2a0832f0a72) (q (ReplayFast.packedGroup 6 0x24ec4a0885f111650822fec59708c2183a2fbd3c5288e1e922fac51f038111d62b886ed0f8e504c33f867b0f161d74190865508ea00ca2f9c353282108660fd81f90a6608622f6c013001e06122f1c10b03b509ce3e085191c460c0c39086950d2e03d43b041d18f7609cc37681d08843119410d41a989de06a2137c7bd04dd0f7e18083de842b1f0c10a4161884205822e9c3611d3d0a9e1a182a6847b085c11e45d186ca3b4a2e7cf051bb9052e3b9814a847f1db411f45bb839e49c22dcc58910f916de1b48f5c8b6b16748ac43ab8a620eaa2d5c30324b502ee3e080ba8a970a7c13445478f76489a2a0c6ed284514ee3de878c848b4e8c1229122872b39e425583948a57147c0da44f99346083c2168a4e89ef4fac0a444eb82924fac1eb42bd857a267221bc38b1119052621b814889b32674105896089a7267410289d082270054013811288370cfc107837908362202262c49b07ad05264cb820712a9044e0a4811289870a5496744c181ee293a25fc6ad0d6a31da25ec21f043a40847918002896b0d7c1ad8a588937126c0a0448b860641d2240c7b1084511f636986cf0ba5118e3e08392864b087c1118303064911063e28392886f082c102895a885b4fac02a820b267a25ca1e7c6990d750ae64a7888b2629015602a83e3267a26b202ac9c900aa1edc9f589c280ab10dc21689a9139211042f285ef27d6270c02a82b901c6450ca2d83ce888311044db830508c6269a238d1290e65110637f83590682087473c8141134e270c14a87b706f222044a1886708ce0b7c4e6814d0e3e26f40ac93a5132d10de21689a9086e272410e8e790282270c3db834106b2269c1bc8883133a0a544e4876b043e08744d1823b133e089c77087d6886f10dc4e6844113921ecc21689a9136e1574365835927b1118e1ac86048883272421b89cd0f6626dc21689a906b211041828605134d110656589ac886f27244db84370d961b544d383050f820e4c3b0851d2286270a21bc9c9136e15742ee85ef08821bf418284370f5e1edc4e1851d0b2a111e3b286a10f49110621689a906b2272422083050282270c3db93d88883272421b87af0f6e1d8428e89c2886f10b44d4835927b22722216c21f04460c0c192899727d608244e1442792c6082c4cf43e387860f8a20ec98d04222b4a20dca4f07122b62204c55709a50f060e683c087df160c3ce43e98f6e1ed456f43d9958e2a74519867115810f063ba8371250d0b5e2bc8652858b1f5c155c94701ed066e40f920e8227050410f821d0556044c0cd81c10e9e0ae481e82bd841e28720cdc141057a255415c874f03350af615e821f043a40f43a7819b05ad044e15583d902821d4c3a882c502260f0c16bc20f130d0af650e820d12c1044e0a082ab07b21d4c3a882c512aa270c08984f5057a2672162c21f043a0b144ce904113860fa48a142c582320f02155c14105ae0aac1ec82c507820f8e4c3820f12a90f061e083d7a286523c4e143c187c6102415e84ed09de06e40b683ee857b087c10e83c1205a40bc81a825505790f0610f821d07ae43fc883825707810f5e129825907ad1026107899c87df083c4de43e38bca0074544851f037205b432e92a50a3e177400a83ef2812117c1d842c5858a261c0e0851f15110b161078955057207040db850f029a0f8a155c2d702820b1415581c1036e143c0a683d90232270c15c83e3937a450c0b583bf1352273414a87b521690f660a083da85570b5c162814107b20aac1edc9a7041e298a155c5dd043e005410e81191386450c1f482ab07c61234204904122d21d5c9ed83db0fa9102628f89ac87c7087c10e918f208e453c3ad8257232d0aae15583e287d313b427781b902da26f21f1c3e304b2094c8e9875b23950f8e83590530eb6095483942c5858a25b21ecca0b023226721e1c2110416270a16bc1130282087c10e82d70786443487f902f04b2067c1ebd1110eb6443a1e1c5dd002a08741e1902d2062095481b865d0eb64f6c81a9033090a40e21e1c19f04a6095c880910707831d6c88442d7943a08344ce42c5823225520cdc2c50336067c81842c5a0ae06648894141a7d60b5c2f58015004e17bc0118141058a072c2b682072796144c283814708fa493c19383c113fa187c1ec43c1802a009c9f593cb0a26051c28383c307ae0f044ed43d78ada493c19385ef004e11f40e585eb0046187c1eb83d98b2e45ba1ebc9e913c627c433b87dc8787274c1e0c7cd0b2e0f02187c93d12822124445941d061e0de2162c141267a0b120a0c7cd27d60b5c4c68141078216544c987b3280a258c4c6896d0bba005401385ef0dfa051c4bf861f0daa25e48d7867724950f062b6923503964fac00a80270bde47642de85bf028e11f41718327249d05069f582d7131a25b42ee8015004e17bc0a08955040a256c2cb83c123b2264c37e897f0f66046436a911e8783007401385970bd90ed62b492e6870f090498a43358f860e12179c70924d90bc62b385130b710b5e9e5851d0a26146c16b41138226045c4d342e38bd6008c2da940085af25cc01392bd058b082c4d642bd8eb640da15dc4e109c61bfc0a693cc8573087c10e903d13390ad62cc924884ff00540138577120909ce38e8717008e504a137c67b04de1eac299853f253e0c8c336426f863e0cac94f85370cd9) (ReplayFast.packedGroup 6 0x211c160885f13b6089c159402d805a1f1c016866f18ee026424d9413062e057608989b7041e2ada04cc02d093600b40ae87c70131057601680e9251a293c10789a2813300b4074928d01c603bc337821d013228dc1eb83e3062e516c2f48a62813300b4074928d01c603bc337809901d2038c077815d0346198c107899e8347116410789b282bb17ac2f2869922460f5a04cc5751c764a7c18f925507ad00f62d68002805b00b43d7803d0f9a037c51e82e501920c3c10480990346288c3239315224622044a1815c834728f411f867713c629148919461262a098455681a314d908fe51e89fd14aa448ca30931504c22b7c53d81a391021a4c11f4099861e084420e89630cee25e201ec03d147a00b435c87af0f9a026407182e503460f0489184b524c20b8a1e0c64b029227da0d1c0e30cde177400a809b28ce4f6c218830f0412277c92a81fb063e068c0f042e580aa13e41eb835b2246106a04cc02d007a1f3451e86b90f5e007401180f1019e036c04c805507c613e4107926706b64c5451b8a751102098411d944881330074011802d0d7203c406d87af043a1ad410f903d007a1f3451e8015004e1f043ac84b520820de44408883128624dc171946724ce02640dc861f02da0c3c83283d908c22a4a171c2e30982084407b896885c72b64108899282bb288c07b8a3e813300b435a821f043a410400e80230d7203c406d903d002a009ca3381a503fa0c7c161830f20ca16b400184bd04e228a201ec02d0f9a19bc01686b9013238ec187803d0412083c108805502ba038c17189fd0cee278a171c53303ce0d3c0f1821d0b36086400581a305c50576337802d0d7238ec18786b5043e087481e8759208216b4001827109790266299853d147a00b435a86b90f5e17ac2f285dd043e00742f7821d01d240f404c80c900c216742cd8597096a4a9418786490eb20de482083f51106057449b84ad07b213bc540409980aa10b427c83d706b6167420d403d8d7217ac2f285dd0bde00f471d80c900aa10b41078b66807b288c35a86b90d4a17ac2f285dd043e17bc10e8a2b007a274c2ce8597147e2d9c3498459238252a4910403d83d61f34323402d813200f4337821f043a0b941e083e907d600b418782090f6e07a41e4841c805b177400a802708ca0b0c10d861f069e18c426884a1005a50249ed43eb843e08741eb83e307930dc42ce83bf1ca640f21e0c66f077710b40adc46b0bd617942b687d30d321aec00a801d004605043a7875b02b50b969c88099007a087c10e82e507761adc23290410b5e0c3a172c03d07d2026410f821d077a0f049d286a105ca40f48208305034a16bc1aa861f061d0eee01e8099003a008c06d81e901e20f5c0648209061f2b4c1878a36813300f407780e30776026c04c85c107d2448c1e440998776026c07180ef007a19bc2f585e507d61aec34c912301320f260f481498412081c4c3409981c617ac2f280ef0cde0eec1f586bb0d32448c04d809902910eee00a801d013a4fac01e80e307d2448c0f4801d002a027407480ef0cde17741eb946727b610c4307864704120c3e33b8aa283d327f43db89f682ff17ac2f28015003a0c3c34c85990e3e05fc95a809d0a1e3c2c867844682ff17ac2f2830f0d3203bc1dd9469063e1c7c37b859901c6448c35080e9003a009c04d850b02fe111c3ae84e5060e0b0429a81e907ad0eee00a801d0b821424282809c861f03bc35d8015003a1974021809d27d60fa201ec66f043e08741dd83c90d4e1a8430c80e301d20c3c00190d5007a10fc8bc403d843a189400185e5003a4ad401e83d5086217043559190861f087410f861901c603a41878431007a18cc31a843f238609549114635a1e6095486e4633a42a09548de43c98cde08748d2863501de038c074922b21f642dc138840f145610fc218803d24310eee10f83c901de038c07486330c8a43b485583bb2385191607780e301d219bc10e844321061a2c2078a2b087a10c401e90e88c670874001844321a90f2633785e5043e007410e86190c761adc31986a90886435406f8625087a45e495a875b079219142e084310d5716b455146a9843a087c30c86b70c661aa42f2801d256a28a4221843d04e2429406f90e88d53087410f865d0c311a6e1a782c28c67087c10e863300051a369149247088643e2345d0f904e24352331c21f043a000c3318271210242a414290988cc748948df828521d5125e1a9854685c7089c4b640998ada072c2ca8775002a009c2df809901da0b8c49884971209197e1828e8c8caf0cb42a187aa8ca728743da8a208ca342848f6840f23f5193e4e882091439192e104947c807b179401e4649843e08743a68749207918ee8dc916304a6417231cc21f043a476c8d0825320f5183e569820913f90c3e1878255244642c431c9242861f087c31d4061815e1f1c51e87cd0c8e01844fe89e30c1e19dc187406186ba08241bc8aa300c22b4a323c9d3041228da1ecc3d91599191610f821d239a4644129906c8c77476c8e1909d0c7309c42078a2a8c6b087c10e91dd234a094c83e462b869631d433b93428c4b000c84a840f2341188e10f821d0d5e1ab430cc6571d72454412b91988c1f278c63a89d287d30fa47e042e5803a009c172460d8aae4dfc2d24461884613bc53843b588c20ed435785c08c13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5423b40f5802a04d2075c0150239039e00a80fa81b7005407a40bd802a03aa05dc0150179027e00a80ba813b00540a5408b802a027a044c0150111020600a808080d700540354069802a01a202fc01500bd016e00a805a808f00540234041802a010201fc015007d00ee00a803a8073005401c4061802a23ca01ac015006900ce00a803280570054015405d86de092a02ac1e103c60c7c29981fc805b15d490b402786d2497a011c597003b15ac235934a802b005400e8023143a08444b0809b1419008e00e80e901c600540119341255642ec21684d903564eda011c01d01d200540a084d2803b005400e864f003a009c34e86af002a28241de8a210ca603dc9288054803b009c358866f002a28241ad8a0704c2007401181a701b6274407880d3015e51bc421884f051a134c349856d0fa62882013c5eb0bca00b434c86a7004e1efc03087d2804f17ac2f2802d0d321a94344801514120d6c5038261003a009c1118a1d00ba448c9d280cf051a215444380550f6e287ca0982ef0cbe31dc0898a1680bb0054327402d802a00b4327846b00ba170424d83ba805b00b4235859700ba16fc24d80618ada10b202ec46b002a28241ad8a0704c21ebc3e287cb1442287c216869301ee251c4a5893710aa31d41468a13019e0324078402d802a282401687af00aa22044a180f70f82288202ac0151412507c503402d802a2824503821d077a28843298693234a491c13882bd216e032463b8a130cee287a00ac5eb0bca177410f801d0bde0874011802d002a015407180e701b60174a4b81490d6a1a8431c83bd00c228fc24d87b516cd017600e802300aa036c07180150bd617942ee85ef0d5e1a7431181a7077a2d9c3da8a3e80ab005402a805d01d2026c4b184270422081c51b89d3268242ea02ec05508d200b410f805d079205240ad90db0d42110c8eb405d80aa11a400a8a23043e1abc356869d011602740ae8693147e01741de80d313a5017602a84690d3a022c04e86ad043e017412c90d882bb414412c91d0813b087c10e8003217e110c8a6408b8d3a1ab402a8469002a288c10e808b076a0a14001830f2329022e02e821d0792095c12986ad21950176016821f043a40ac81190250d621ab434e83b480ab28a400ac5eb0bca177410f8015003a087402a808b0d5e1ac4356869d077a069c0ae80e302fe0fa434381af256a0274a2d800b0c6a18cc21f805c835f03a4071809b07c609fc2bb87310a7e08a20bfc15d01d24a3407180550116069c35886af044608741f1945b0cbe002c11383da82bb015404581a70d5e1a741de86ad0bca087c2f7821d0c4640f40bf83e9251a0f8c192830502ba489c3768519063e11c43ae41a78d621abc2f585dd034e165c2df856b0d0d05fe04586b10d5e015400a802302fe069c2cb85bf0ada03320bfc21d01161ab410f903d0c460154357869d077a1ac400a801d004e008c1f48683019a508c2a0875320ca41042d78a8881170154016808b2246038c0a480998d6a4122045c17f011600b42f585e5043e1a6404c91d682ff00b407786b702910266045802d0bca087c00e91bf088610f486d91bb01c64ad432e81488117015401685eb0bca007410e808b019e0f2407791230d320264001922504aa113490f84b724210266016808b019e0f2407785eb0bca0154891869901d20b8c2218255216647dc91f86b50d1a16c40308c7709360b044e180b71545022e02a802d0bd6179410e808b013203bc07180e921d64334891928d044e095434c90e121e21ad4346849b0b620f0c1e08986813300b40a486b50d6e31dc31c849b02b60f8c2d88a4f064a08ec53a408b805a087c10e808b292e052435a86b70d4218e41de8060811700b42f585e5043a03bc07190cd2246095434c90e121e21ad4346806187d21d6c2e04055805a179400e821d0046036c11f81af00c203bc1eb805521d6433412a90f10d6a1a8434690f502fe10f495290e680ab018411f809901d20824102808b00aa05060f4814087af018407481af047e026400e802301b600b410f821d2296436c11380d309f207a45214061835e00b40a486b700c10f2601681490d421adc0ad82e304a640ac221907685c7087486684432335052610f821d05c901860d78099003a008c06d802d043a01840a490cd0412022a0a4c02d035e056c04c80610292087410f9497044e0b8c35a86390b620f061828a6282b7087c10e91bf0006094c8304061803a008c06d80f109ee032403087af02b61702030c02d00c218e20d7c23f003a008c06d85eb0bba1ac434381af01e2032427543b584aa0f020d7c0e90bba17ac11f8687002a007401384eb0aee187c161834f035e0ed40d888730a2224120d7c0990412007401180db043a05240458a63035e089c860423f847e13121e0c25320e2417c2219028861f087412b902308864112172d32905c70b8c8e7825320dd0b8e12c8255209d0b0635686b50aea1d443c3423f86a6508c10f8015043a4a34a2980e901da12fc998903d0ea6068e1fb88ec813313ac0d184bf0131068e27589d9067a00b40d1834f03d20b0c05789e328c6212c43f87cf11da4cf44fb41e9a87a0d3c85d83c083472764130833d005a276c1138ff3108a050444181e926290266275833d13b200b410f821d28464a349d886cb015e03a40859463207a) (ReplayFast.packedGroup 6 0x1f8c4a48466878300744c4838106fa0f049d087e312920f1c2338994878f00744c4837d07020f049d088d30afe0dec1bf84bd131e1dac43a81c71f4a3e1c7ef83c712b90f061e0898f09a2134c4ca84bd8f7612f2269c01d131215fc3b687c706a615e41bd838106fe31dc22592270d96260424788c503ce21e42158f8c89a30f044c7801d13121ebc25e87b5132912f600e898921be12da25ac01d1312116429d897a878300744c487b70ed612e425a899509a225c425e814d03060dc41e044bd8ed600744c4857f07020df426084c902b212f2268c4b5132a1dac00e898906de0f0425b814d274a2652260c38106fe234c43a81c7097b4e944ae43c1803a26242bf838106fa0dfc26483c111ae071c3f2895d0b3a23c492a8689019e115225ac01d13120dec1c0837d0e1225c425a898107ae25bc1a78301097a05340d488d303fe1244247810b0d964fa225ec297003a262417b836d096f08244ae44b5803a26242bf820912ba00744c4896503d20c3c26b897a83d30c2c1b6857303f249540ba853f022607a41f5430b81b20c2a1f6c3ed089d11c62bf838106fa4e8423887e30622515a24dc7b70f6a2b8220dcabd0f622afa1e3c3c7083505e6108817888bb19dc20c4193861e448a0bcc179003a271455c819315b612f41f043eb807644120c9c01d03260f8610389f8832700740c9854115a909fe2c483650e12054c13f829527a9064e00e853114ca15cc0c987b324a629dc1b6861f027604a418781f924aa0c2c05e83cb8a7e07a2187c0d907d5088e130822283270074552801d0a6229941a38a3906be06363d9842682f3007410384b707c227144fc818d003a0c3c552817915aa157422e85330a72064c53287dd066319dc51c419388fe4db41bd8381069e4f7c1d5933103262314248810b059a07841948331017e3c140a141938b120e041be88d1093613240c983ca88bb157400e837b07020dfc51c86770fba29941a7882d03ce042c05784910cb21062187c01d02f22b54161834f0f661804532417986a615e423f928d058605e20c6c01d07c2271425b847f09720c3c22e818d0ab6157425a445d803a0dec1be8f731ed238041ea8520861f12dc187855b08b90c3e2c4837b07020df40c98199061e132222ec3e1003a2a944e28a8b08ba0b0c10d834f14ca007433786830fba2b521f0c4b708fe12e400e837b06fa13442608f731ed214841ea83e11c01130625b84d108fe12e400e837d09a614847cb84c107c2384a269c4b709a20df41e583e18aa60dec1c0837d0326066418781a887970f2c7cb83e11c0d0f2e1e383cb1c2513462a9818d8b121db41bd83810319130603a942b09d1063624d83c1118a063225bc207003a12dc10889f8896f007426084b7099b084456d44c58216187a260c01d04221f0456d418d831a124225ec7c1096f0ef434483930dfe0e041be837f0b0e131c46b87e51c621152025d3a5251a4ec40259122896b2b54a298aa4895b098442c449b87020dfc3b6858910f111d62c384c888e30e041be849a857b0af446143fb87f600ca230c37b06fe15849e88c7487830e041be83c08837448c34f85b487d7035c01d861e87d34c3422a401da7d60fac1f4801d083611d200ec30d07d2007410589b481ab144c06a441b841611821f5c01d12f615a41f489570bfa08144ae43e9803a0e040e983e912f6187ca2982c30216263c1a7896f279613b4289898100e61ecc1f543e9a80a007423b83e9040e27921f4c56d08d64cf4064861f0f9a51ca1edc2c307ae0d3c53043c38eda0e041bf83c287af0dec1c085a50daa4c6a167d35b09c61c8c167401d803a4f2a1c4c58f10f100761c4801d07ae280c10383e887af00741c483d708ee273a1ebc38907b600762ca801d0a3a506428383d70ed6158420d8983041626fa20dc7c30b2a3e24a0c850709da4cf41c0837d08e211d422086ff0e8e4bac20d8957038a161c24dc21f26f1106e238847508821bfc1c0837d06fe082c4d581530b0e3d1c46a84cc87d72654a0c89568713141c289842d07120fac3e6820b083626e21c4c42d0a3a0e2423bc7cd08350e262ad876d0712260c4ab8589038a087c011894707ae25ac3d980f68713082c01183d7134a1ecc1c4820b126a31d44d0447592ba082c4cc4471840a11861038956888f164443c442da67a23b2213d28318e910768ab8490883711ac17d43eb8a3a26021f4c51d13290f8e3b6838106fe1624922842287b71474105899487b3026c0b6935b0e8206fa1ebc9cb0416263a1e4c2971d910f0e07b858d24890f0610f88d309910eee63a8677076b24f44558418864b1b2c3c1866f0a890c3e46981ff09210c362b485fc85f7165c2b685be85c719bc2f942c1953e514c4df42bd8fca113a13fc38106fa1c242674273813606e2122c9cf07ca2aba121d24111cd08fe2cd939c84470d84a13421f86fe0e0443a421d8cba11741fb42038d263c720f4c11305f602b20e8c121022506be05e81fc8207072c081854e835b19bc3d78c7682ff4b840bf41aba39a0b6489f41a7852a30aa0cbc7c3035905fe478822b0305057630886650065005600a847482b700540e8414b802a09ca0a4c0150489012e00a804a816300540584093802a024a0a0c015032d04d600a8202823b00541214113802a0c32060c0150181005e00a801681f7)) (q (ReplayFast.packedGroup 6 0x155c0f18389815e134a15ec389126909160ce816f073e091415e84b595921c7c00e8ad50f820e4c1f6c20913fd0af600e876b057a2b0c24789f9096a0eec10fc1c7003a0df41bf87c100862944344858f01a6087c459845487b700741f2903f15720f5c53242bd8ed60e041be837f0aae1edc10483db07da27cc3e093a507260ef497686890b0211647d482bc87db0df41bf87c100861a242c0845907d90f6e10487b70aae0f6c24789e5096b12d418f82c2896b1f04a34448f8e3e118a1edca9f13e6064c1ed8ab2848b05bc0ce839f15c209145578a5b0682007456d87b714820f4693b8c74848b05bc00e8adb033a0e7c570840107a20914108899487a32afc1e886d514d240fc247899482ef11ec0bb81270b91123e00e84cc87a32afc00e8adb0aae0dec1c0848f119224ec204439f8f8e0e7c63b83d10d062aba1e8c39f07a2044454f43d186a6489c2258c770af20f4429d947488e315541bd837f08e24b6c20a447186f60e0445488c90d450f46370861106f60df4021813524060f448ef439f880200741bd838106fe51ac2a0942300b61f1c33782430d960e7c24788cb1156104c22c8ac306322b6a1cfcab3157e0c6634b8042833b05bc00e89c5137e06743d787b5139e1c7c1c982091331067600e89c5033a08244cc816f137e00744e2858306fa0dfc1088957134a516c06782918d2603dc45b8454833b273c0ce8999003a08244e2419d82de26fc00e89c5042219344ab41798b0211420b7c01d02de2714104816f133205e40ce816f133205e44e7801d138a1ed442a894b01ee26920bcc01d02de27142bf817907020df41bf83710b3a4e94891814d02c6033c26484bd11ae02543f2845108aa115c22c8689136a26bc3d687ab073e4bb435a83f0833b05bc4cc84b5003a27140bc89cf0eda1ed41af8471033a1bfc4d5816b06060be411c89991356518406789a50d260f0c18c8290896b05bc00e89c5083b154c4dc8555136a155ca4689ca88370afc20c43b586f60dfc1da92cc833b16241c0837d0e123e74211416f883a05e400e819d18e60794a338321063e031405f81ed02de0eec554855515a90eee00e85570ac22a920b7c0af003a0dec1c0837f02de2b5455289f914721dac0e3858b0cee21e4452841882df08241dd416582ca05bc08943bb877627fa0f6ce1d097a02ec0fc419d82f210740f6819d276251ec0908243083612d44f5804b09822afc539876d0e121ed423844b5a7624a3408580af06f60e041be8491118a232c46888ab274212d444689e4896b4ec4090928d015e51ec1bd804b098212d4384888d14dd12d61bd888d155d106e9d88121021651ec00e837b07020df455c89f90922012c26088c515b629dc46885890e12131a121c01d09a22ae42ad8aa4833b00740ce85510a46149c9da927304862b520cec01d06f60e041be819d021604b4090841b13fe2b5455e84bd098212448918a7d118a2b8446887092741106e0ce8121025a042c1bd83810ed6106c24888c5119e23443f484b5003a0eec26b8aa4896b04bc090812d0216007425a89f914ca130436a84c314ed12d60978121025a042c1be81a9029a12d410cc4bd0431106e00e8ab913d612f4260912314e6106c55f870908e1067600e838106fa067455c8abd13d62a642bf83bb00aa05343db8a2f09924a6463a419d803a067456a8aa509ae136600e837b070250f453286d51472123c98c854889af00741bd837f015e28e424dc67714a21064417946e833b0dec26b89ff1552067405780c5017e02ec9d28a5715c2126c26c419d86fa0dfc0f181e100aa14cc18f814d24aa033c22c819c89af15fc1c0837d077650f426b88d30992053402a89dd0f6e0f5a26bc37b070207fc49b848f0daa297426b8a2687771dac2bf80af018a02fc26980bb274a0eec5578a2d148e1edc23882610d261c24013933514dd0eee1bd83bb144a29043db84d9911a495c07b43bb86f60dfc1dd44d78f6e31d2269c37b06fe27544f283bb8f6e0eea268c5530aaa2a620f6c179083a0824268858b038e00741bd838106fa0dfc56a8ab9154a4a349d894750ab607440858491118a234443c84c91ed607b403d8e6c89a3162c0e3801d06f60e041bf876b09a249cca1e8551015e21e445282091472117455244d18b16071c1048243803a2ae41218a64883b05e400e857707ca032493981e7251a187c0658321063e04841e5841d13f22b542c38ab914ca071c121441d8216082420e84b58f6e12d21e5c1e7063e12f40fc822902d20f2c05d44bd81b212f2260d461061612f606b802a896b0e044f5807313b910762bf810b06f60e041be89ff157a05242a9849115c2126c462876d08e2234437f8709099229f40a6830305ed030e09881e50196519c19080c31c3a02ec015831f0a32395c0fc43d78aba0f5a121c76b06f60e041bf855d0daa090a1e3c37b07020dfc2a9841c878302ec9d24179803a05e44c489570782154c2ab89810a82263a1e0c01d131215fc1c0837d07821bfc9d083c7132a12d44c7837f0702234c3b58875062a0c4446d88710982053437f872105be25c225ac3c7132a00744c4837d07020f0437f93a10fc623e42bf8353097a12d42d944bd86a600744c4837d07020f0437f93a111a607fc1bd87af08961b2c247922713010f1e00e898906fa0e041e086ff2742) (q (ReplayFast.packedGroup 6 0x1c4e280970c3e2a9204bc007003a27149d88ad5015e019c55c8a390aba00741bd837f0935019e00e8007138a0dec1bf857300ce2b5404b81e30c3e28e40578aa50776126a10fc0af0ed6007400389c506f60e041bf80c9154a0eec22e41938b1a00741be837f019e0a445284097803a001c04b835b14a104ee05e81f8812f001c00e89c50262262404b8ac302760f8209ec21f15b504ee00e8007138a04ec094857308e104b600e87af0f660e1456d4097800e00744e2813d14ca04c44c4813b0252081c4fc809715b609fc53b84bd03d1025e2c387c1003a0e041be83931db61bfc53b8153252e49b2033c01d000e15044e2400780ce107402a85af000d0216255903c80130e6c10e400780ce04b40c580550b5a025c4e789af01361974234800707862692003c009000e17342e38e0d1f6e0b040424097825a019c02a84ed04122664326859d22464e941b889bf1e0a035c0b184ef005626e44d780970746197423483f6825b019c108895680cf04b4033805503262af427a84ef131e2b241ed83ec847f11a407841ed86f60df4a2987c700b651d41db92048327064c096805528a651d4268928d015e1ed42c1837b0b5a07b43e38f8c83db1db41bd838106fe21e41e188a5082a291a0c9c12d00aa064c55f84f509de265456783db0412280a0c9c05500ce04b40c981ed047e1eec021863f00b508fe3dd90df041208fa0f6c7bb18ee0dec1be928d085616bc902419395c22af427784b4825b019c02a854107da04b456484f3073e263a096c4ed014e2a3a033c05500ce07b40968211132a26042778983091e12da096c5af0b5a08444ca820912ba064c4b2812d12f507b603385570ed601541c0837f0b4616bc0f683c7126a21e40e383b5077240fc1e5832f04890ed62ab837f07021dac02a85a300ce0f1c49a8879038e07b423f83b4878f0f1c23f81ed04120ed61f283b4878f07b42d78209077240fc1e585a5078e29a21e5c32f13d50f1e27785a514c219344ee43b9955e279454c864d09de2a7a0f6c5ad0b5e168c2ab876b06f60e041bf812d078e07b443c88a5082a02bca1e83b90b4a289a0f6c5af0b5a04b40e381ed145e29044ea84ef0c9a28d20a4c37102910f1e2ab812d0ed60dec1c0837f126a24f443c88ab082a02bc52083c70f823e321e3d43d038e0ee44ea84ef06e244a453087c1013e1b5430b90188773519c5174389809e4cc2193c37b07021b542d29319092905be30b83b127be1bf2033c05500ce0c9c1c4816f09de1ec42d68209076a04b451781ed83ca519c0f689d4876b2a644f2839f83ca519c0f6c321063e031405f81ec82df13cc3d8897b0b5a05ba1c4c32709de13cc064839f04120e221cfc2c3063e0324197898112ea0c3c22f86db0e610cbe30f80c90aee0cba1c4c23f28ce2572193c327153e03241c4820913e50e262bb87f70422260c197c0cb02420f2a193c5ad0f6204b451a42c1a6e24e9a11fc9f309de27aa033c0670f62160c2ab876b07020dfc11f81e528ce386418f8339015e1b2c8948781126a21e40e380c909a508fe0338055047e0f6c1604311825e442ca1e811302e2023c0dc42c189da23b404d82c1025e442ca1e81b902e2044a160c7b10b06155c3b5838106fe091443c89350b4a08244ee42458622071c30289dc847f019c02a87b106fe16b41af820913d608fca2d40678422019a11fc0cf04062922053c59b0a6211cc2b981cb047e3d4c92784af03c61bc418f8327074607dc0fe80a700d108fe2cd8473025204ec0ce880300d200ac1dc823e833b166c2398573039607ec92a822900d20cbc9fc40c384c2009a033c7b100aa019c4bd80c302df2594096c67708c1030e033845912f5019e2d687b1096e0d7c161831f06fe166c92a896b019e080a02ac16f033a09141da82c101860844096805512ca04b430f805512f61ec4033405580aa082430f85570f620e7c1c481e0873f187c1a7839f13ba0f5c4f5405582da44a4a2d805506520c7c20d412d8f62160c3b6810b0826014c266812d07ae13a427588c50622071c4a1879d09b204bc09083c713b91366349896a899b15cc09481310999104e0858413025a15cc3ec812902761336104895d08e3166c25e81fb099a08a2209c37b09d63dcc285850f12e904b64c08209025a04844f583c7897a516a061c7b10b06030c54f845928ca28d2061c0c30422260a061c20913e640fc53083d701862aca160c2c1076a0f1c108898e878f0b0412283b5033a0f1ca2987b50b061db41bd838106fe136423885550b6623d447b8879114e104c3378c770be6047c3a58f7289b31164238c21112f50f1e9d8819c858309141da819d02de08241e38ac918e60b04559845908e10f1e2c1876d06f60f6c4ff93b118e6514c08589eb28ea0f1c7b9850d11d90f6e0b6912928b60ca418f83db00aa106e92780c50a6a042425e43db825a048425e43b5848a06740b7801d158613dc4c4801d08362b543d983db154a0eec19884d928ce2ae2198c01d015e0cc41da441b803a0dec1c0837f27624a346399453021602bc55c8aa50486124446588ab083513de00e84f715aa294427cc3410f660e1a27bc01d251a51ec10389f9017e166c03480df03f5117643c8a39114a1172275c38106fe15748ab84e986f60e042ae849089af31dc3a585f2899b02fc034439f8ae6) (ReplayFast.packedGroup 6 0x107620e87d888bb14d489344478cda00ca20ed3c91c31106e37f85b685931cd43a082c8882b0c1c3b3402f805e153a056c5370159104e008814705ad0f2e0b883ca87db154c2aa8c7e87d31cec22543e38a1a39321f0c6d518fd0f5e6128c27260e30ba16dc23b05b50f36015850f1c9a1d0404943cb82ce00aa049c50d0056024ca2c43c78b021164306424386d2090a080c01b001e051a010c02102024d3a152c84506760d6c13082a50fad0f0e1a98fab0a8e051a1ddc55d0ac236e2192c35f06490c9e1ad8326877304cc1e643b798c21b54644437f8dfe4cca1bdc37b06fd0ed65ea8bf304762ec21d1c77725b10e061c08006873703dc60e4007800e11f211ec00704790e0600387de86ff001c474437d800e240a1bdc0070fb50cc649b876b259a4c4c29382a6864f0d64696432586b63542160c68907b90af61928780853f0a5c03c428f816e427a061c693018509fe33b8c7504df46043e74245819e2da2121c69308b24b4a11fc867109e0d6411d8eac845b044c86b421f8ade03041d392ae80f7190c03d4201819e516a0fac22d1c4d028e3dd80a2803b0c7ca344007800e083c00e40358ae200d43c3407ba54a4bb403d820083db1d7c32d854b0065077e06d875f0cb60a3c01941a58e423e2429e81a5030e4d4c34b8695008e45d401941a5853e528a09ec50f18fa0c5c3778305008e1c8c3b040a38ee619ac18b83510dde14d4299867f0cf6028c044832904d21e9434b804681ff0054033c67f0cf60156391871900650076003801d027a2a9402a855f0aca2ae4a468ad480ab007402a80ff000e019c56d835f0eda07141c0837f10ee25343ce869314a104f600e800701fe0dfc1c0806715b61db40e2856310f2205c49a8055114a04f456a8c75147104f60038563003a0dec1bf87c70279015607f801d00ce2b6c3b68007038a0dec1c0837f0f5e1ecc56a8055154a158c43c8817114a04f609e8a65062e19bc51c80b7083104f600e8a39000e158c00e837b06fe02dc9078419157204d6337941280ab00740338adb0f662b543d780ff0eda001c0e2838106fe52342ba868315721b7c3c3855f14ca1b2c43c805481ff0074033858d15b50156462805480cf007409a8ac300ce2b5400380ff040a05344fc859d06e2495406787bb0b0e0e041be837f07260ef437f868907d2133a09ac01d00ce2b543dd801d000e1c7c1c9820513f104b6332929e81ff001c00e8205274a27e204bc69504dd019e3e0801d012e0dc42ce87a90f561bfc38f868900ce2b0a04bc01d13f208140034067800e15943b581c507020df41bf85871186019c3f2814d1c2a1152033c0070aca1dac0e2838106fa0dfc76c4055800e0dec1c081190929001e00e8007138a01541c0837f00ce2ae404b89f9038e03fc56a876b0aba04d456184f10b16262443c8935027a2b6c09687af07c6169453b8a6503270c0c14b834f1f1d04f61bf8381003a001c04b89f9038e019c55c80ff15aa04d4561858b04d6209402a84f113122a2c27687c10cba06d453b81f3019e026c10f823e826b001c00e813d026a262209ec13d0f5e00740038067157203fc56a855d0ed6025c4fc81c707020dfc0c98a65057a16920c9c01d000e271402a84ed062104f600e800700ce2ae407f8ad50aba1dac04b89f90326262409e812d803a001c0338ab901fe2b542ae809713f2071c02a84ed07020dfc2c8812d04d624d44a383410f6616943c0836b14ca1b2c37f83050ec1064e003801d026b025c1f040ff800e00744e29453003a001c04b89f9038e019c55c89c500aa0dec1c0837d06fe2a94121947503262b0c278858b1312077c56d87bb089631dc07f86e10dd621e47b5813526a629dc0ac8ecb1e8606949d841df803a001c0338ab9012e27e41218aa5138a04b43e380fe83271f1c0338243000e0074552809713f22ae44e280ff025a2b6c18c805a825b071c1c0837f0eda111a07fcc770cde112c365837b07020dfc45288c508321254057810b05ad025e00e800700ce2ae44e28097251a2b542ae834101fe078c3fb81e10a662a9418f834f24aa28e453280cf0cee1b543c28935109e29441ad84f904c218141468adb0f5e228207fc01d000e271404b928d15aa019c55c8055021603fc18f832b06e2079c56d85330a6e09143d98a65025e04e44c4819309e207d456180ad00d103fe085801d000e019c55c89c5012e4a3456a855d01fe0c9c532834f024e04e40f38533097a495207fc01d000e271404b928d15aa015427687af0f6604b456d859d274a3b6c1c9809f1e0a03fc08792d1030a4bb4545865b1e9a185c1f94097812e042c057801d000e019c55c89c500aa077c4c484f115162b0c1608ad504fe07b2160c007003a019c55c805509e22b0c4e2855d025a03241988aa483bf007400389c5012e077c085806715720dec1c0927314ca0b049338a7707362b542ae86d5092a4f74261439b803a001c4e2809703be49cc53282c124ce29dc14a810b015e019c0258adb04fe00749338a77032605340b690b51585064e0c981fa8583007400389c5012e077c9398a65021602bc0338ab90b3616745618adb048a2b5413f819328c229dc211894710ba0a462f884c284ff00740038ab9138a0dec1c0837f0f5e112c63b86cb0cde1a0c55282430832196424a42458aba1ecc1934097803a)))) (q (q (ReplayFast.packedGroup 6 0x1b340f8423f96ea00c45c48b33161e0d741bf87af0f662e2c1198b5f113219dc1a0876b168a098458f823b275a0a4c14a8b55047e1a249e284e110a2215c1fc858f01a62114456845504ee1a7435091cf21b6038c3cc904e847f14c45be834f168a2c3c1ae823316be2c7c11d82610cee0d04021814f030608fc421893528de09dc2a480af044a1b2c09c81e7058e14cc3d285f70e8e44cc8988923090a44ba11fc0d3047d08ce0e386770ed608cc37b8851168a060449b826116aa0a9c2a4437f80622e245ba8b330cee15841a087831282222c587835d06f108ce7118b450d125112037c06f0f0500c62da83750f5e2dd401885c082bf0714907846f02bd00c6599833d168a09842dd8af9038a158c05b85c316be0dfc5c5876d0b8a2d541a886fb0dde0c5c5be866f0cfe51bc848884b05261f9c0ed810b059a08cc2558b1f0062003c11d8985212e123484d45c5816e071414a819b0b8a42421bfc0a322464e941de839316aa033c0a6868906fd170e59980b7034a1514a3b8b8b16aa2e0c2c685c3102e210c907946f0b8b04d45be45c387f206945c5876d0ac6071443c846f16fa13ac5b545bb96664a349d88c7708963a4c057810b0cde16ec625946e8b8316d43d78b3311324a349d88c77089602bc085866f1d2616ec430884928de2d122ddcb550d962ccc19e82b3044e2c7a115c689045516d65998b450f8e16ec5af85b5171603dc349894b10aa138458f45b584c2507c4408883109e219c42285b48b772ccc19e81a5070e2e2a2dac4cd113231dc2d1d28d0cde02bca0e45958d260a547dc458b96761c245a14221802208822b6c34f105a049c2b5c11303cd15a646c8856832f4bcc44140f58e3e065a01fcc770cfe15e404b835303961dd41b7803f01e90b263db8d6a82870d3c3ba83710b3a4e947829123125217b40ab814301ce02a41de82c911e1152e37f84628a274e94185912302ea044c25bc139097911ee2ab92cc807f1ef404b803f0baa1a5c05841818f820602209c42302a6144a1efc0cf10b10e8e06f925486034d4c24184b707bd03d605886970b7603d402383a305ce104c11042f581b614543ae4181852e0dbc3908e2303020c0434a869703be148417a41e982a61c2476a408b80b6177c1a9877306da072c9d8802108f500ee18581e901ae022c1f5803b0642031408980bd277d14b6130852c882310442484547924e40f22a2c3510dde0c5c18082971edd13ae8b6851509d514ee1138e348a73037c94645379df22eda171c6cb05c61f3a16dc36105b508f63ac8757208107c611e81f08a471f047c445118a22337228ec33b044e3fcc18982ac8a271c249f7451198ea353a286d3ff0845142622c82d68a0b116427cc709085d13de21180f7179913ae00a84df8cfe19ec03542f58eca0bdc8c282f489ab137c26a875c89a7134c261447988f2528a274c7b71845139e3da87b7193513965dd8c7517ed13861b0823b2735009e069802689b3033c12144d389a6218226bc295275909be63a8677016e09ba269c8ab0f9d134626a891e899f0da43b69376896f1904701416fa8ea05ba116c013045912d625b8ebc88fb116425a42b586320ad21b2c7bd08f904f63e3813c85e70d94179445186ba114218cc7c1063106963de81a4899b0dc42e941f78c2e07da217c4ef085d0bce0a982f288f715042e24471819e009a21bc35b06b234a21e8c35b06ba31321e1c35b06be0d7462b438f86b60d7c6a1438d85120dee2218286807f0d4401f878a857f02bc21b42bb8ab215545e841cf871e0e341bd41038f821bda07fc5550aa62dc2050c50101fe504a017c20904220f0c0178b091602028458880a78f6e0d2457f40a1841208440e7928d162602bc57f87b501ee09844a38845057e5072017c3c3014208442cd947702060f442478d3308e22d1c5a48b3b0b0201a459c82950c0a2d0423985730a0205dc05382bb01b2035c002802e88e3123c10883c302060f442388b7901ee253c445941f165911c624782110786040c1e8806908e20d041a4931504822cda238cb57171a107e19d838687a31ebc3da87b7070a2e32081c59b0ee6040a1e1c211041e168444c8af315d60f0c57d87b7091e2bf407b8947126e31d457443c38422083c0e78afd0f6a03dc4a7888b283e2ba21a4c34107a1067602280f082ef15cc2cd819d018a08a2056c2611ef901a62cd8177015a031405f84bd00d207ea056c59b02ee04e410c8069097a02b2081c579251a51ec11a80bf08e201a4081847b02c2135c2f9873509c9066e1a481c5052a066a0e7c7730f761664021838500c615e494693b128f642340e783c285af107c07b4139869e04e40f042358b361dcc63b8579251a51ec0b0810308e102b692a832b015a08a2028cc7d0de600ca026c23500a2013416b44b7a3461fcc17484e6896b16049c444af8a664e4a1f9c1c1023e0fca251d1f520ba095c8dc449b800647a412a91ac89331de424c4495a766170c27343e78d7e0f9a23ec319012e00ca15ac0db05691186379865b0ecd08ae08e822a856b140438f87c10eba197415a445186be0d64638418f8b020fe422c8450825b18bc0c7409d825a027215ac50108e6166438f82b50f8208ac93c84e087ff1ae425142cf82da166c16741cf839e3e62024c04900a606e2055c66901560ffa1e4c3010791) (ReplayFast.packedGroup 6 0x51842be8d73019e11bc349890106650a966bd829705fe081416e8c9881fb0d6c07e8d13040a310c933947728c215f468680cf0d260a9468487c704550a961fc876d0ac6071408c846f016621d440b88c5128e22cc1a2879f08a6115420684bb092103f619f8563038a0d6c13080b7040a03f43b681ef10a2220ca0f87af060608ac152920f102e20740468849052609d41138c3105bb0db403c42a599165184067944e83df0cfc0e28819054a076a07ec261016e0cfc3e3822b1ba2483c40e884901a347e413a406f8062016406881ef04c201bc07e8c2117ce2e8414b82ff02d651841b682f7019e106a07ec57928aa0d4ca3d924f01fa318a0f7cbc5188615e41a9947b249e03f609084c080df0164130806f18422e84185816b28c2033c2db86ff06060be40f78c0125be026c565851f07e50346018805901fa0344123cbc528aa33aa068c031048e30845f380d10a89091e2bc945506a6493c9468d7b02ca074406882dc81fb0cec07e8d13178a15e41a9924f251a05940e8824705bb31dc33d867f00d7016c181806a848f1ebc1c340fd80de122c61080d101fa08ae181941309be404a07ec2a31842034460c8bb3044e0c0c2c8876d04c20cec0e3835b1826156c237822b01fa1a9c349915c81fb000c07e82752112210c43c84050806456c215915281fb03f408e422b860645f40e7cf4d18010476001840f22b503f6337942d04ee50d40018849080e070a068c7af004d01be245857906a6493c94681d1011e02bc0858c7306761f1c63b844b0cde1b2ca37884710be232415982271992156c666846f092613b4266406b80d6091a02cc1a500de337c2e4833d00b22f5c69787bd040a314c9d28393029a1bfc2e3815b1a8d01666978a4d1336025c3de8579009631cca2a835318ee493c225928d18a6351c690866f0cfe042c36580af03a2156c14a83f90562016442d88611156106469b80d1023a3532068c86710460fe42ad81c702b207cc23780b305be034407e876f0ee21c2c0e7406f834a266c3de806f19ee08ac5e282051886193489193a507260ef468680cf029a1bfc34483f90b0e056c684846f05ba158c0e2928510d221b443a885506360a3216ec0a319d508ae04b87bd0af2012ca2a835318ee493c225928d188633ac33f810b0d9616fc0e8406f80de06944cd826104560b741bf82050f7a028c631859d0c9a448c9d2837107260ef4782809f07f235cc06780d702c64bb4344802b0cb6161c04a885908ae50246b0437f81462f9a16ec261067a1ef416e80b7040a056c2e6837f1916483c40e884904ea174e1138c308b9b31b46c89123077a483c06786890e5d0dfe2ce9123274a0dc41c980cf029a1bfc1bf42dd8f7a2fd416e8ba122464e941c983bd0b1f033c0a686ff0d124a149c3934485bb2fd414a8261067a1e443bd87b912a20fe42c780d3124a382414393ad10a6215c3b7886b105222b416e81f30e1a1a4431784548457266c04b87bd0af2012ca2a835318ee493c225928d0cde19fc08586cb015e51bc42188471046213c42f85cd18c6356c06981f3268a08ac6b945cd867a171626182b3044e32ba037c7bd034a01bc2e28c531a5e337c02593a507262f5c0a686ff02b6351c2e385c9814634822e3d2851dfa483a2e2c0a30f7a069403785c51d02171c63180f31ab5171e3de81a500de171474085c7188603cc67b45c78b8e158c05b85c91106507a2e4c1c504c2206442281db04ea0a941138e5d01be448c61845c7974203cc5fa45c58af2012ca2a835318ee493c225928d18861704631406f80de17141028bd68b8b337c3de857928aa0d4c63b924f0896079c69085c18cde042c36580af187501be0d2806f0b82028c2e1c20517cd17060d2899b00de3a040e381eb0f7a0a8c102839917ea098414a931511020234048823b044e3cfc77a8f1480df025c3de928d2762515463b844b015e042c0e8866f0cfe1b2c2e0806f19d5170661d8cf70b7f130c069885b104607cc6868cfd023b04741f145bb86820cc4a1f4471a8ce36ea236d26728c215f4238439190a211b41c84309a5ee0c242dac35f261d0a7e1b6829e899b0c0c0b281be848b499ca30857d048906ee28c9467026205940dd44858a3217ea216c08f00550efe04d851f282d09261248519060a026c934437fa50a4ccc4358689110a1eac3d7941e851f0c1404d85f481ab048c099802a819b0c8417e40318062033499e8b64819b00c4216802308ee4cf406a80cd16da1ecc5b740cda796141c99e80230882448c9d283dd042a1d1c06b85ed019a1a745958af122e20a3a06ac46b085a11dc9e585970f9a16fc2a8850701aa4cf401183bf167a0fe41bf876b090a2ba459b8b2f1662071407b858d26990efe3e693cb085a4cf42209123274a0efc3a3940701c6128c58b44858cee31d449a893d1286212407b946f016e2bf21bfcb8d166a0bbe07b82c7929e0a9e445941e83e319dc0f88c74847f22e442541f1907624f2079d3151102213c43384cc8167161ca2e40278b220984349802680df51bca5b941e806300c45c48b75166608fc5a28677068215840598b8b0f6601ba059c26106b619dc1a09123274a033c06c80d7029a0fe43e083bd07261a2437f828d10a2214c42289370cc221aca3782770a9202bc05b80b50166181c57c83eb21720bbc5be8b5f01e6)) (q (ReplayFast.packedGroup 6 0xa7409293be84eb43142ed42218886522a030ce3b086201843d44135826a34fa010c02106fe008411082f716a90886110802104ea08d414a82b104160bcc050815b18323084937869317ad0bce5eb8c13056249740a287c706b20d0c13082f318420c1c88b8e9b01a22eca179c7c7091e0f741c99123274a306434486ff019e05342c393450ad23b52158c7c7052a0d641a1803115f215d43418685291a07143c3809f16fa2d143658b8b02320984261876d228d08d65af820b17e900d63de809707260ef431e80348443008444c417f8cf619fc023805508f1008613a87c728a6508c2a080310d9600846758cf71a02342419d8295022e156c158886311724b146868235028f081c6214021a8461b2ca35866f28a600c42a087c704ea0084025823527624a3408580af028e34846b48d6f1ae651bc2ad823f22bd051e1a1814702fe130c42d80fd10ce0bcc6a6417f9a5e36446c58d9728de156c11f92c4828f0d0c6aa83331b3d0086a35867b0a82508c1a981cb04ea1dcc0bf83732762065401083370442051a0bfd42300b651ac33d86110f8e022418c869702fe053c29c86b1060e44d489c844321790e461038c62867f081c0184275867e09d41bfcb3304162f1213ac33f113251dc0d287c706fe082c5eb8be718422ecc60c858d044e09d460585750d0a1a0ca4682310f0e0514609925d09e244043a9910684eb069461086930eda0da474087c704ea13ac600427587f22f9c5d9822704c20514609925d0ab611bc2788275055a21ec42d8eb51d22213c9a890c5268a033c35380f084eb11bc2ad83f9062a070c0598849118a09d4208827686ff3a043e3803116aa2d145c58af9163e2e0c2ba86850d061194a4683690eda071411386930f0e08c40018b7d0d96157c08c837d8566216c42780b308764d1219fd4532846022c9d8928d00621b2c08580af040e30c46298c4318c6089c19e80fd05650c6e0698ca285ef082c5f342cf818206b201fc7bd007d0aa634984e084f709846188ca904f2071c06983430d9109e66548295195d062603f818884bb35546cf823b19a104ee1b6813a848f4c8c4a5408d8b1a1a4c3b68943109e521c046421385264472100c237285a10d20f7c09b08be03c20e7c379262a0d7c6aa41ad886210cc1d383fd0055057e0f99429268901361a9857924ea0132052c2cf28b501be7fd898480b300c402c806f1aaa02943e381351a420c143778f4d1a6d04d66978cdf016a2f5c19e8295026a02846a3920f0232206c42f82ad044e328a09acd2f19be02d45eb8d550eda35342c4815f1a8e504c376866f07f2146466f8bd7016e158c6978ca3044e50bc13c810b109612cc43f8fd0816b337c2bc8353249e4a34a2a946b021602bc690866f285e328a052c031014a0b7469040a58eda337c3e3822b1a8e01ac5eb820518a6499ca3b857d02be3532035c57906a6493c946805b02ca07442ea85df00d501be01880a500de33ac3e383050dde3d3467e406f806201bc0528135067e158c0e28059016a1db41ad8261016e1f1c0d68305062e19bc13d909110960a4c3f385e30c2906b602c80b5026a06b42b181c506b6081463181ef039e35ca0f7c2610eda516c06783f90b1a1a4c2db93450dfe0e420e7cca90d260726270925925e906b66ad87c7060a1bbc7a68d82826b091c09a8059016a06b45f387c7060a1bbc0e741ada51a5154057946b0cde32a4a3786931086066e42784e0826b2fd4a2a8d5a816b35ec3e383050dde3d346da40a580de00c402c80b500cf344c67b80a5178a0a5420f80671a12028468686931f72327a033ccf7040a310c3e382950232327c09a885b09861b2c0cd8d0d0a1e44a40b6831f0f161e24033845c83371a4c7dc41358476213c43393970f261c2414582011a19034614a876d267e0c743c9886b272d029667b82951a261dcc0e5857906a6493c946946b284602940ca8c9f066e1a4c1b98fb907b6343205ac33b00de0d6c018805904c202d40e28563016e0814068876d03de220ca0f87af026a0a540cd909106fe19bc11d9413199104d605b8563038a0a8c6368caf044e09d4421884b011a1f9c90781db1b22042c15485712826489c28c86ed285a0c7c25890930a7a0e8a08dc6930b71034605b81c504c20cec1ad877b1b3e0a5406887b912a64cb408d819b212204d46e8411b816e09843b78cd10476089c13a8847109620fc42f87e704ba4a4490785f90dad0346130833b283e220c42280d0816b098419d835b035a1db417b831b0f5e0d145fa89c117420a5470485d11086216c109882b100a0dfc3eb852f03920fcc9488275055a09dc36580b50cde19cc20787890cea046c3c3831f0da214cc1be92550d1e033c95143f3844e2eca1bfc26106b621444348ece868b0cec2bc8353249e4a34a11810b015e1b2c07e85c4866703f4261431b84c20cec1ad82a517ea2e84704941f0b6a220460c884f1cce516a17bc1ad05461dcc0f583730522072c2bc8353249e4a34a359423024202949c142918eda098419d8bf5052a0a42152c57906a6493c946946b0b82508a148ce09275906b619d8c211b3e15e41a9924f251a042c057829101fb0984430885d1092220c13d81ad283d01be018805900de03f41528ceb05bb1f1c2a242a5838a0d6c13082a50eda08143e385450456318c6b7926728ee) (q (ReplayFast.packedGroup 6 0x449a880e901da02bc01082210d761a5434b82690e42077c3af81652346249c007947107e223b20b2c7210f82008481e82f9199e327c6608c3106ba02440b28207046509a634493c5207a333c64f8c3119460d743b5827a844319bc34e91891c46092c81e8ccf193e32a46188ca306ba09e43b58347038e50e20cfc343033d0776866914b0442466a0cfc2270cee354ca0f94b71eb1006e9948227049a34446808561068e0d749eb401980224d44074879100420064018830705a21c8471186a10d3a0a4417e8285003619dc0a3401b833e1d4c13440198f82004407480ed0032065434a86a1211a1a5c00d81dd03cb3fbc47641dd809e07741d693750c2e14643ae41dd8a3e0bd4a38875c80371dd438b871f0e8e1e8404481a311da50241d092a525da006c80281b88033008400880ed01d21f0434e86ad231200620d9c261052a50d200cc04303ba1e943d38533063e00640f2924f085606cc0d1401980324a9411541dd8e8e068c215880b0a2e4a949768019037207740f242fd840e320a17bd1f320b6095c8d842f38d7a04b215ad067245e095c8e34291840e325a0cfd043033e462a142c391040e09362e98c4283c71d741fb891928e1046612682f88023004403ac65d11d900460f480108073008464180cd067d004600880390232078c07180210f821aec34b860300ea333c64f8cc1186219dc18d90e080eb008403a8d7919d635a46908c630cee034c870407589361b1c08d82270016460c38f8075256a0f543b241fba306000a0f1c039023200843e086bb0d1203c4253903d199e327c6608c3119461dac1ae820704f608cc29588ec807307ec01c86a71c45004611790c50022003c1e941879af233ac6b483491a4103366e2802507a21814238403983f60dbc18187c10e42388c01886f7030e00e4301889103c6079c2a680cc8507089c08d403981e2129c44881e303ce0c8417e824d00710886142822084d300048c9870f233908d60019329081e421c8478257203d07ee18381fb0d421a9c09a802101e202ac34b86950f821dd411a850f28d21c7c2cc82b5063e0cb43ae81a303ee047c0f0857a846b4fdc115d40911d907ee08c819503d311a447641958f821aec3a887450caa196c3d387a506520cac29e853f04d2111a08cc1190d3a06540c58e23060d065601881350d3a1abc08c86ad0d6203c40218031060600848c481950393147c47641958506068c0dc916727ee502208cc02123121a7435686af285a04640188e230086092c0c1814f225a448489b8255040e30c208dcc4301a6337a08cc119023614640e08135813623b208dc02102361844a36868682371abc7a688ec82330084357869d0cae1ab48c48775023204c41aa814b0a321d943b386bf286e12a406d849d02ba199c2a787a3066d0466a1680212312046c3d381190c221ce41f341198042388c3b3824b13de046208dd42d23120d5c1b7805d02321d9c30883e68233042c27681b1207a333c64f8ca91982328c66482790ed61b541a585610a59042606f912281d703dc6cf4059a8b6442c25e4047817614d429981fd03f60ca406c84bd01d60422010c0211d0a0164105804680ab16240f440478232016408d87c700420c5c33f867b06a2489c74986ef182604d460c8c7d00aa011c32a875d0a16300209ac5890e12054c76a88db10e2383c758411b8316008474982dd046901663e380210dde00c41828f4d00b2369208cc02101463a4c610820b0042028c179406f832a1f82033c2610b45008601087c700de33ac08c94530f1a025c66f8321063e0e64109806682330084037818b00b23402037c7c7004201bc08c94530f1a025c5f38d2106420c7c6bd8ca90d2608146319129042635cc0e48d5a823300840c580591ad101be3e3802103160d0c0378c730142056ca46822b05ee04d41308059181637046c581c5023502d61a18261023501be3e38021052202d42ba94530d0611943c680970f0e0c8418f86cb056244a41098343133601bc3b683451a5e2f5c6a38ca31a9a0a540e2855f0232089c156800310b6250c059843925e90d163b6834304c20d140e2837d052a0c748bf885f044e130c08c8cc886fb07143b683431b2232bc6cb855f0232089c349837d00050d165fa8bb30b2a3062037c3431b3e35546e88c2119a2097414a8261038a0464113917f1d2a01bc7724213860601e205ac02105220d0c0c580590426362c05a8c0b038a0d1417b813506b20d0c13084cf11064c540688cc0868b0d643e383dd0726448c9d2858f1a7d084e010818b00b201ac181946102d60db46fe8c0b1a7e0e3c06782f7038a098434985b70eda084c36442918f8e0e8c1a2857528a61a0c3c386cb06fe0d7c3b68291080a4d841a18261040a0244636822725250a465d0829117ad0dfe1a287c70d061e3418f832128a60e8c0108465056252bc181837f07e610161028c5287e711941588091044e09d41028c8b02321a4c880915d1ff61a842a3437f86062e845eb83f304c2034c34985b72182457437f8ea8868b10141bf40b580420d1405a4405804201ac0c5805900490e8e1d194530806025e2ba87c70d061e1c370878d063e1a1404b80891e6600ca201cc99040a30821d1c2f7034a0dfe010818b00b234fc1a2802485ef00840c582f380b2371a158c237270108861108ca2824b) (ReplayFast.packedGroup 6 0x371a066c883126e22044a1802118ea03dc6ed400d9aa631d469f400b804200443d7810d001650b411890c521a217542eb82f70d321aec23482528017043401080111ef2401c1428343044e1ebc0068ee9019a19bc33b8ddb1aa60da413080d11b3a036c07180ef0015036e010903d01b6468c23481fb0d76129c81340cd821a00840088f79050a401c113800d22b61a7435891890232033408e8030819b0034008802128c2038c066410d80420044803800d021a50b411885d50bae00843d78699033e1aea086c0211ef20a140ae8677030e354c1308ddb06d20d0c1138d9d021a03443f993c51e221e4c784415d82ba00841428001030f061c0cfc46904b1061e0ae8021050a089c0c380e3001751dc0054001844e3c1c7819187022a00e43f993c500021e4c8cd4187844e00843d780030d761a240c38303006206441b6822700060d0c0108f790cee103c6ed8d531eb20da4421820b109e307c9cd93450472033c185823503f205d4089419185ca468c2539173087e43320c3d3c505ca04361a18227230e3de400d86771dc204346ed415d80420a14113866f0d3a462408c8303006200847bc811d8686008408e8ddb1aa61db41308277109a082ca3b8c1f0b1a375401d86931b9e3c246fc411d8f66082c610803b28ee37443ee8dd68233092c08ac343044e461c00d8ee51dc200e43d9810d9aa60be46ce4039868635540d98d9e803709743d98e62801b0044010800d00274d540f1400d802643dc35686b50d6e0034010801b030e47ec8b191ed044e3404328840b0cba196c49791e08037004c87b86ad001a00440109007050a1974113825322b5004e010801b03c6004c07780e9218a006c00680110042061c9cf935706f222044a1810d22c64224357811d0071004e00d800d002200840c381e3273e4d5c1bc88811286043400986b9094643448b14013801a004400d8021030e078c9cf935706f222044a1810d00ea08dc117914121a2004c01081e30946079447683f70e7e142c08c4013801e004c795803126ca09f2086c227063501d681e91a322c6000c8aa86a5087a457200dc00d002200843d79355200e0a1411382ed0036431407180ef0016000c860872723061d948d184d0803700840089355001a006c23486b101b6434403a40db84a6059200dc02100220034066801b006103369aa8065046e50b48688fef00eb094c17b4065a6aa40f48d1940904b10036008802102ba4e7c9ab83791102250c18d8011001a03a407180ef02ba01d4010818703c64e7c9ab8379110e21048628083044e097c12d8627047200840f18379110624dc42e8845060600c4032802103c6089c06686a503ba0c5c45f8190819b089c0cf91a080cb085c113866f0d5e147413b90d5022a0434189826504c60a440328381055d01d6010818703c64e7c9ab8379110e210444189371102250c04183070636089c12d8e6318ea0332006c075002200340ae80db03d200840f182e921a21fcc8d1802105a2061c9cf935706f222044a1831b044e23b41fa87590ea645e48d4912b05e6469a06dc00d23460c1c0f4822a8037008400880da801b0034008801b046e08c42ea85d703d20f3c3ac81a2803708f4010815d03c6061c006801103ee006c35c8303006200840c3939f26ae0de44408883128624dc18d819f8042089c00182f5033e371217acc7505f908f611e81e9046e0794183423d804205740f1800d002207dc35c802103ee0c1c0c58187047a006c010818708a24d5c1bc88811286114401082f511c222f418b831b99be03dc68943178042089c001845b033f103c0cf42f589fa13ec3028ddb084636720aec01100420574176d00726aa11449ab828505da1dac3d982f485db376c64b8d5305da367217cc26101a1003601086b1231200348d193c1001e23b41f886131d4a0ec212ccdb50f6636ca006c02100221abca1681f7001a057618180db0061041619092fc81b70a44024c2071f61003601085e7285a462435886af0cde0044183824b03ee4d540068049020a23b4a048fef09aa1374309815d0dfa126406d410580420412024c30705f223b4287866f00420044357942d2312092c0fb9355001a0dcc2f386b11fde184c34387790cce06e402483b1084a04c412c42f980420044357942d2312092c0fb83070d62041217acd7b1aaa32646cf825d04c2135a176c261038e0342142cfcd1a210a0ea3183831a4107de30c81e3999e327c6608349194504162cf85e723121ccc3379355001a23b42f391891fde147c30981e30eba1a1c0ae84a50ef207da008c01104420412134c2f702ca380c2ea823084b30d5419b4255815237ba110c0e322450416008809902d2118c1ff93a5020a501c010822104aa501c010808525da0fc4129422185ee333c64f8ca30ed60d2c130835b0f82123c76d83dd04f21a2403d8f5723d6479421f86c882d31a7435783bc820b00449d28463020a0ffc0848371039a1dd401082ed0e8e0c1c24783dd0e8a1c7439d8169254a1a2434a869d22460fd448a833706720d54a338253044109566678c9f0cee3302129ccfd1b6619dc6d242338466095412c90528467474c1299072844332dc67e8d371b6635846d68d8304c21dac36a8fff267d077e8f9915b04aa46c20b2d15b20b609648f94019a07a409c8d1828303f5004603a87c10032))))) (q (q (q (ReplayFast.packedGroup 6 0x119411380130562000c024884f12860984075823b06f61382024c1cf110621746aa8c531a5e351c14a8309252215bc00cc2ad22063532009c605001a00849ab81cf110624dc005866f0d5e50b4198834d22c609845eb830707ca351a008c00d00421ebc14282ed044e004464b80130d4200642d58207171100660058465004200341768ddb00320ac413a811b003b0c0c032401380161194010800d05da376c00c87af00261aea00cc69d285a02048b0830302350046010800d05da1ebc3d98019002216ac00e4011804200341768285044e1ecc64c80110f5e002c23280190d761a246aa8261273e4d5c13a80490472129c1448851108a517c7ac404980420034142822700320bb43d98c990022002c23282b104ea40f4181801d80922e2a00cc021001a004a008c021001a002c23286ad285a081c5c5848b060609d4032400d80161194010800d1af232a400893a50212088423181690132033400c940708620ac43be80850e76031a008c7c1001a318c6758d2104c20d6c654800b08ca004400e85231c7603242e1401d801600346548d2106b633ac1308c630022356c02e868909c2215c10280d310522f9c0f982c3003a35ca02ec00b08ca1aec32e8d6080231a7471180431ab635cc11d80d31e6e07ca006c00b002200340a34011801a328c0108ccf0ed6327c008800b1862071c02e811900db0d6c13c806d283d0176006800b0d5e0172006c0110016003400cc465274a088423181690132501c15887c10c3100363e0800b08ca003401080191aa64d5c68882270022507c44188451eb202bc71d8523016100663e0801881df10c496b83a507f500660068011001603bc00c8cdf18860d6c103860516660e641f28d0880331bdc1b7800b08ca0ac40109357044e458c13a8019283e220c4228f59015e38ec3d487ab05d61a8430c401998a6081c00c8b4481df0034008800b133618140588227049a34241038b3307ca0e62058c00b08ca0ac48b18307032a1a849e281350c31003601093570022002c337869d0d5e1a0433e80b113360de44418845001a344429d8d52801b0044010935700161a04357869d0cfa02c44cd8379110624dc3378605069a00340778c431a122f1410383e516650036357800c8023002c008810d028f11940848169013e10c41ce8cb6821b00440108ccf19460d6c3b58c9f04c20d0c3d7800b1862071c02e811904f2043418e877d0122217c26292ce823311942918e3b01920242086c00b0f5e00440108ccf00ba30c40e38ca306b61dac64f82610686119413c9091012202bc1618e3b04f60c7c779405d8d3a1a0433e80890f4e0c7c16180908023002c23280110cde0ac4010805d021a4e9411084630132501c976903d0e8e0fd46d9410d804201746888227002219bc3d78791192e043408c811b85222e2208cc0210016119468882270dee09d4158801988ca148c71183030031043600580211aa60d6c68893570802398c6ce87b9052a071c1308953122e034c143885110ba1f5c94887710bfe19e202ec00b08ca004433782b10f5e1df402e8371274a0424110846301320ef4a03863d0d2a0184063c233208e465c12b914e80bb00443be876b00424d5c00584650cde0ac43d780c700ba04641058bc5021a046a08ece3b0a450176337846519be314c113805d041634bc5eb810d8a46032471d40c780221df43b5866f0f5e002c232810d02322ccc08d8e230a461c84181814b0d2a1a8434b853d1c7612bc0f68765018e147c932411b99ee08ec08e868902360a2c428885d0986042c30f8398823b11940ca86bb0cba19541258399236a187c980821a82330d6c01093570016089c130811906de1dd423280211c46148c2a18e3b01920b9c1aa9361066e0a4c8bf411984c2089c1ad802126ae002c23282b1023231b411d829522fe3ba477093c503290466005846504c20d6c0109357038e45fc14a81190d7619746c1411986b61a240699345040a21445fa885d27c2187a086c02126ae002c232866f0562337c5a28c53044e017469786f71c46148c181827500331a8471d80df003101761ae81c70cde0a548bf820504da2f5c16180c9063e422471d93a92125004600580cd0f5e008402e8c971a22354c9ab822704c209dc423885f040e08145c48c1f0586187c191810b228239f415682950022367434e86810161017600580cd0f5e01740868119028d043600580cd0f5e0434006c00d18a5033623293a50442118c0b4809904d21fcc15882e480bb1ebc0058465019a043415881191666017471183030d42077c301816480bb33dc11d811d032a1aec8d8865500ba3b8a08ec6a1278a046c17280e321b5046600584650562089c001915b02321bdc13a81950d42064208cc00b08ca0ac48ad8011060d04363d7800b0d3a1a0433e80ef01121e9c18f82c3073103be00586810d3a19f4058835b044e098407782c3063e02243d340ef868e1dac9b09435052a31b41028bf4819b002c2328cdf168a314c113800d05620042006c67d00190046232800322b60654350819101d2038c04d8e3b0789003634e868101121e9c18f820505862f5a005c011019a0044006800b0042004e32e8258801b0084009400b80220084005800c81b709040e740cd804200369ab81cf1102250c18d802126ae073c44189371102250c00680cd01ee) (ReplayFast.packedGroup 6 0x2ee45f5826101ee1a4c4a5846d10aa02065ee84e11751019606c80d71c3a017c10f84bc80c3011c0328061005e08445a78b530afe0f74344845907f20d6c8918b27019e12b2030c065008e02042d0846506e20f7404f87c12172036c34b86950bb2196c3408393274a4bb40848221060e03ec03085210ecd036e232809f0cb61bc434083a505621872040c48f00cb011c1078065005e08445ac8aed169e2d4c3da808116ae15040458b510a0a2d2a040c7b501ee251c49b8c75164d0196107804700ca1ed43db8beb28a635f2032c20f008e0194a29821115d901961ad821116b22bb45ab80c90aee03dc3498b27128e252c130893710aa0a3423d80cf0cde119471d8228808f0194040810d01b6011c15d80c7049203541078bd517a22f345e98bdb0afe13bc3da850c81b7043410780eb01b6041a075c21115d62cfc5a485310f6a03ac7498b2509b62d1a086c049005d0206032810d0092083c06a83050d362f545ed87b5010225243f180c70d362f34384858108ca0e545e984ef08de131c5e783b3022b026c73b40d586e2167406a410d8d360194107810784222baa075c0eb09e613d46a240ef853204ac08393ae81d72d042778b42818f0db414b82ff00f1019603280a3018d036e2898142818f16741b880d5018e1edc06d802f2172050c10880dd841e2bea06dc0c70f6e1ebc23283bd0d2e1a541c983710b4242e404f848f160e23ec32d868100f60424110843101de03ec30d93e70a42410465c40c78b3a0dc406380d5a2464e9478280d701aa02ec04f830503e9031e0638211005e42e40a1820f15e62bec1a48ae881a305d414c40c788ca42e404f848f0f8223ec2ec85d50bae196c3408143072601ec084822101f610c425586191756082c58b4065818e0192066c33d1eb1031e0669455018e1ebc3da820f01a1031e0669455018e083c3e380d18dde0c147a68c04818f3a14107835128aa1f1c37786df060a15447a687c7018e13b42d6876701ba47b2066c0cd0f6a0342066c0cd01a3083c1088e9315f9033610782dd1d0a3a4c108802f15d22bbc57b833d0b69031e2c180f7129a23342d9845917f5021e27b839a80cb084410780650f6a1edc2748047171901961078065008e021c6118bc9072a305c023820f00923074277857f060a155c5da80b9053e2fe205cc26106b608eca0f88811112213c466838d0b6502c61cd862d1811021e032804720960e1a040c467010e13da032c20f0422019459b8b8d15fa01a4298869b170e2e0401c8b7880cb083c108858300ca155c1778ae900d214c434d8b31165e2cb4277850880eb1f8c1cb406d8a2a0af2032c58315f601a41a7853105864ed49f3850916ed0126287804880bb066c4404047a4e650f406280bf008d012602c813300b205b404a81b8807313bc26d40378aea1b7a013d139278a44b200ec1cd0eea0dc41de8393224609549d2401b86ce4d2200cc4691fdd005e23494088023050409280c0801b11949c5400ba6a20802003c003285a0752000c0011a4200849ab800d200e036c6bd4001801a00849ab8001050a337c06d8d12800300849ab800d0002001c6ed80db1aa5001e000802126ae0044006800b08ca001c6518cd106b6098400b82ab126e0cc42d2866f1992009c01d8b1f04162eca00bc35b0ed6002c657806d0c0a16d40e28cc9199a2ecc009c30f02ed001e01093570016119411381cf1102220c4a1884f108a24dc2d2800706b609847ac8277015e19bc0ea80f708ca10c471d8dd125ae0e9c1fe838d04ba0db40d7400780424d5c0e78883126e169442e8227001611942008a4d1aaa351c1af856f000e004c697802700762d141058bd680270a542da80192521001e113866f0d3a1ab4357942d000e46943109198800300849ab8011001a002c23293550002007400980271712005c1058c1e802f0db400b40138042376c009826106b6089c6ce801b052a034442d82ad038a042c30f8c1e803b00846ed801304c20d6c113935700161194337869d0d5a50b413b8843109e006ca3b82750d264e6c8ca82572089006e6ed80130036367414a85d080030034008800b08ca1ecc00e800106da009c5c5820b1842005e064803b0436187c71d836300a607f400b9254804f499ca3080df1c7500060058465003a0ac43d9876b00420034009826106b64d5411393570022367c14a80010efa45fc0e28ee918420cbc1834001844e00048ad401d8f660084006801304c24d5411393570022002c232866f0d5a50b413b80031086213c01394771bae09d400e8b8b04161f74610803b1ba1009e3d9876b0042004c130835b044e006c01c8115050e468c21f8ef080273cf46a94011801a00840088c9f194633449aa8027186100460109357001a00440e788811286004c6ed80f71aa5004e006802126ae00440e7888112860c6c006939f002218140109357039e22044a1800b002601241038037004e100c1f28dd0809303dc64c403781ee2e2a009c013001a4e7c008802126ae073c44188811286002c2328401149a3554629836b288618a4003866f0562089c01b848b040e2d1201bc00b08ca09d41038b450606458c35a8074800f24dc42e884506621474141877f069a09941318037000e1ff405c4013801a00440109357039e22044a1831b001a4e7c008860500424d5c0e788810016)) (q (ReplayFast.packedGroup 6 0x3012033c07327ca070409b8061016a04d427685ad0352019c07dcbbf021a2f0a033c24106be03ec34980f70486252c067885528b6019a0d4cbd5179e05b404d8469035206e48a08002826b160409a8bef0a122f3209ac58103aa0d7c0d5813483ab2efc2848bb6826b04d40ea41ab8b0222044418943126e1e6c1f7869303562f420eac35f0b6623d447b88ff128624dc445879b01f60b5c0d5c6ff0a6e2f540b68f0b0a1e1f1c9d981aa816b16040e08137181e2f2460e8bdb016a516c894816d09da036418f8349092a3014611809b0cba1f1c97486191769070603084ef0afe02d427b894d129e233444585b3026a11645df413588b203ee1a1931517a102d66078bc917b6116407d941e80e704dc03985590aa616a45e085590aa62f8c60a80b5012e305a05ac5530ab214941af81c117e202d4608813528b507062929461026b033c1018134816b149c05a813483130d543e0801c81f305ac0df8079012a0a742604073841e01ca060c4ef01f101ce0608061038251dc6fe816b00e606245e081f3182d06266fe81d503e609440c441f384c209120eac35b0c0a308a039cbd917a62f54277846f00e60c0c08581b701362f3a0e0c0c100c204dc075803d038203dc4a781d51116507c5e041d5928e253c49b888b0b4a507c0c441c1826e03ac699806117b218145e940c1841e025c06040fba5f616ca060c1c124ce0c2c23286831c76030414e80fa838334cc01e8061067607047618bcc8383018419d86830aea0a541bc88811106250c42e83ef03820abc365948483831a4c0d4cbb7044e2e9a01ec0610b022fe45ed8bc908ca04dc0068bb50172089c01e40a78546029a09bc2a3014e011c09b4189841e2f1a09bc13703ba23b209bc8ed04120a8c01b85a10732026c0c482ff08d204dc0f4851f05ba39dc0ea81bf03be0ecc82c814d18ea4a640d44137826e12120c4c46901360a8c01b84b90a3e0c1473b81c1031206fa0f6c20f172d07a61078b9c83cb160c0f1c20f1749077e1078ba283bb0c141df41d588ca168444c851f0136197410e8e77171e468c04241cfa96e03320decc6f1936108c649412b88d204aa0bbc49f02ed06ce2728bee835f1edc5c241a38f6e2c420cfc7b5170d066e3da8b1282ab2c2c2778b0c827b196c09e40a9815205520cac7b70f6a36da0c8c7b509d1061e3da87b7171906062ac855515e505de25584a105950596944846682bb182c63d406b80fe01aa09fc473027d029e01c8061014d039e07381e0814f082410885a1022a057458880a71611057674980628287442c097943d017e031408983cb011e06da09ec6550d421ab49728032806f00e4030813d006e08240a1820f173e3a4ca1e8c93188202bc3db81f082870844586403780c200dc09e8209190105061088b72827b00dc01c8061005e143c09e804302861ed42738141040a13a20a1c143041200bc09e8141041e007c1a48ba2828700bc0a090588257197428f809b28121d9497681bc80a30984a1340378412018402887af006e04ac3db8c9282571ebc01b84e70b42050c08a405180c20144095414b841e2e7a028c0610072168434d81150a1e122c021801f0b42083c5d28b9701ee1a4c4a5885509c20242021cc7d0f821c7c18c80430d2a0144019865b0eb905263e081428257083c34d8b9e8253155c2a98c8c807300e40308209188d00e60948061041204ac10787b717260ebc81f8141189e30d4626803918a1051e32e801682870c1418c814300861a5402841438a1e0b820a0c50f062104ae1048c55041e04aa09ac5590aa62f4a095d455172504a603082110237082458041198f821bdc0c041158d362262086c4d928b503ee1b68212817700ec187812903f23bac07840758c7643dc251406b80f645ac4784067876a4e6a030c061008e019c03a8d1b00d634941b8859d0c9a4e947828d1f02c6083c5e5804b0226348c66a94670f6e136c2778d1c80d71ed4023806100ea346c033820f17960f6c68f8cd508b202ec691854100d6347427c8d1681771ed4030804709b619c427789351a3a250c01d84811a2d01d6023806100ce0cbc1078bca80cf018402382111671014e30f814900a605a42104061808e018403393a5029a448c067864d06b6083c07580bb0f5e1edc1de83930d121bfc07d8075009633b42c08459015901d65f28be908fa056c45a807517c503ee164804b17c102ee10780fb274a448c06b80bb012a033c1b8859d1e0a193404f83dd0cb61a248b5801708fa22ec4458bdf00964d5c98a40fb81d637f45f08d590f82012c9ab80f281d70cbc3e0809701b70d5400e406781b6011c03387b50f6e35b46be820f17d651ac946866f19de02bc040d46f105e1f3a033c0db00c2011c10780fb01d616040338beb1ada35dc639806b0aaa35c46778d5f09de02e465540678b0203dc34989471296253442281ff10aa233408685550486116406785b328c2019c5dc8ce918e613bc67340678102019ca35410d97c2359c63993b12846359408586cb0aa613bc93e40fb81d603ec6b68d7d069233ba07dc0f712961f9442a8947126e1a4c2c080fb19ca11641fc844f19c60ecc083c469022903ee9ab826108da03ec63a8d750b6a357207dcd5909c2329a075c3db28b62fac26c8be081b70184023832f01b61ed41078bea81b701841978047041e) (q (ReplayFast.packedGroup 6 0x160403a80b32506030c62785a5007102ce6338605191d02c60eb842d01e101d664d80c318a901461d9810711d900a63e0851f23210026107820900162e4409b8b9500122e6c5c9835b04c200a4067800b026e2e3c113862b283e077c44087c7109e0a1c02880e3047207b418180748013002c104800903ca02c40f14009841204dc005803d012e077c5c9835b041223b40048605173902c6104800b0b420e6401480cf01862e4a04ec6770b7501e604e8bea8053002c0148137014a026c23485a1073200f482c80f108b201e2052c00b11d902761138bb480f32e3c9a8948a80cf468c8204029801604dc01485ad00cd00a609b800b007a16841cc807900ce00345c782272322432435284430051021e2c093f480f3002c0e4406788ca00f42d083992716522c5c7405f8412052a01ec209041e2e52015c7c709d500561cf80148017002c033839f026e00560ad8188801701e402f80150016019c015839f0a3200f46c48cf504de2fca03cc20f002a017c00580670ef60e7c28c803d17f206cc49a894309ed017e033802b0016005402f839f041e2f0c0588bd480bf00540058067073e0d042da820f1792303c1a48bda8057516c06c80d700be05b4281827300f100560158087041e019c28c803d073e2eec0338519073e0cf401e8bcd17ee005437f82b908cd021e01580670a320e7c01e820f17f100ae005802b013a02941078067073e03ec04340a5841e00ac04e806705de021e28c839f039a2f540438bd8813b019c015820f0a320e7c0e68c1d1846021e2cd912902da11cc271935b00f20f643b98571063e02742a7402b80c201ac033839f005601ce1078bc88057019c1cf802b041e018414a8519073e308ca0f888110ce005437f9397176900ae015820f176d00ae015806100af0d0c2da403d860601ca015c0671aae31cc008400b826e019c005832f0a3200ac01e8057041e2fca02bc057065e04dc0338061001602943b5802b0a3200f40328087041e2f0a043c29506d2021c0e282c4810f0b1c0434065841e307202bc0670a3200f4015832f041e2f5201ec07908be0192015c13700ce002c0528061065e00ac01e80570013146404d800880af083c5f6403d868e16d2015c20f026e019c00580a50aae0cbc01e4011841e2f6a005c56f24ce5184185816b0a7e035c0088125001600ac02f809500ad0276321809c814b0cbc0338519014a119482580650166083c60d4065a252516c1948064816702cc10785b517ed02ce1078c22814b5234033407988e60292035c33b0b69019e033807906e2167478293a502c6448c25e822d06720254326806b016637f4096809f0f82196c00b80f31afd04b6033807906e2167478293a502c6448c25e822d0672012c19793b5016637f466d8d3b1a9234ac33b80f986b24f5a059c06700f2012c3268dfd065e018405980f906e2167478293a502c6448c25e822d06724bfc6cc87c101e503e62a98d2d1a7a353c66e81a70a220fe422c8677078e121c9e840b3816613bc2bf806700f24e940b19123097a0254326806b00c2154c197814d019e012c08680f908ae04b42d2893511a2152c1cb412d9cee369a07cc5530b66183447f82a71a0502ce2bf806700f24e9489180610aa60cbc0a680cf1bfa012c08684370c0a350203cc06700f201841ed833b016603e46858d070b6a33ca07cc32f07b603e46a28db9026a0d246e640f980f2018419780f9025a063c6ca8d8704ce364a0c7c33b0b6a374c1a48dbe825b098403c806106764ec4946810b015e02d40968d9481f30cec6a585b51a5502ce033806106760f6c05980f91a1e0e1c66e40f98aa601e40308581065e13bc07c818f0aa606a407b82d7128e116449b85a51a0506a668a83c71a09063e197858100f206a403093b1251a042c057818e835333e42848cf0831f0cec0bc85b51a0905e622c85b311ee217445382e3098503e66708cd90a0a335a059c06700c20f6c05980f9026a4c1ca0f82411bb104d6130807900c20cec1ed93b1251a042c05780b51b3604b607b8947108a39aca3540f980f234cc03083db054a18146a740b380f201842c0832f09de11bc05980f9026a154c0bc845909b604b20bccd8f04a2363209ac4ef0aa60cec2da9307283e37249fe8888825b0b5c6d040f98aa64ec4946810b015e508ca3586cb0cde124c11f946e816b098419d80fd283e130c44186cb108a39ac2f940b380f2018419780b309de34cc05a8d2909b634c205ac33b0b6a18146ab40b388de13bc2a9807900c20cbc9d8928d28ea508c02d810b03a21b2c32a808f0926006446787e90986349a03cd26706160db4181853300f20c8414e856a810f021c27b8bd480e70db407c4067841e02cc107806700c219346fe807327ca02d45ea8bf317860d0c98380f30f7a306a05ac5811bfa4e940a69123019e02d4086c4ef08b20fe42d988f5254223442298e61072d02d6030833b17a22fbc98380f30f7a3032033c20f00ce02ce0398c07178204dc5f1845917fa197404d8469003208dc0018227175d019e107807327ca019ca309477019e02cc60e8c0904862f52059d461019e499c2be816b00c213bc05a81d5016607cc22c8bd081671db427782d10b66183447a842f0e020b5c9508bd117b2063c1fc80b30f8e04b476e40b5981e11641fc85b311ea4a840bc83b3020e) (ReplayFast.packedGroup 6 0x19c0968509171901465a08b49168e0d7c36a93d8809b001c1088067026e00bc2d084bf251a4ec4a3d804d0a7202bc05f80e90216040409d8985060e40f42c080b5049e2c5416b8b22806b001c10880ff005600d45848aff16020d242a08b10806b0844003803b0a82024c01a805700a20d2459b806b165101465bc806b16b900d6108809d169100ae0038211005e00ac095811f00c604a407d80ff023a0984113862b01ba00d43de816902120ffc08c92290c4a12ac2e54035800e0142015c0070422047c03180ff023a04a413080fb044e18ac06e802b02d200d207dc20f15cd00ae003813700a203ec27686ed0f8e00ac32e841480a3084401781250afe014408c85b311fe222c0984087800e021c47f888b283e2bfa098c20f06762bf41af8378821b04345bf405780ae2e32096c4590c1a519459740b58422116459f8b5d016a2cb2095c12509de083c57a409d8422027459f4129841e2ba2092c20f15ed047e1078af281b3001c108802f092e03645848aff16020d2458840d98ae61dd49d2803b224616741b8892901b2173c1f5908d07b904761078aea80af2cd402b8b60813b00bc1088b47164a162c0b28c74812700bc1088b4316622e14049832504c2027208cc20f020f116457940ff814e018458140fb841e001c1088af081f311646d340f381363922072cf4d0136002c08f812a81c70cec98a40cd9c82251a062c56f035902e62b782ce8167162420940a58aba069a043c555010d024e017814080eb085408c406781fe00c2028c2110301013e38c8478806f0a8c01b40298412077a00cc2271851005e04d800b8cba0062004c09b0cba005c28f8066800f0824014800b009e31140048137186e001c61e80511106229c49b85a5081230fc3658131220a0afc07240518052002c09b8c3706764c5461a404f801200a4003800b187a155409b8c3718e64ec4a3d928d187e042c09080af017e074404788ed0a3e16042668c3902f213bc62080b3012500a610480290a1e0334004804f001604dc07980a5013601440dc81bf021604c4181807518ea19dc49d893d10be212405c851d185d02e619e86d50c1101d619e8c6f017201d2028c00b001200a402780cd02ce05c40899467018a323463a894111160142062c02902e604dc005804f019a03cc0718c751276250442f888b018a0cf40838c2881c7001c02780cd026e002c004802901e605cc0b881670226519c0718c6f052a0d642aa833d01720de4441885d25220ab4244808680a30cf40b9805081c70cf4005813711ee23fc49b888b01c6041c63740f38a1e1554632867711da026c07980f9037d03ce19e830301e503e619e817301e703e462c40cd80124ec494681d1011e00a405f800b28f60f2c28781bf11da02ce9d8812128f60f8c1e683e8809f02cc0038009026e002c0148209019a04c428187d9220a013c05f841d079609ca066cc8518ba31fc071893b10be30b4062c6d5067a089c14082ae81670824003800b026e3174004802927624a3408581d1011e05c419e850f037e0c0c6168c69044e01d614a8197020d00a61048009005204c488280af026e002c03a80c5092e02cc13f833d18de31541ac83791106211405c80cc818b001c005813718ba00240148131220a02bc0798c4d039e507a014c209000e002c1f68075001204dc01480c5192647141db811d0b5a23b43e0865d0136147c91b923d01f6006208ec1370016001c014800900ea0fb40628c93076e4714476809b0f8211a432e922d24523fbc07dc5e702dd031664087bb251a31dc057845907f219bc20b88af109a51bc628402980ea0314003800b07da0cf409b80fb0f8200a427684ef191a23b4071865d128206d44458051820e31aa014c7c1001604dc028845711da026c28f8e770cba41b400c81b5046e00a49d980b90c6e0f5a028c57f28ca16cc47a88ff2542222c08e8c6f1c461a241fc8051089d047619e810786b20de207dc00700160024a3a805ba7624a340e8808f00b6195400c88ec818b001c00583ed067a002409b8c5d18fe11bc27780c5190a038c06086d51276042c42f87c101e64a446348303025623b2079c227185903169d887bb251a042c63b844b015e19bc365849311962124a378c4c80eb0024003800b041201d40989105015e31cc05980c504fe0cf46408c870b6a31a2062c33d1936324c2da8c6e81670c0c0dd40758166001c0058009026e082419e88ed0136197428f8017003201d406283b10baa4a9403f81bf06060f0c1bc88811106250c49b80e3037901d6234833d01e2033c03a40e398ea10241f08c5c8197026c234865d002e4fdc07840b998ca089c61940b3801600242d080b1a762048494685790ee6072ca35805b0b3e05842f08efe800f0024161832306720c7c30f81210216032ca2980c907ca002c09b820901661194058800d019e001c61b8c4501e630fa003c00b041204a407180070b0202e2003c209001604dc62f8007185d02e605c80f38daa18242d240b9841204dc01c8c2706b603cc2d680b918b203ec49a884f1e924d1207dc47b0cde0472079c13701e616cc27787c128d23182079c2a711fd038e104800b026e31946198007844e001c2d6802911d902ce10482c306460ce430f81210196514c06483e5001604dc23280b1019e0f0c03a8c37188a181461f40758786)))) (q (q (ReplayFast.packedGroup 6 0x15dc064800d0022160c0128007042200d45c28b350b362d1c009c229019e030a008c025000600ac00382110412083c0088afd16262e1c006869b0c3e004ca3b8b8d16b2042c5c080a516c50096001803a8033004c232804c802b1f041804011842200440018015000e00ec2478124800f000c00340158022000c0284011800600ac029800300560b0c18f82110412001c01d87c128d22c32006c0030089002e001803b005604745a1861f28ee042c2618b3a80070054001803700221ed4012800b16b208345f5400b804a1ed43d78003006e002c008802f002a168401480a10f1a00b48be8019060e083c0064029830e082c0c84025802a1ebc0058011005e0444049401991320c84393817d1d9204143a984b480231ed400a800b0916143c00c80110412078a008cebd00321ed4001803700c244a418f80110f6a01cc3da87af007a4ba4012820f1769009611387b50b5e083c8a4823b17f100663d783db010e1dcc0e583db06a6112c63b928d27620dcc037400b800600543da800b04123252005c003002a1ed4108819f0032002c03240198f6e1ed46ec401580061ebc00a801900520844104812500962c3200cc0150f5e168400c802f070a51a418f801d8586226200cc015000608440d74015802a018400180370f5e0064014820918c1006600a8003006e0824012401580061ebc00a8019003a017c014c31928d20ca418f804f02fe0a841b2401d803200543db8028803300543d7801d089631dc08886cb0cde082400c401d802a000c00e81030f6e0824649401d802a16bc00180370f5e1edc1048c5518de324c287831928d2092c18f8c330476054462282272291005600180370eea1ebc0e6838501d642e42ce8393077a448c00a93a50dfe1a2406780ab029a058c362854f041e169c2d8801d0af22f545e18c09064e02b200ec01d0f6e366200ec7b7250a370c43687e508f900360a28afd182e015c08b910080130d9c0af40038006029c00187af007e0c143778f4d008e23b2001c01d001200fca09867f041e1ac401c87b50b62015c118800280131ed400e80390b5e16c4108820f15fa00242348c0480132f2403c8009001a000a004cbb5180a002432e809b26da3fba01fc01d007200f61078190803f08949af905504ed007600f8039003a07ac031401d803e00e43d7801d012e056c0d2820f042203fc2bf8aeb15ea041c572835b09de01b200ec7b7003e00e43d780a7007a0d5400e820b034500f606d8ba2804b018402d401f841200fc04b803902b64f940d280a30afe1ebc2d085af0b62083c1bb837500f6009400f803d03d207b45c983f904c211bc14a8b9908d2147c7d78fb310f501ee2bf806100db4e940a69123019e0ef434483930dfe01ec9428bbb17de2f3413083f900d901ee436886f0fca2364265406780f60e4a01fc0390f5e1edc104803f03bd016e3db8c64807f018415180da8073082403387af022200e41088c770cde112c365805b033603fc3da8b79011600fc5b1405b8072019c25c85a118e602c4005d3b1024251ec03084c10f6a1ebc2258353251a04441c48c770cde1b2c94693b103a2023c08580af0016016c6828cc5285e363a02dcd85007f4ec4085928d015e134a01cc0670a82082403387af21be00e410880a7007e112c3658b0315fe2c04582833b251a4ec4057810b066500e603387af022251d486f805a80334a340579455034a006401c8c5d010230da00cd3b102164a34057809d00323124a178c24813b30f42698c3880330cec9d8810b251a02bc07e84c300320aca036c3bd22461a241ef406780ce01b4049c211030d021e10484e680db019c2d0806d03ba11a432e809b1fde08dc9aa85af001101b60ca806780ce014c036806700a6032425c87af05860c7c03580cb11d901ae38e8f3280cf01ac033806d842208240d1406780d6029c25c83dd013e42e49d291230d12196c47d85ed019e019c2348307045e1edc2d8821109362c82033c7b70afe019a035c7af00d601b404d81dd08d2147c32e800b281206d49d982370f6e16bc1049041186501b6476806b8f6e15fc25c83dd0b3a0dc49d291230d121a5c7828163019e044c065806781f20dd46d38d39015a33fa02bc079179101460038062809b0b0c18f861f019202ea01dc21100750116a29802a807700ec01580070b42018408a8209160500ee151802b08ca001c01d80970f82013430f82c300a6042c19c80350236030402285570056038c441893700da23b2026c0db00c500ee015804d08ca001c01d811b083e0824589404584122c2a01dc02b05860c8c18f861f021603242bf84b9000e00ec060805103ae07e4078810f008a02f2028c0cf061e2cbc5a080c3170100eea29861f01922e3459a8b4700ae030c01d80cf06c6067409d404d800e04741078afd048204c201ac209162100ae104802b000e00bc10880ff006a03640268b0902aa021c580404d826e001c017821122464e9402583ff08c6033c0a686ff00a201345b98b7116ee0e5c94c85a4809b08442c0812d009901462d690b90f820c1c8f6404d805e08442c08067021a2e1201ac007042203fc015802f006a019c0268b0902aa2c0458985850a110136003821100ce00bc02680510126027403593e709de0d24597409d970a2dec192860481272dc45bb838f0c0901ae2bf80070422) (ReplayFast.packedGroup 6 0x5202049c3f50025015e825813b0222015c02f8061156a0d7c33b93d681170fc4009405b822e016c01d8341262a220c4228305000609841a48395015603ec34d84650aba02b40a593d90d963d3400880af04e2007c8b14011908a2064008406d80da020e0ee801280db1ebc7ba803b0016045c064853101f611bc1a7811d003a01d427880ab025a060c33b806d02c2020c2be83f9014e14c407d8f750076157408b834f00da0584041853303ce02bca3788431092219c0e182da810717dc899912d22621a743a387a4805300a4043802100761a6c05580390016010e021850b002500e61a481168053008401d8341022e22640118149057201c2011c1490015006601f805f00c204ec09a4013802623b4186801927d600c200cc013010623b2009c8ed0002004c063808b0092032c06a8029004200e40af83410b69004e04e80b1000202a401480130f5e008401c80190126082c0038022813b081c049401981263b6c00c40138126004c04e402588ca10c41d2809e8027024c05480290026006610380b08027008401c8053004a00641a480128153008401c87b3003203dc4a7888b283e004a04ec20b0045020e10584770045016e010805b276e008202dc51b0105008e02d809d18061f240118b9918b64c2a011c09d1806008c02d409d80b6027404580a9180a1ecc0598bff0b1223b41b68945179e033c0618bbc81670274045947711d902a602d809d042a022a04ec76b00b60d6447680a9013a5094a0a93a5066a11045788bfb0aa2159c0a68bff0dfe2ff42c383f908de3b5446988db10ea21c418a82de8153016c60280a90f66016c476859708d61f34178928b27962ff45ff84ed016502a69f58af0813b1f1462d408b820623b423593eb0f9a2d6c17d81548107008c476407d8256081c043803b01560d2c2134077840e01b2038c11701ee00da034c369048e1e7a02ac107047600fa003c34f00d207340038775274a448c1b8805507ba17b449480a8800f0d0434d8007020a023c07f81290319001e1a080690d3614c403b8071000e00d2038c0690d3614c40e9809d00ee0d3c3bd808b0f66003406d867709e2020c0f08139024e12f410c818500fa01c4078935508d21ac435b85210569020e05781d3013a054c2b081290f661dec00686770a62036c27880bb069e1dac05e884710962124409883f119221fc49e85490d96035c07382930106042c0cc82cd044a4d54098825a810714c406d846f03a60274278815303421244041838b005211a432e83f1076611d2073c46f09e22004169852f0a52115c20c84c90716123401483b3034219740ec40d784c200b205dc8d3108a02ec05780bda8de00b205dc8db102a0d3c0f081390216049c0d084bd010603c423480288117158409493d70b6a19dc0154077817a03641dd80b5068204a433b944a80ab4e9403b9122805f008402a8097000200bc092903f025e0c140ee81411df60eac8d5402f82a203540898101005e1a4c02480bb25ea252c42a808b09c2018a02ac021040e00ec0c5816902ba02ec0808001024a0d3c29880dd00aa00bc2ce83712246042478280d701cd015602a92951d6105a6103803b02d2062c0ae416980d200020b3c8370b7905961af835b005904ee09d811082bf1ecc014409d82be02720b1c20b0095058611c823b0906029a0afc69b00610576088820b012d056e89180d7078204cc000415584162fb2059c46f01650186030933d1779054601d814f840a04420a5c003028b0d049eb41418716008400b803882771ecc02f41378e2e1b94583829b0ebe0c7c0ae41358b1a030a001c0031be504c6001825c8043000c0104031800600c2096c003029d04ae001939e8253000c8c341258006398a090c0031335047e0018d96823b000c587411b80062cca08cc00319bd045e0018c52822b000c5a241138006354a088c003183d043e0018dca821b000c697410780062fd2082c0031b15040e0018d828203000c6ce40ff8006367a07ec0031b7503ee0018c8a81f3000c5be40eb80063642071c0031a8d03760018dce81b7000c6e840d980063432065c0031b6103260018c908183000c60c40bd8006370205dc0031ba902d60018dd68163000c63c40ad80062e82055c0031905029e0018c6c814b000c5c140a380062d7a050c003171502760018af8812f000c5c4409380062daa047c00319ed022e0018d10810f000c62140818006342203dc003163d01e60018ccc80e7000c651406f8006327a036c003186101960018cae80c7000c667406180062f1202fc0031841016e0018c0080af000c60540518006304a027c00319a101360018cc88097000c5d9404780063302022c0031a7d00fe0018bd6807b000c6a6403b8006325a01cc0031b6500de0018c98806b000c6e3402f8006376a016c0031aa900ae0018d128053000c6da40258006369200cc0031a6d004e0018cfc8023391c0ed400180060002005c003001500360018284801749ec64c40078f6616d2001c003041e0844003801100162bac120820f001608440038aeb0006507c094400b800e084410480ff001a000c01580070052002c00c8003005615dc06480110b060094003821116822dec597859b0025002e00880070422000c2d286d5126a24ec4a1885f01ee002a014c0030022001c1088209083e2c02006c0030056)) (q (ReplayFast.packedGroup 6 0x5e003800100f6046c00a82ef0141005603a803280230454105869b007d00261a08007000240fc004803f0022031c086812106f2220402480d5128600f4211802c8023081408b40098022042c000903f06821194002855d0ed6001c010801b08de005c1cc80910012081400a803700e204d44a380cf004500563e0805a801302b40698019002a00240584017824604cc085903f0682031c0ad84bd003e00940308055020e017c1308016804b007c1ad855d038a0094015813101fe0c14078805d283d009607b8947004720640ed80af03de004a00fc04b00c9006e0008011207e001c099801f0036031c06082050191007e09983410036036408f80c104c20714102941f019222040ad808d0169006e0108059005202dc0698043003100260ac8008802f161c349870900d100460008007000a15742328341003611fc00f8017018e0bfc00a8261207e0084008820501a60062008d03f015a01c44a3828f0021005e130903f068211940838065060a005c1028011014e251c06a8024803f006c0028007003e000200bc09b002e03cc32e84ab286240f200fc361068211942ae814527b2507c182866f0d96220c1658845044a12ac8008f588023211449b889d0d960b2c00880af003d006e000903f0046006c0474023818e0e6200dc001000a0d6c037830508ca157400382d104763bec0a293d9221a46e4337848d0d6a006c04291aa8037001423f800101d2038404d809508624994165400f8d360002005c0f7006900160078043000e0004005801b0a62009c1e48165005e0d0402183791102220c4a18005007e007607b805e800b0f240178005041600c2002c937069a19bc2cd81cd08e6140437a84ff01de04fca4a8465000a12f4214817b0189006e021802101ba036c1a0835f06f222044a180f701c5002e182839502860124005400f800e0004007801b003a031c0118051041603e2011c021209600540b28023007e3b0c02f402381a2008482580c7002a00840ae820b0616159408a80a1006203dc23280cd0171006e0008531032602ec011400f800e00040178341003614c404080e301d6043c2da834901b603f43e0800f00a6008a00dc02f0682001c000801d00360e5406a80eb021e16d406d401b8002001c00e8121005e0d041bc8881109e006c04080e301d6013408785b509c20b0406d401b800e00bc1a0812106f222044a1801b0f820104086802581ee03fa00dc01b004901060208079009716d4027404182420de4440884f0082036401e82a901690096051820b020d006e003802f068204841bc8883126e006c037807300f2012c1a485b5069a011c027866f0212009200dc007005e0d0400d8041014a082c06040418b6a02f402f40338f82006e1ff801a803b002c1ca88988017014410280fa800f00040038395060a019c00580630751002e25580010f5e002c003800f060a02a406a8395003a119403680411cfa00cc2ea86f308c2092c16581b1010a0242019c305015200cc044806b0eca0ca418f851f013901061958deb00d61bcc02080330d2a1aea036c3050cba196c09e83b927b5019e06b8006801f0c141a7903f24e604bca1e81dd0756003c2998fbd01da03a405f832902ae06dca0b87a900fe1d0c045400d810e08140418060800f007404b800100ce003408d820b040e0184003808680cf002c021801d0f5e0004036822107fe026423180670036024c045804d0e8e05da036c0270047008c07c4027800214c444c4023840e03ea006c00d08d2004a006c01d00161ebc00680650146006c10380a6801b007404b8001001a01ec1058077000e012a006c001012e0074005855d00861dac3d7801b001a008c08a400d825a003408e80a508de002200dc0430442026423188fb00ce024c0458747010900262c381c70036034c07380088047081c08b400d840e01b444c400b803a025c00080210f66003405080c30276001c005400d8f5e0004182800d01ca004a006c0f50dfe0004182802126aa007404b87b301fe00b400682610262032c0b283410ed61ebc232903f0276071401180b501e2027c013943123661a843b2851f0025008e0108001207e008a07ac001060a008407a8143004701240118205027503d6000830500424d5400e80970f6603fc00681310196059405a80f508ca40fc09d8101038a03c2080c131020246cc15b91b68203511c9e291fc81eb000418280de81e3161c237802d04c203d4135885104460e3422680f081eb10e422280f1a35a468c8f140e7904a209c43a88550892088a065c021012e00043d980db0a620e5405e813a803b0004065819301760d3c00e8001019602ec0c980210f5e0c04018800b840e002a06fc0630025035e00b80128197032c01080010f5e0c0409d82050015032e00080c700421ebc180813b012e030e3d980bd8416028204bc001004200bc04b80c702ba02ee1b6830b0ada14cc0fe925502ea037c25b4097804200ec000802f0176064c1038096817700840a840a98f8204da035c7c100d5003e007822c811b0d840464043808603d428387c30e3e48d4054845d00fe4cf447140438086000205bc205005102ce10380308163029c102810680c7026c010800103ba197400b814723460214037806300e6011c02580b7012207c406a93548153164c0b3409f85b20b5499d409d8956) (q (ReplayFast.packedGroup 3 0x1d403e80bb0416015a001c003005e0d04002855d0012001c0908379028a22044a1800d001619dc03781190066003a005c0070012000c017800d068204841bc88811286011c0228033001500360558039010d000e00680030012001c017834b04c20d9c1a49315008e0414440823b109e50ca001c00d03d600240028007005e000c022855d0cee0512006c009001a0002007c0f7005500360f5800d0165002601080090002003c00a801100750056063802e802300840048001001e40fc0a7400f8012000434d802102b9002600480010022003c00a80171131005644c8341000e00040b1820b262a220400a89430039) (ReplayFast.packedGroup 0 0x9933d0006000400282ff0012037a002c0090062000c00380010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36789 : (runProg 6 (evenMask 217) (s36789,get4 s36789 0) p36789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h28 h32 h36 h39 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3401,Z6678,(R u1 Z3 1)⟩,⟨Z776,Z4248,(R Z7731 u28 28),Z776⟩,⟨Z1924,(R Z5152 u36 36),Z1924,Z1924⟩,⟨(R u49 Z2528 49),Z5989,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3614,Z6893,(R u65 Z130 65)⟩,⟨Z1161,(R Z4562 u36 36),Z1161,Z1161⟩,⟨Z2144,Z5279,Z2144,Z2144⟩,⟨(R u120 Z2772 120),Z6154,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R Z7204 u28 28),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),(R Z4923 u87 87),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2271 124),(R Z5476 u86 86),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3011,Z6380,Z3011,Z3011⟩⟩,⟨⟨Z560,Z4095,Z7542,Z560⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5041,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5666 u36 36),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3181,Z6556,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z6723,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4310 u84 84),Z7804,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1960,Z5186,Z1960,Z1960⟩,⟨(R u49 Z2576 49),Z6016,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R Z6991 u28 28),(R u1 Z206 1)⟩,⟨Z1304,Z4600,Z1304,Z1304⟩,⟨Z2177,(R (R (R Z5330 u36 36) u84 84) u87 87),Z2177,Z2177⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6196,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z486,Z3847,(R Z7309 u28 28),Z486⟩,⟨(R u93 Z1485 93),(R Z4950 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2290,(R Z5516 u87 87),Z2290,Z2290⟩,⟨(R u124 Z3032 124),Z6416,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4131 u86 86),Z7560,(R Z589 u28 28)⟩,⟨Z1752,Z5068,Z1752,Z1752⟩,⟨Z2435,Z5707,Z2435,Z2435⟩,⟨Z3254,Z6588,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z6799,(R u1 Z45 1)⟩,⟨Z959,(R Z4367 u86 86),Z7835,Z959⟩,⟨(R u39 Z1986 39),(R Z5216 u86 86),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2614 113),Z6070,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3696,(R Z7084 u28 28),(R u72 Z277 72)⟩,⟨Z1349,Z4674,Z1349,Z1349⟩,⟨Z2205,(R Z5385 u84 84),Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z6232,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z506,Z3879,Z7390,Z506⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z4972 u87 87),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 Z2320 109),(R Z5557 u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3085 124),Z6448,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4169,Z7608,(R Z617 u80 80)⟩,⟨Z1815,(R Z5095 u86 86),Z1815,Z1815⟩,⟨(R Z2486 u80 80),Z5802,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6614,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,Z6858,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4447,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u120 Z2070 120),Z5241,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2705,Z6102,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z383 72),Z3727,(R Z7123 u28 28),(R u72 Z383 72)⟩,⟨(R Z1384 u28 28),Z4731,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2236,(R (R Z5430 u86 86) u87 87),Z2236,Z2236⟩,⟨(R u124 Z2973 124),Z6349,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z537,(R Z4058 u84 84),(R Z7520 u28 28),Z537⟩,⟨(R u29 Z1564 29),Z5000,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),(R Z5612 u36 36),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3101 124),(R Z6524 u28 28),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4216 u36 36),(R Z7696 u28 28),(R Z718 u80 80)⟩,⟨Z1859,Z5118,Z1859,Z1859⟩,⟨(R u113 Z2512 113),Z5942,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z6648,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3420,Z6683,(R u1 Z11 1)⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R Z4258 u84 84) u87 87),Z7747,(R u32 (R u16 Z787 16) 32)⟩,⟨Z1935,Z5159,Z1935,Z1935⟩,⟨(R u49 Z2532 49),Z5994,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3618,(R Z6948 u28 28),(R Z165 u36 36)⟩,⟨(R Z1170 u24 24),(R Z4570 u36 36),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2152,Z5292,Z2152,Z2152⟩,⟨Z2787,Z6164,Z2787,Z2787⟩⟩,⟨⟨Z455,Z3793,Z7209,Z455⟩,⟨(R u29 Z1469 29),Z4928,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R Z5489 u86 86),Z2275,Z2275⟩,⟨Z3018,Z6385,Z3018,Z3018⟩⟩,⟨⟨Z564,Z4103,Z7546,Z564⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5049,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2394 45),Z5674,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3206,Z6562,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z6742,(R u65 Z32 65)⟩,⟨Z906,(R (R Z4330 u36 36) u86 86),Z7811,Z906⟩,⟨Z1968,(R Z5196 u84 84),Z1968,Z1968⟩,⟨(R u49 Z2586 49),Z6024,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,Z7012,(R u65 Z232 65)⟩,⟨Z1317,Z4615,Z1317,Z1317⟩,⟨Z2181,(R Z5347 u84 84),Z2181,Z2181⟩,⟨(R u120 Z2877 120),Z6206,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z492,Z3855,Z7317,Z492⟩,⟨(R u93 Z1489 93),(R Z4954 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),(R Z5523 u87 87),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3037,Z6424,Z3037,Z3037⟩⟩,⟨⟨Z599,Z4142,Z7566,Z599⟩,⟨Z1759,(R Z5075 u84 84),Z1759,Z1759⟩,⟨(R u16 Z2450 16),(R Z5760 u36 36),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3260,Z6597,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z6805,(R u65 Z65 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4395 u87 87),Z7846,(R (R Z983 u84 84) u87 87)⟩,⟨(R u39 Z1993 39),(R Z5223 u87 87),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2628,Z6078,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z288 72),Z3710,Z7088,(R u72 Z288 72)⟩,⟨Z1356,Z4687,Z1356,Z1356⟩,⟨Z2211,(R Z5398 u84 84),Z2211,Z2211⟩,⟨Z2942,Z6254,Z2942,Z2942⟩⟩,⟨⟨Z510,Z3883,Z7494,Z510⟩,⟨(R u29 Z1508 29),(R Z4978 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R Z5570 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3089 124),(R Z6498 u28 28),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4182,Z7614,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1847,(R Z5101 u86 86),Z1847,Z1847⟩,⟨(R u49 Z2494 49),Z5816,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u124 Z3302 124),Z6626,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,Z6865,(R u1 Z102 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4467,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5249,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u113 Z2719 113),(R Z6128 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3735,Z7144,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1394,(R Z4906 u86 86),Z1394,Z1394⟩,⟨Z2240,(R Z5437 u86 86),Z2240,Z2240⟩,⟨Z2979,(R Z6357 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z543,(R Z4066 u87 87),Z7524,Z543⟩,⟨(R u29 Z1568 29),(R Z5015 u36 36),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z5620,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,Z6533,Z3105,Z3105⟩⟩,⟨⟨Z722,Z4226,(R Z7706 u28 28),Z722⟩,⟨Z1863,Z5125,Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z5956,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6656,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z6696,(R u65 Z20 65)⟩,⟨(R u32 (R u16 Z796 16) 32),(R (R Z4276 u36 36) u84 84),Z7771,(R u32 (R u16 Z796 16) 32)⟩,⟨Z1943,Z5172,Z1943,Z1943⟩,⟨(R u113 Z2553 113),Z6000,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3633,Z6955,(R u72 Z174 72)⟩,⟨Z1174,(R Z4584 u36 36),Z1174,Z1174⟩,⟨Z2158,Z5298,Z2158,Z2158⟩,⟨(R u39 Z2806 39),Z6177,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z471,Z3799,Z7221,Z471⟩,⟨(R u29 Z1475 29),Z4935,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2279,(R Z5501 u86 86),Z2279,Z2279⟩,⟨(R Z3022 u60 60),Z6393,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z569,Z4116,Z7551,Z569⟩,⟨(R Z1733 u36 36),(R Z5058 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u45 Z2398 45),Z5688,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z6568,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R Z6753 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4345 u86 86),Z7819,(R (R Z931 u84 84) u86 86)⟩,⟨Z1973,(R Z5203 u84 84),Z1973,Z1973⟩,⟨(R u49 Z2590 49),Z6034,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,Z3680,Z7026,Z256⟩,⟨(R Z1330 u28 28),Z4649,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2185,(R (R Z5373 u36 36) u84 84),Z2185,Z2185⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6214,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z498,Z3866,Z7325,Z498⟩,⟨(R u93 Z1493 93),(R Z4960 u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z5530 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z6432,Z3044,Z3044⟩⟩,⟨⟨Z606,(R Z4152 u36 36),(R Z7583 u28 28),Z606⟩,⟨Z1763,(R Z5082 u84 84),Z1763,Z1763⟩,⟨(R u16 Z2455 16),(R Z5774 u36 36),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3267,Z6602,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z6814,(R u65 Z69 65)⟩,⟨(R Z988 u87 87),(R Z4403 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z1999 39),(R Z5229 u87 87),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6088,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R u39 Z315 39),Z3716,Z7092,(R u39 Z315 39)⟩,⟨Z1360,Z4692,Z1360,Z1360⟩,⟨Z2219,(R Z5411 u84 84),Z2219,Z2219⟩,⟨Z2956,Z6268,Z2956,Z2956⟩⟩,⟨⟨Z519,Z3887,Z7500,Z519⟩,⟨(R u93 Z1533 93),Z4984,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,(R Z5576 u87 87),Z2329,Z2329⟩,⟨(R u124 Z3093 124),(R Z6508 u28 28),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4190 u84 84),Z7619,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1851,(R Z5106 u87 87),Z1851,Z1851⟩,⟨(R u49 Z2499 49),Z5846,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3318,Z6634,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z6870,(R u65 Z116 65)⟩,⟨Z1114,Z4486,Z1114,Z1114⟩,⟨Z2107,Z5257,Z2107,Z2107⟩,⟨Z2742,Z6136,Z2742,Z2742⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3741,Z7158,(R (R u72 Z401 72) u80 80)⟩,⟨Z1406,(R Z4911 u36 36),Z1406,Z1406⟩,⟨Z2246,(R Z5445 u86 86),Z2246,Z2246⟩,⟨(R u124 Z2986 124),Z6365,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z547,Z4075,Z7533,Z547⟩,⟨(R u93 Z1595 93),Z5022,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2361 109),Z5637,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6540,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z741,Z4230,(R Z7717 u28 28),Z741⟩,⟨Z1867,Z5131,Z1867,Z1867⟩,⟨(R u113 Z2520 113),Z5964,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z6705,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4288 u84 84),Z7793,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1949,Z5178,Z1949,Z1949⟩,⟨(R u113 Z2557 113),Z6006,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z3641,Z6963,Z182⟩,⟨(R u93 Z1286 93),Z4595,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z5306,Z2170,Z2170⟩,⟨(R (R Z2839 u87 87) u103 103),Z6184,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z478,Z3813,Z7274,Z478⟩,⟨(R u29 Z1480 29),(R Z4943 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u124 Z2284 124),(R (R Z5511 u36 36) u87 87),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3028 124),(R Z6406 u28 28),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4123,Z7556,(R u16 Z576 16)⟩,⟨Z1737,(R Z5063 u36 36),Z1737,Z1737⟩,⟨(R u109 Z2420 109),Z5696,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3233,Z6578,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z6761,(R u1 Z41 1)⟩,⟨Z936,(R Z4351 u86 86),Z7827,Z936⟩,⟨(R u39 Z1980 39),(R Z5210 u86 86),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2604 113),(R Z6060 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3686,Z7039,(R Z269 u8 8)⟩,⟨Z1343,Z4655,Z1343,Z1343⟩,⟨Z2189,(R (R Z5380 u36 36) u84 84),Z2189,Z2189⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6222,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z502,Z3875,(R Z7349 u28 28),Z502⟩,⟨Z1500,(R Z4966 u87 87),Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R (R Z5549 u36 36) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3081 124),Z6440,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4163,(R Z7587 u28 28),(R Z613 u80 80)⟩,⟨Z1800,(R Z5089 u86 86),Z1800,Z1800⟩,⟨Z2482,Z5796,Z2482,Z2482⟩,⟨(R (R Z3285 u56 56) u60 60),Z6606,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3543,(R Z6833 u28 28),Z88⟩,⟨Z1005,(R Z4418 u87 87),Z1005,Z1005⟩,⟨(R u39 Z2032 39),Z5235,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2662 124),Z6096,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z331 72),Z3722,Z7101,(R u72 Z331 72)⟩,⟨Z1380,Z4706,Z1380,Z1380⟩,⟨Z2230,(R (R Z5422 u86 86) u87 87),Z2230,Z2230⟩,⟨(R Z2968 u60 60),Z6282,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z531,Z4052,(R Z7516 u28 28),Z531⟩,⟨(R u32 (R u29 Z1554 29) 32),Z4990,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u45 Z2333 45),Z5589,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3097 124),(R Z6514 u28 28),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z689,(R Z4198 u87 87),Z7625,Z689⟩,⟨Z1855,(R Z5113 u87 87),Z1855,Z1855⟩,⟨(R u113 Z2508 113),Z5862,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,Z6640,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z6876,(R u65 Z126 65)⟩,⟨(R Z1118 u24 24),Z4496,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5272 u36 36),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2755 u56 56),Z6146,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,Z7166,(R u1 Z415 1)⟩,⟨Z1410,Z4916,Z1410,Z1410⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5453 u86 86),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z2990,Z6370,Z2990,Z2990⟩⟩,⟨⟨Z555,Z4086,Z7538,Z555⟩,⟨(R u32 (R (R Z1628 u24 24) u28 28) 32),Z5028,(R u32 (R (R Z1628 u24 24) u28 28) 32),(R u32 (R (R Z1628 u24 24) u28 28) 32)⟩,⟨(R u109 Z2365 109),Z5645,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6546,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),Z4235,(R Z7725 u28 28),(R Z771 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5137,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z6672,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z6680,(R u1 Z5 1)⟩,⟨(R u16 Z778 16),Z4251,Z7734,(R u16 Z778 16)⟩,⟨Z1925,(R Z5155 u36 36),Z1925,Z1925⟩,⟨(R u49 Z2529 49),Z5990,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z3615,Z6900,Z141⟩,⟨Z1165,(R Z4564 u36 36),Z1165,Z1165⟩,⟨Z2145,Z5280,Z2145,Z2145⟩,⟨(R u120 Z2774 120),Z6156,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,Z7206,(R u65 Z441 65)⟩,⟨(R u124 Z1449 124),Z4924,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2272,(R Z5479 u86 86),Z2272,Z2272⟩,⟨Z3012,Z6381,Z3012,Z3012⟩⟩,⟨⟨Z561,Z4099,Z7543,Z561⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),(R Z5667 u36 36),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3182,Z6558,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z6734,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4314 u86 86) u87 87),Z7807,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,Z5192,Z1962,Z1962⟩,⟨(R u49 Z2577 49),Z6018,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,Z6994,(R u65 Z221 65)⟩,⟨Z1307,Z4602,Z1307,Z1307⟩,⟨Z2178,(R (R Z5335 u84 84) u87 87),Z2178,Z2178⟩,⟨(R u120 Z2874 120),Z6200,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z488,Z3848,Z7311,Z488⟩,⟨(R u93 Z1486 93),(R Z4951 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z5519 u87 87),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z6418,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z593,(R Z4134 u87 87),Z7562,Z593⟩,⟨Z1753,Z5071,Z1753,Z1753⟩,⟨(R u16 Z2442 16),(R Z5754 u36 36),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3256,Z6592,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z6801,(R u65 Z62 65)⟩,⟨Z960,(R Z4370 u87 87),Z7836,Z960⟩,⟨(R u39 Z1987 39),(R Z5217 u86 86),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2615 113),Z6072,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z3697,Z7085,Z282⟩,⟨Z1353,Z4675,Z1353,Z1353⟩,⟨Z2206,(R Z5388 u84 84),Z2206,Z2206⟩,⟨(R u113 Z2928 113),Z6238,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z507,Z3880,(R Z7490 u28 28),Z507⟩,⟨(R u29 Z1505 29),(R Z4973 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R Z5558 u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3086 124),(R Z6495 u28 28),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z618,Z4170,Z7611,Z618⟩,⟨(R Z1817 u103 103),(R Z5096 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2487 u80 80),Z5805,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨(R u124 Z3296 124),Z6616,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,Z6862,(R u1 Z99 1)⟩,⟨(R u29 Z1050 29),Z4450,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u72 Z2071 72),Z5242,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2708 113),Z6114,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3729,(R Z7127 u28 28),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1385 u28 28),Z4732,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2237,(R (R Z5433 u36 36) u86 86),Z2237,Z2237⟩,⟨(R u124 Z2975 124),Z6350,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z539,(R Z4062 u86 86),(R Z7521 u28 28),Z539⟩,⟨(R u29 Z1565 29),Z5001,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),(R Z5616 u36 36),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3102 124),(R Z6528 u28 28),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4218,(R Z7697 u28 28),(R Z719 u80 80)⟩,⟨Z1860,Z5120,Z1860,Z1860⟩,⟨(R u113 Z2513 113),Z5946,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,Z6650,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z6684,(R u1 Z12 1)⟩,⟨(R u32 (R u16 Z789 16) 32),(R Z4262 u84 84),Z7749,(R u32 (R u16 Z789 16) 32)⟩,⟨Z1936,Z5160,Z1936,Z1936⟩,⟨(R u113 Z2550 113),Z5996,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3619,Z6950,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1171 u24 24),(R Z4571 u36 36),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2154,Z5293,Z2154,Z2154⟩,⟨(R u39 Z2801 39),Z6168,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z459,Z3794,Z7211,Z459⟩,⟨(R u29 Z1470 29),Z4930,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2276 124),(R Z5493 u86 86),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3019,Z6386,Z3019,Z3019⟩⟩,⟨⟨Z565,Z4104,Z7547,Z565⟩,⟨Z1712,Z5050,Z1712,Z1712⟩,⟨(R u45 Z2395 45),Z5675,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3207,Z6564,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,Z6743,(R u65 Z34 65)⟩,⟨Z907,(R Z4334 u86 86),Z7814,Z907⟩,⟨Z1969,(R (R Z5198 u36 36) u84 84),Z1969,Z1969⟩,⟨(R u49 Z2587 49),Z6026,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7015,(R u65 Z233 65)⟩,⟨Z1327,Z4616,Z1327,Z1327⟩,⟨Z2182,(R Z5351 u84 84),Z2182,Z2182⟩,⟨(R u120 Z2878 120),Z6208,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z495,Z3856,Z7319,Z495⟩,⟨(R u93 Z1490 93),(R (R Z4956 u36 36) u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z5525 u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z6426,Z3038,Z3038⟩⟩,⟨⟨Z600,Z4143,(R Z7578 u28 28),Z600⟩,⟨Z1760,(R (R Z5078 u36 36) u84 84),Z1760,Z1760⟩,⟨Z2452,(R Z5768 u36 36),Z2452,Z2452⟩,⟨Z3261,Z6598,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R Z6807 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4400 u87 87),Z7847,(R (R Z984 u84 84) u87 87)⟩,⟨(R u39 Z1995 39),(R (R Z5225 u36 36) u87 87),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6080,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z291,Z3712,Z7089,Z291⟩,⟨Z1357,Z4689,Z1357,Z1357⟩,⟨Z2212,(R Z5402 u84 84),Z2212,Z2212⟩,⟨Z2946,Z6255,Z2946,Z2946⟩⟩,⟨⟨Z511,Z3884,Z7496,Z511⟩,⟨(R u29 Z1509 29),Z4979,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R Z5571 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3090 124),(R Z6500 u28 28),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4183,Z7615,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1848,(R Z5102 u87 87),Z1848,Z1848⟩,⟨(R u49 Z2496 49),Z5838,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u120 Z3304 120),Z6628,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z6866,(R u1 Z103 1)⟩,⟨Z1101,(R Z4476 u36 36),Z1101,Z1101⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5251,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u113 Z2720 113),Z6130,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3737,Z7147,(R u72 Z392 72)⟩,⟨Z1395,(R Z4907 u87 87),Z1395,Z1395⟩,⟨Z2241,(R Z5438 u86 86),Z2241,Z2241⟩,⟨(R u124 Z2983 124),(R Z6358 u28 28),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z544,(R Z4067 u87 87),Z7527,Z544⟩,⟨(R u29 Z1569 29),(R Z5016 u36 36),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5623,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6535,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,Z4227,(R Z7707 u28 28),Z724⟩,⟨Z1864,Z5126,Z1864,Z1864⟩,⟨(R u113 Z2517 113),Z5958,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z6658,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z6698,(R u65 Z21 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4278 u84 84),Z7778,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1945,Z5173,Z1945,Z1945⟩,⟨(R u113 Z2554 113),Z6001,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,Z3635,Z6956,Z176⟩,⟨Z1254,(R Z4586 u36 36),Z1254,Z1254⟩,⟨Z2159,Z5301,Z2159,Z2159⟩,⟨(R u39 Z2807 39),Z6178,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z472,Z3800,(R Z7241 u28 28),Z472⟩,⟨(R u29 Z1477 29),Z4936,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2280 124),(R Z5502 u86 86),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3023 u60 60),Z6396,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4118,Z7552,(R u16 Z570 16)⟩,⟨(R Z1734 u36 36),(R Z5059 u87 87),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u109 Z2409 109),Z5691,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3216,Z6570,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z6754,(R u1 Z38 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4346 u86 86),Z7823,(R (R Z932 u84 84) u86 86)⟩,⟨Z1974,(R Z5206 u84 84),Z1974,Z1974⟩,⟨(R u49 Z2591 49),Z6036,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z257,Z3682,Z7027,Z257⟩,⟨(R Z1333 u28 28),Z4651,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2186,(R (R Z5375 u36 36) u84 84),Z2186,Z2186⟩,⟨(R u120 Z2883 120),Z6216,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z499,Z3868,Z7327,Z499⟩,⟨(R u93 Z1494 93),(R Z4961 u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z5531 u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z6434,Z3051,Z3051⟩⟩,⟨⟨Z607,Z4154,(R Z7584 u28 28),Z607⟩,⟨Z1765,(R Z5083 u84 84),Z1765,Z1765⟩,⟨Z2456,(R Z5781 u36 36),Z2456,Z2456⟩,⟨(R u32 Z3268 32),Z6603,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z6815,(R u65 Z70 65)⟩,⟨Z992,(R Z4404 u87 87),Z992,Z992⟩,⟨(R u39 Z2001 39),(R Z5230 u87 87),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z6090,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),Z3718,Z7093,(R u39 Z320 39)⟩,⟨Z1375,Z4702,Z1375,Z1375⟩,⟨Z2223,(R Z5417 u84 84),Z2223,Z2223⟩,⟨Z2964,Z6270,Z2964,Z2964⟩⟩,⟨⟨Z522,Z3888,(R Z7512 u28 28),Z522⟩,⟨(R u93 Z1536 93),Z4985,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),(R Z5579 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3094 124),(R Z6510 u28 28),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z671,(R Z4194 u86 86),Z7620,Z671⟩,⟨Z1852,(R Z5108 u87 87),Z1852,Z1852⟩,⟨(R u49 Z2505 49),Z5852,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6636,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z6871,(R u65 Z117 65)⟩,⟨Z1115,Z4487,Z1115,Z1115⟩,⟨(R u109 Z2110 109),(R Z5268 u36 36),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2744,Z6138,Z2744,Z2744⟩⟩,⟨⟨Z406,Z3756,Z7162,Z406⟩,⟨Z1407,Z4912,Z1407,Z1407⟩,⟨Z2249,(R Z5447 u86 86),Z2249,Z2249⟩,⟨(R u124 Z2987 124),Z6366,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z548,(R Z4082 u36 36),Z7534,Z548⟩,⟨(R (R Z1604 u87 87) u96 96),Z5023,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u109 Z2362 109),Z5638,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6541,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,Z4231,(R Z7718 u28 28),Z750⟩,⟨Z1868,Z5132,Z1868,Z1868⟩,⟨(R u113 Z2521 113),Z5966,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z6708,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4292 u84 84),Z7798,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1951,Z5181,Z1951,Z1951⟩,⟨(R u113 Z2558 113),Z6008,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3642,Z6968,(R u72 Z185 72)⟩,⟨(R u93 Z1287 93),Z4596,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z5312,Z2171,Z2171⟩,⟨(R u120 Z2867 120),(R Z6189 u28 28),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z481,Z3823,Z7284,Z481⟩,⟨(R u29 Z1481 29),(R Z4945 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u124 Z2285 124),(R Z5512 u87 87),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3029 124),(R Z6408 u28 28),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4124,Z7557,(R u16 Z578 16)⟩,⟨Z1749,Z5064,Z1749,Z1749⟩,⟨(R u109 Z2421 109),Z5697,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3234,Z6580,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z6768 u28 28),(R u1 Z42 1)⟩,⟨Z941,(R Z4352 u86 86),Z7829,Z941⟩,⟨(R u39 Z1981 39),(R (R Z5212 u36 36) u86 86),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2605 113),Z6062,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3688,Z7054,(R Z270 u8 8)⟩,⟨Z1344,Z4656,Z1344,Z1344⟩,⟨Z2197,(R (R Z5381 u36 36) u84 84),Z2197,Z2197⟩,⟨(R u120 Z2887 120),Z6224,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z503,Z3876,(R Z7352 u28 28),Z503⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z4967 u87 87),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2317 109),(R Z5552 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3082 124),Z6444,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4165,Z7600,(R Z614 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5090 u86 86),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2483 u80 80),Z5797,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u124 Z3291 124),Z6608,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R Z6834 u28 28),(R u1 Z89 1)⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z4419 u87 87),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z5237 u36 36),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6098,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3724,Z7102,(R (R Z352 u87 87) u103 103)⟩,⟨(R Z1381 u28 28),Z4707,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2232,(R (R Z5424 u86 86) u87 87),Z2232,Z2232⟩,⟨(R Z2969 u60 60),Z6286,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z533,Z4054,(R Z7517 u28 28),Z533⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z4992 u36 36),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u45 Z2334 45),Z5593,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3098 124),(R Z6516 u28 28),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z696,Z4202,Z7626,Z696⟩,⟨Z1856,(R Z5114 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2509 113),Z5868,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z6642,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z6877,(R u65 Z127 65)⟩,⟨(R Z1119 u24 24),Z4506,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5275 u36 36),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2762 120),Z6148,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3762,Z7169,(R u1 Z421 1)⟩,⟨Z1411,Z4919,Z1411,Z1411⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z5464 u36 36) u86 86),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z2991,Z6372,Z2991,Z2991⟩⟩,⟨⟨Z556,Z4087,Z7539,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2381,Z5646,Z2381,Z2381⟩,⟨Z3158,Z6548,Z3158,Z3158⟩⟩,⟨⟨(R Z772 u80 80),Z4236,(R Z7726 u28 28),(R Z772 u80 80)⟩,⟨(R u109 Z1905 109),(R Z5148 u36 36),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3376,Z6674,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,Z6681,(R u1 Z6 1)⟩,⟨(R u32 (R u16 Z780 16) 32),Z4252,Z7740,(R u32 (R u16 Z780 16) 32)⟩,⟨Z1927,(R Z5156 u36 36),Z1927,Z1927⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3616,(R Z6906 u28 28),(R (R Z163 u8 8) u36 36)⟩,⟨Z1167,(R Z4566 u36 36),Z1167,Z1167⟩,⟨Z2150,Z5283,Z2150,Z2150⟩,⟨Z2777,Z6158,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z3773,Z7207,(R u65 Z446 65)⟩,⟨(R u124 Z1455 124),Z4925,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2273,(R Z5480 u86 86),Z2273,Z2273⟩,⟨Z3015,Z6382,Z3015,Z3015⟩⟩,⟨⟨Z562,Z4100,Z7544,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5045,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),(R Z5671 u36 36),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3183,Z6560,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z6735,(R u65 Z30 65)⟩,⟨Z883,(R (R Z4315 u86 86) u87 87),Z7808,Z883⟩,⟨Z1963,(R (R Z5194 u84 84) u87 87),Z1963,Z1963⟩,⟨(R u49 Z2578 49),Z6020,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,Z7008,(R u65 Z226 65)⟩,⟨Z1315,Z4603,Z1315,Z1315⟩,⟨Z2179,(R (R Z5342 u36 36) u84 84),Z2179,Z2179⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6202,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z489,Z3850,Z7312,Z489⟩,⟨(R u93 Z1487 93),(R (R Z4952 u86 86) u87 87),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R Z5520 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z6420,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z594,(R Z4135 u87 87),Z7563,Z594⟩,⟨Z1755,Z5072,Z1755,Z1755⟩,⟨(R u16 Z2444 16),(R Z5756 u36 36),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3258,Z6593,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z6802,(R u65 Z63 65)⟩,⟨Z962,(R Z4386 u87 87),Z7844,Z962⟩,⟨(R u39 Z1989 39),(R Z5220 u86 86),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2616 113),Z6074,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3707,Z7086,(R u72 Z284 72)⟩,⟨Z1354,Z4676,Z1354,Z1354⟩,⟨Z2209,(R Z5389 u84 84),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6240,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,Z3881,Z7492,Z508⟩,⟨(R u29 Z1506 29),(R Z4974 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),(R Z5566 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3087 124),(R Z6496 u28 28),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4171,Z7612,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1845,(R Z5097 u86 86),Z1845,Z1845⟩,⟨(R u49 Z2492 49),Z5809,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u120 Z3298 120),Z6620,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,Z6863,(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z4451,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5245,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u113 Z2713 113),Z6120,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3732,Z7138,(R u72 Z386 72)⟩,⟨Z1391,Z4904,Z1391,Z1391⟩,⟨Z2238,(R Z5434 u86 86),Z2238,Z2238⟩,⟨(R u124 Z2976 124),Z6351,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z541,(R Z4063 u86 86),Z7522,Z541⟩,⟨(R u29 Z1566 29),(R Z5012 u36 36),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z5618,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3103 124),(R Z6530 u28 28),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4219,(R Z7700 u28 28),(R Z720 u80 80)⟩,⟨Z1861,Z5121,Z1861,Z1861⟩,⟨(R u113 Z2514 113),Z5950,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z6652,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z6688,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),(R (R Z4274 u36 36) u84 84),Z7750,(R u16 Z790 16)⟩,⟨Z1937,Z5163,Z1937,Z1937⟩,⟨(R u113 Z2551 113),Z5997,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3620,Z6951,(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1172 u24 24),(R Z4572 u36 36),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,Z5296,Z2156,Z2156⟩,⟨Z2802,Z6170,Z2802,Z2802⟩⟩,⟨⟨Z462,Z3795,(R Z7216 u28 28),Z462⟩,⟨(R u29 Z1473 29),Z4931,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2277,(R Z5494 u86 86),Z2277,Z2277⟩,⟨(R Z3020 u60 60),Z6388,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4114,Z7548,(R u16 Z566 16)⟩,⟨Z1729,Z5056,Z1729,Z1729⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5678,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3208,Z6565,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z6750,Z35⟩,⟨Z929,(R Z4335 u86 86),Z7816,Z929⟩,⟨Z1971,(R Z5199 u84 84),Z1971,Z1971⟩,⟨(R u49 Z2588 49),Z6028,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3677,Z7017,Z244⟩,⟨(R Z1328 u28 28),Z4618,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2183,(R (R Z5353 u36 36) u84 84),Z2183,Z2183⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6210,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z496,Z3857,(R Z7321 u28 28),Z496⟩,⟨(R u93 Z1491 93),(R Z4957 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),(R Z5526 u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3042,Z6428,Z3042,Z3042⟩⟩,⟨⟨Z601,(R Z4150 u36 36),(R Z7580 u28 28),Z601⟩,⟨Z1761,(R Z5079 u84 84),Z1761,Z1761⟩,⟨(R u16 Z2453 16),(R Z5769 u36 36),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3263,Z6600,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,Z6811,(R u65 Z67 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4401 u87 87),Z7848,(R (R Z985 u84 84) u87 87)⟩,⟨(R u39 Z1996 39),(R Z5226 u87 87),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6082,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z298 u86 86),Z3713,Z7090,(R Z298 u86 86)⟩,⟨Z1358,Z4690,Z1358,Z1358⟩,⟨Z2213,(R Z5403 u84 84),Z2213,Z2213⟩,⟨Z2952,Z6256,Z2952,Z2952⟩⟩,⟨⟨Z512,Z3885,Z7497,Z512⟩,⟨(R u29 Z1510 29),(R Z4981 u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),(R Z5572 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3091 124),(R Z6502 u28 28),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4186,Z7617,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1849,(R Z5103 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2497 49),Z5841,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6630,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,Z6868,(R u1 Z104 1)⟩,⟨Z1105,Z4478,Z1105,Z1105⟩,⟨Z2083,Z5253,Z2083,Z2083⟩,⟨Z2731,Z6131,Z2731,Z2731⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3738,Z7151,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1396,Z4908,Z1396,Z1396⟩,⟨Z2242,(R Z5441 u86 86),Z2242,Z2242⟩,⟨(R u124 Z2984 124),(R Z6360 u28 28),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z545,Z4070,Z7531,Z545⟩,⟨(R u93 Z1591 93),(R Z5019 u36 36),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),Z5624,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z729 16),Z4228,(R Z7711 u28 28),(R u16 Z729 16)⟩,⟨Z1865,(R Z5128 u36 36),Z1865,Z1865⟩,⟨(R u113 Z2518 113),Z5960,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,Z6660,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,Z6700,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4280 u84 84),Z7786,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1946,Z5176,Z1946,Z1946⟩,⟨(R u113 Z2555 113),Z6002,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3637,Z6958,(R u72 Z178 72)⟩,⟨(R u29 Z1255 29),(R Z4587 u36 36),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,Z5302,Z2161,Z2161⟩,⟨(R u120 Z2815 120),Z6179,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z473,Z3803,(R Z7243 u28 28),Z473⟩,⟨(R u29 Z1478 29),(R (R Z4938 u84 84) u87 87),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 Z2282 124),(R Z5508 u86 86),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3024 u60 60),Z6399,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4119,Z7553,(R u16 Z572 16)⟩,⟨(R Z1735 u36 36),Z5060,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u109 Z2411 109),Z5692,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,Z6572,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z6757,(R u1 Z39 1)⟩,⟨(R Z933 u84 84),(R Z4347 u86 86),Z7825,(R Z933 u84 84)⟩,⟨Z1975,(R (R Z5208 u86 86) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2602 113),Z6050,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z266,Z3683,Z7029,Z266⟩,⟨Z1335,Z4652,Z1335,Z1335⟩,⟨Z2187,(R (R Z5376 u36 36) u84 84),Z2187,Z2187⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6217,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z500,Z3873,(R Z7345 u28 28),Z500⟩,⟨(R u93 Z1495 93),(R Z4964 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R (R Z5542 u36 36) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3079 124),Z6436,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z611,Z4155,(R Z7585 u28 28),Z611⟩,⟨(R Z1789 u36 36),(R Z5087 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2466,(R Z5782 u36 36),Z2466,Z2466⟩,⟨(R u32 Z3274 32),Z6604,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z6817,(R u65 Z71 65)⟩,⟨Z993,(R Z4414 u87 87),Z993,Z993⟩,⟨(R u39 Z2003 39),(R Z5233 u87 87),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6092,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3719,Z7094,(R Z321 u8 8)⟩,⟨Z1376,Z4703,Z1376,Z1376⟩,⟨Z2224,(R (R Z5418 u86 86) u87 87),Z2224,Z2224⟩,⟨Z2965,Z6274,Z2965,Z2965⟩⟩,⟨⟨Z524,Z4050,(R Z7513 u28 28),Z524⟩,⟨(R (R Z1552 u86 86) u96 96),Z4986,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2331 45),(R Z5580 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3095 124),(R Z6512 u28 28),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4195 u86 86),Z7622,(R u16 Z682 16)⟩,⟨Z1853,(R Z5109 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z5855,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6637,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z6873,(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),Z4494,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2115 109),(R Z5270 u36 36),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2753,Z6140,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3758,Z7163,(R u1 Z408 1)⟩,⟨Z1408,Z4914,Z1408,Z1408⟩,⟨Z2255,(R Z5448 u86 86),Z2255,Z2255⟩,⟨(R u124 Z2988 124),Z6367,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z550,(R Z4083 u36 36),Z7535,Z550⟩,⟨(R u32 (R u16 Z1616 16) 32),Z5024,(R u32 (R u16 Z1616 16) 32),(R u32 (R u16 Z1616 16) 32)⟩,⟨(R u109 Z2363 109),Z5641,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6542,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z767,Z4232,(R Z7722 u28 28),Z767⟩,⟨Z1869,Z5133,Z1869,Z1869⟩,⟨Z2522,Z5974,Z2522,Z2522⟩,⟨Z3359,Z6668,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,Z6712,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4294 u84 84),Z7799,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,Z5182,Z1956,Z1956⟩,⟨Z2574,Z6010,Z2574,Z2574⟩⟩,⟨⟨(R Z191 u84 84),Z3644,Z6970,(R Z191 u84 84)⟩,⟨(R u93 Z1292 93),Z4598,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,(R (R (R Z5317 u36 36) u84 84) u86 86),Z2172,Z2172⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6192 u28 28),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z483,Z3830,Z7285,Z483⟩,⟨(R u29 Z1483 29),(R Z4946 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2287 124),(R Z5514 u87 87),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3030 124),Z6410,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z580,(R Z4126 u84 84),Z7558,Z580⟩,⟨Z1750,Z5066,Z1750,Z1750⟩,⟨(R u109 Z2424 109),Z5700,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3235,Z6582,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R Z6795 u28 28),(R u1 Z43 1)⟩,⟨Z953,(R Z4362 u86 86),Z7831,Z953⟩,⟨(R u39 Z1983 39),(R Z5213 u86 86),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2612 113),Z6064,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3691,(R Z7057 u28 28),(R Z273 u8 8)⟩,⟨Z1347,Z4667,Z1347,Z1347⟩,⟨Z2198,(R Z5383 u84 84),Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6226,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z3877,Z7379,Z504⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z4969 u36 36) u87 87),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2318 109),(R Z5553 u87 87),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3083 124),Z6446,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z615,Z4166,Z7604,Z615⟩,⟨(R Z1813 u103 103),(R (R Z5092 u36 36) u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2484 u80 80),Z5800,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u120 Z3292 120),Z6610,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R Z6838 u28 28),(R u1 Z90 1)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4435,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u120 Z2068 120),Z5238,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6099,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u72 Z380 72),Z3725,Z7106,(R u72 Z380 72)⟩,⟨(R Z1382 u28 28),Z4708,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2233,(R (R Z5425 u86 86) u87 87),Z2233,Z2233⟩,⟨(R Z2970 u60 60),Z6289,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z534,Z4055,(R Z7518 u28 28),Z534⟩,⟨(R u32 (R u29 Z1556 29) 32),Z4993,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u45 Z2335 45),Z5596,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3099 124),(R Z6518 u28 28),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z714,Z4203,Z7629,Z714⟩,⟨Z1857,Z5115,Z1857,Z1857⟩,⟨(R u113 Z2510 113),Z5935,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z6644,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z6880,(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),Z4507,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2133,(R Z5276 u36 36),Z2133,Z2133⟩,⟨(R u120 Z2763 120),Z6150,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z429,Z3763,(R Z7177 u28 28),Z429⟩,⟨Z1412,Z4920,Z1412,Z1412⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z5468 u36 36) u86 86),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z2997,Z6374,Z2997,Z2997⟩⟩,⟨⟨Z557,Z4088,Z7540,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5037,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,Z5652,Z2382,Z2382⟩,⟨Z3169,Z6550,Z3169,Z3169⟩⟩,⟨⟨(R Z773 u80 80),Z4246,(R Z7728 u28 28),(R Z773 u80 80)⟩,⟨(R u109 Z1906 109),(R Z5150 u36 36),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2526 49),(R Z5986 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,Z6676,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z6682,(R u1 Z7 1)⟩,⟨(R u32 (R u16 Z783 16) 32),(R (R Z4254 u84 84) u86 86),Z7741,(R u32 (R u16 Z783 16) 32)⟩,⟨Z1928,Z5158,Z1928,Z1928⟩,⟨(R u49 Z2531 49),Z5993,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3617,Z6946,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1169 u24 24),(R Z4568 u36 36),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2151,Z5284,Z2151,Z2151⟩,⟨(R Z2785 u86 86),Z6160,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,Z7208,(R u65 Z447 65)⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z4927 u36 36),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u124 Z2274 124),(R Z5488 u86 86),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3017,Z6383,Z3017,Z3017⟩⟩,⟨⟨Z563,Z4102,Z7545,Z563⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5046,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5673,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3205,Z6561,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z6737 u28 28),(R u65 Z31 65)⟩,⟨Z894,(R Z4319 u86 86),Z7810,Z894⟩,⟨Z1967,(R Z5195 u84 84),Z1967,Z1967⟩,⟨(R u49 Z2579 49),Z6022,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7009,(R u65 Z227 65)⟩,⟨Z1316,Z4604,Z1316,Z1316⟩,⟨Z2180,(R Z5343 u84 84),Z2180,Z2180⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6204,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z491,Z3854,Z7316,Z491⟩,⟨(R u93 Z1488 93),(R Z4953 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),(R (R Z5522 u36 36) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3035 124),Z6422,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z595,Z4138,Z7565,Z595⟩,⟨Z1756,(R (R Z5074 u84 84) u87 87),Z1756,Z1756⟩,⟨(R u16 Z2445 16),(R Z5759 u36 36),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3259,Z6596,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,Z6803,(R u65 Z64 65)⟩,⟨Z982,(R Z4387 u87 87),Z7845,Z982⟩,⟨(R u39 Z1990 39),(R Z5222 u87 87),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2617 113),Z6076,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3708,Z7087,(R u72 Z286 72)⟩,⟨Z1355,Z4686,Z1355,Z1355⟩,⟨Z2210,(R Z5397 u84 84),Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z6252 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,Z3882,Z7493,Z509⟩,⟨(R u29 Z1507 29),(R Z4977 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R Z5567 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3088 124),(R Z6497 u28 28),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,Z7613,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1846,(R Z5100 u86 86),Z1846,Z1846⟩,⟨(R u49 Z2493 49),Z5810,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6624,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z6864,(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),Z4452,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u120 Z2073 120),Z5246,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2714 113),(R Z6126 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3733,Z7140,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1392,(R Z4905 u84 84),Z1392,Z1392⟩,⟨Z2239,(R Z5436 u86 86),Z2239,Z2239⟩,⟨Z2978,Z6352,Z2978,Z2978⟩⟩,⟨⟨Z542,(R Z4064 u86 86),Z7523,Z542⟩,⟨(R u29 Z1567 29),(R Z5014 u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z5619,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3104 124),(R Z6532 u28 28),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4220,(R Z7704 u28 28),(R Z721 u80 80)⟩,⟨Z1862,Z5122,Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z5954,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,Z6654,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,Z6692,(R u65 Z19 65)⟩,⟨(R u32 (R u16 Z793 16) 32),(R (R Z4275 u36 36) u84 84),Z7761,(R u32 (R u16 Z793 16) 32)⟩,⟨Z1940,Z5164,Z1940,Z1940⟩,⟨(R u113 Z2552 113),Z5998,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3632,Z6953,(R u72 Z172 72)⟩,⟨(R Z1173 u24 24),(R Z4583 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2157,Z5297,Z2157,Z2157⟩,⟨Z2805,Z6172,Z2805,Z2805⟩⟩,⟨⟨Z469,Z3797,Z7220,Z469⟩,⟨(R u29 Z1474 29),Z4932,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2278 124),(R Z5498 u86 86),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3021 u60 60),Z6392,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z567,Z4115,Z7549,Z567⟩,⟨Z1730,(R Z5057 u84 84),Z1730,Z1730⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5679,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3209,Z6566,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,Z6751,(R u1 Z36 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z4343 u86 86),Z7818,(R (R Z930 u84 84) u86 86)⟩,⟨Z1972,(R Z5201 u84 84),Z1972,Z1972⟩,⟨(R u49 Z2589 49),Z6032,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3679,Z7018,Z247⟩,⟨(R Z1329 u28 28),Z4619,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2184,(R Z5358 u84 84),Z2184,Z2184⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6212,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z497,Z3861,Z7322,Z497⟩,⟨(R u93 Z1492 93),(R Z4959 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2310 45),(R Z5527 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3043,Z6430,Z3043,Z3043⟩⟩,⟨⟨Z605,(R Z4151 u36 36),(R Z7582 u28 28),Z605⟩,⟨Z1762,(R Z5081 u84 84),Z1762,Z1762⟩,⟨(R u16 Z2454 16),(R Z5772 u36 36),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3264,Z6601,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z6813,(R u65 Z68 65)⟩,⟨(R Z986 u84 84),(R Z4402 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1998 39),(R Z5228 u87 87),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6084,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z300,Z3715,Z7091,Z300⟩,⟨Z1359,Z4691,Z1359,Z1359⟩,⟨Z2215,(R Z5410 u84 84),Z2215,Z2215⟩,⟨Z2953,Z6266,Z2953,Z2953⟩⟩,⟨⟨Z518,Z3886,Z7498,Z518⟩,⟨(R u93 Z1532 93),Z4982,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),(R Z5575 u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3092 124),(R Z6504 u28 28),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4187,Z7618,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1850,(R (R Z5105 u36 36) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2498 49),Z5845,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3317,Z6632,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z6869,(R u65 Z115 65)⟩,⟨Z1112,Z4479,Z1112,Z1112⟩,⟨(R u45 Z2084 45),Z5256,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2734,Z6132,Z2734,Z2734⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3739,Z7154,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1402,Z4909,Z1402,Z1402⟩,⟨Z2243,(R Z5442 u86 86),Z2243,Z2243⟩,⟨(R u124 Z2985 124),Z6362,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z546,Z4071,Z7532,Z546⟩,⟨(R u93 Z1592 93),(R Z5020 u36 36),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z5633,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6538,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 Z732 16),Z4229,(R Z7714 u28 28),(R u16 Z732 16)⟩,⟨Z1866,Z5129,Z1866,Z1866⟩,⟨(R u113 Z2519 113),Z5962,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,Z6662,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z6704,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4286 u84 84),Z7789,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1948,Z5177,Z1948,Z1948⟩,⟨(R u113 Z2556 113),Z6004,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3639,Z6961,(R u72 Z180 72)⟩,⟨(R u93 Z1281 93),(R Z4588 u36 36),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z5305,Z2166,Z2166⟩,⟨(R u120 Z2818 120),Z6182,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z475,Z3811,(R Z7247 u28 28),Z475⟩,⟨(R u29 Z1479 29),(R (R Z4942 u36 36) u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2283,(R Z5509 u87 87),Z2283,Z2283⟩,⟨(R u124 Z3026 124),Z6400,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z574,Z4122,Z7554,Z574⟩,⟨(R Z1736 u36 36),Z5061,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u109 Z2412 109),Z5693,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3232,Z6573,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z6758,(R u1 Z40 1)⟩,⟨(R Z934 u86 86),(R Z4350 u86 86),Z7826,(R Z934 u86 86)⟩,⟨Z1976,(R Z5209 u86 86),Z1976,Z1976⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3684,Z7033,Z267⟩,⟨Z1336,Z4654,Z1336,Z1336⟩,⟨Z2188,(R (R Z5377 u36 36) u84 84),Z2188,Z2188⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6220,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z501,Z3874,(R Z7347 u28 28),Z501⟩,⟨(R u93 Z1499 93),(R Z4965 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R (R Z5546 u36 36) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3080 124),Z6438,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4162,(R Z7586 u28 28),(R Z612 u80 80)⟩,⟨Z1799,(R (R Z5088 u86 86) u87 87),Z1799,Z1799⟩,⟨Z2478,(R Z5788 u36 36),Z2478,Z2478⟩,⟨(R u32 Z3280 32),Z6605,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨Z87,Z3542,(R Z6832 u28 28),Z87⟩,⟨Z999,(R Z4415 u87 87),Z999,Z999⟩,⟨Z2030,(R Z5234 u87 87),Z2030,Z2030⟩,⟨(R u120 Z2660 120),Z6094,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u72 Z328 72),Z3721,(R Z7096 u28 28),(R u72 Z328 72)⟩,⟨Z1378,Z4704,Z1378,Z1378⟩,⟨Z2225,(R (R Z5419 u86 86) u87 87),Z2225,Z2225⟩,⟨(R Z2967 u60 60),Z6276,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z528,Z4051,(R Z7514 u28 28),Z528⟩,⟨Z1553,Z4989,Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z5586 u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3096 124),(R Z6513 u28 28),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z688,(R Z4196 u86 86),Z7623,Z688⟩,⟨Z1854,(R Z5110 u87 87),Z1854,Z1854⟩,⟨(R u113 Z2507 113),Z5856,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,Z6639,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,Z6874,(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),Z4495,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2116 109),(R Z5271 u36 36),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2754,Z6142,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z7165,(R u1 Z414 1)⟩,⟨Z1409,Z4915,Z1409,Z1409⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z5449 u86 86),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z2989,Z6368,Z2989,Z2989⟩⟩,⟨⟨Z551,(R Z4084 u36 36),Z7536,Z551⟩,⟨(R u32 (R u16 Z1622 16) 32),Z5027,(R u32 (R u16 Z1622 16) 32),(R u32 (R u16 Z1622 16) 32)⟩,⟨(R u109 Z2364 109),Z5642,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6544,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z769,Z4234,(R Z7723 u28 28),Z769⟩,⟨Z1870,Z5136,Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z5976,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z6670,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z6717,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4306 u84 84),Z7803,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1957,Z5185,Z1957,Z1957⟩,⟨Z2575,Z6012,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R Z6987 u28 28),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z4599,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,(R (R Z5322 u84 84) u86 86),Z2176,Z2176⟩,⟨(R u120 Z2872 120),Z6194,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z485,Z3843,Z7291,Z485⟩,⟨(R u93 Z1484 93),(R Z4947 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),(R Z5515 u87 87),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z3031 124),Z6412,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4130 u86 86),Z7559,(R u16 Z583 16)⟩,⟨Z1751,Z5067,Z1751,Z1751⟩,⟨(R Z2433 u103 103),Z5701,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3237,Z6584,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z6798,(R u1 Z44 1)⟩,⟨Z954,(R Z4366 u86 86),Z7833,Z954⟩,⟨(R u39 Z1984 39),(R Z5215 u86 86),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2613 113),Z6068,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3694,Z7082,(R u72 Z275 72)⟩,⟨Z1348,Z4671,Z1348,Z1348⟩,⟨Z2199,(R Z5384 u84 84),Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6228,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,Z3878,Z7382,Z505⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z4970 u87 87),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2319 109),(R Z5554 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3084 124),Z6447,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4167,Z7607,(R Z616 u80 80)⟩,⟨(R Z1814 u103 103),(R Z5093 u86 86),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2485 u80 80),Z5801,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3293,Z6612,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z6857,(R u1 Z91 1)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4442,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u72 Z2069 72),Z5240,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2682 49),Z6100,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3726,(R Z7122 u28 28),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1383 u28 28),Z4730,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2235,(R (R Z5426 u86 86) u87 87),Z2235,Z2235⟩,⟨(R Z2972 u60 60),Z6292,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z536,Z4056,(R Z7519 u28 28),Z536⟩,⟨(R u32 (R u29 Z1557 29) 32),Z4997,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u45 Z2336 45),Z5597,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3100 124),(R Z6520 u28 28),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z715,(R Z4214 u36 36),(R Z7688 u28 28),Z715⟩,⟨Z1858,(R Z5117 u36 36),Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z5938,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z6645,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z6887,(R u65 Z129 65)⟩,⟨Z1160,(R Z4556 u36 36),Z1160,Z1160⟩,⟨Z2136,Z5278,Z2136,Z2136⟩,⟨(R u120 Z2771 120),Z6152,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,Z7202,(R u65 Z434 65)⟩,⟨Z1442,(R Z4922 u86 86),Z1442,Z1442⟩,⟨Z2270,(R (R Z5471 u36 36) u86 86),Z2270,Z2270⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨Z559,Z4094,Z7541,Z559⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5040,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),(R Z5665 u36 36),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3180,Z6552,Z3180,Z3180⟩⟩,⟨⟨(R Z774 u80 80),Z4247,(R Z7729 u28 28),(R Z774 u80 80)⟩,⟨(R Z1920 u103 103),(R Z5151 u36 36),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2527 49),(R Z5988 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,Z6677,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36789 ok36789)
