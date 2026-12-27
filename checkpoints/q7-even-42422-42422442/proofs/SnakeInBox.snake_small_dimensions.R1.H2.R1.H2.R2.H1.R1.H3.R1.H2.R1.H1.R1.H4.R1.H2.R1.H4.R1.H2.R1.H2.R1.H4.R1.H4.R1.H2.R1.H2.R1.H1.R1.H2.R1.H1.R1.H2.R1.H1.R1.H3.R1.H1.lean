import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26769 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 86871619387416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 9002947964452679057476) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111941) (lf 1134996726496591896) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856059404) (lf 774704905331245084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 90169080578056) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1135037413930598604)) (node (node (lf 1225023080250851340) (lf 12214255651) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 109961766567966) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395921) (lf 6789077437138304417806) (lf 53331750395921) (lf 53331750395921)) (lf 7986815033)) (node (node (lf 7896026202252887867526) (lf 783713199668314128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 9297969755648862617644) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 129754720993336) (lf 8389402717) (lf 8389402717)) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 9297942723055982067736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 129757942218856) (lf 16577847527) (lf 16577847527))) (node (node (lf 909820592747806859) (lf 107212853608476) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 25841409253391) (lf 9298023790048298139676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 6789149491433807593480) (lf 1679437) (lf 1679437)) (lf 16040935598)) (node (node (lf 10182836931262867980292) (lf 13422362691) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424767508503) (lf 7527046293573482151976) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 7674674275065304383502) (lf 16309182611) (lf 16309182611)) (lf 2064608)) (node (node (lf 84122707067016) (lf 94565516541968) (lf 84122707067016) (lf 84122707067016)) (node (lf 516139) (lf 1135001672419491884) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 129756331606096) (lf 6510338135) (lf 6510338135)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378424328) (lf 963853888912998424) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821735768159698950) (lf 138551887888456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108474212521)) (node (node (lf 112711552835723) (lf 774711505823563816) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971431) (lf 6420223629252828135454) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 9002902895471056437256) (lf 114912724033677) (lf 114912724033677)) (lf 16309182643)) (node (node (lf 12147925125) (lf 639043) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 8264961092519480180776) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 130851816718356) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 1302559) (lf 918834384642424848) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 819750797209681966) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802128) (lf 91270471270436) (lf 193520556802128) (lf 193520556802128)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 13086867472) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 7526983236581629083676) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 917582) (lf 44535120437257) (lf 44535120437257)) (lf 68727060930667)) (node (node (lf 43432789794827) (lf 864786796906020910) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282405043) (lf 9297933719155262193694) (lf 12282405043) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 134149814779916) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1135041812513980596)) (node (node (lf 87421443301511) (lf 756688302966505488) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772715033) (lf 117659019165736) (lf 31339772715033) (lf 31339772715033)) (node (lf 778333) (lf 127554355527716) (lf 778333) (lf 778333)) (lf 3375385)) (node (node (lf 1400995) (lf 14362001424) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 1135002771931398190) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 7674728341350577111096) (lf 1925283) (lf 1925283)) (lf 3539277)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 7895963151853741735960) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575609) (lf 123157382692916) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 135253084520516) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 13087473688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218155) (lf 783712102304301084) (lf 15906218155) (lf 15906218155)) (node (lf 1044949476249747592) (lf 108860778528776) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 900825489529700416) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 963857187447881758) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 90169483231246) (lf 62127843385361) (lf 62127843385361)) (lf 206716105719864)) (node (node (lf 13745439023113) (lf 86868935032848) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 9297978762848117375020) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 108864805060676) (lf 8389369885) (lf 8389369885)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 7896017195049270280216) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940561512599404548) (lf 112163071557696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 130857722298476) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626571) (lf 10469531676) (lf 42332338626571) (lf 42332338626571)) (node (lf 11142328842320922066958) (lf 7896125283639350624284) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947140) (lf 7305739390291907379208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 1008918477656555596) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 9297933724652820332584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443482309) (lf 114358739402766) (lf 16443482309) (lf 16443482309)) (lf 16913268928)) (node (node (lf 101165338624136) (lf 864786790262095888) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 117659287601196) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1900648) (lf 6376054815) (lf 6376054815)) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 15637749927) (lf 8265105198911463276568) (lf 15637749927) (lf 15637749927)) (node (lf 963880284776317062) (lf 963882477960216652) (lf 963880284776317062) (lf 963880284776317062)) (lf 1049465172316979368)) (node (node (lf 112711552966797) (lf 107213658914856) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953444521) (lf 7895963155152276619294) (lf 12953444521) (lf 12953444521)) (node (lf 8707854109071898132676) (lf 127552476479496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852679221)) (node (node (lf 47830433718291) (lf 14362894422) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 900812291967615016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 108861718052886) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178761)) (node (node (lf 1288081174635470862) (lf 1135012667535654928) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389107741) (lf 105564793733166) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 127554355527716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 13745036271623) (lf 138546786885648) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745468587) (lf 86871887822876) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077023240) (lf 14362214486) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 68727060930605)) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 783713204097630238) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 101164465455116) (lf 53331750412365) (lf 53331750412365)) (lf 7986798679)) (node (node (lf 118207768879239) (lf 83568118398992) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 1134999473396514856) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 108862791794726) (lf 778315) (lf 778315)) (lf 3522841)) (node (node (lf 88255274378863047984037892) (lf 138546787516432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 114361557975096) (lf 1876069) (lf 1876069)) (lf 3539279)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 6420241640352802766872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 105565330604086) (lf 1581241) (lf 1581241)) (node (lf 7986864231) (lf 127556637229126) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 878296495806578716) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 7527082315773431414812) (lf 15906218149) (lf 15906218149)) (node (lf 7181279307) (lf 129751499767816) (lf 7181279307) (lf 7181279307)) (lf 62129856897103)) (node (node (lf 945853788350218387) (lf 963875884313002048) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 10603839518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097868) (lf 114358739402766) (lf 15034097868) (lf 15034097868)) (lf 1711436585663037500)) (node (node (lf 10330428896601853558792) (lf 1008898681950502928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495992472) (lf 105564659515436) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 134153572876356) (lf 15101304989) (lf 15101304989)) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369576645) (lf 123158187999296) (lf 15369576645) (lf 15369576645)) (lf 7584161895)) (node (node (lf 24740957921293) (lf 864780749256523806) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452175) (lf 85769423798300) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114897932) (lf 7305793433487435923464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1657386792662138960)) (node (node (lf 99516339658901) (lf 13691543628) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 9297942731852075089960) (lf 135802102669491) (lf 135802102669491)) (node (lf 120960373522580) (lf 130851414065166) (lf 120960373522580) (lf 120960373522580)) (lf 3219847)) (node (node (lf 1279072875734867988) (lf 1135002771930857488) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1466539) (lf 11543642156) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 2015350) (lf 14967038111) (lf 14967038111)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 1008889886931681304) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (lf 13355938164705535279146)) (node (node (lf 918828892453707914) (lf 783720896249823267) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12886327468) (lf 6420241643651337650206) (lf 12886327468) (lf 12886327468)) (node (lf 8707854107422429315212) (lf 78074720927756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781798452)) (node (node (lf 47832447000599) (lf 138551552344176) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8265060171711282511912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 9076626829067826954262) (lf 135804116164759) (lf 135804116164759)) (lf 3178765)) (node (node (lf 122058542669966) (lf 13422362640) (lf 122058542669966) (lf 122058542669966)) (node (lf 16980123837) (lf 963865983540903982) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 8707691956389057855526) (lf 1876163) (lf 1876163)) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 1335312) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772016811) (lf 7084306414808068325404) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 138553498501216) (lf 110514274869385) (lf 110514274869385)) (lf 110016824868412175078228012)) (node (node (lf 95668115988614) (lf 1008913530995081268) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987412501) (lf 810734799580200990) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434569) (lf 108861046964236) (lf 62127843434569) (lf 62127843434569)) (lf 135805928259798)) (node (node (lf 118209782145171) (lf 711654505045000208) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 6715398563727063498796) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 130853024677926) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 95119098552453) (lf 6420169582758764707864) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 900818889037381684) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 130854232637496) (lf 7315693605) (lf 7315693605)) (lf 3539287)))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 12214452278) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 918820090991370268) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 9297978754052024352796) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 6789140484234552836104) (lf 15772262603) (lf 15772262603)) (lf 13503516619794991923246)) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990867) (lf 130851414065166) (lf 1990867) (lf 1990867)) (lf 16980549869)) (node (node (lf 84122774184073) (lf 819749693805658128) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 918828887218683948) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 134153707094086) (lf 16980353229) (lf 16980353229)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 918817892102406168) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 13422411848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129453998121)) (node (node (lf 42334217805837) (lf 1135014319085289502) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 9298167905236374257692) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 9002893888271801679880) (lf 130305886871749) (lf 130305886871749)) (lf 13651122103080490516530)) (node (node (lf 12147957909) (lf 7516831811) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669479) (lf 810740297138339880) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184144532) (lf 129752305074196) (lf 134155184144532) (lf 134155184144532)) (lf 3326211)) (node (node (lf 120956816359564) (lf 98963563118608) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575917) (lf 7379517380278345973806) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 134156257230956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 105557411520528) (lf 13355786375) (lf 13355786375)) (node (lf 15637881001) (lf 6198817663272125448220) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874311) (lf 14362001486) (lf 57729796874311) (lf 57729796874311)) (lf 16040943819)) (node (node (lf 17043571204103) (lf 1135014320024813612) (lf 17043571204103) (lf 17043571204103)) (node (lf 3691421747) (lf 7527046288075924013086) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 101164465455116) (lf 61028331806735) (lf 61028331806735)) (lf 16980549861)) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 92366493564968) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 91270471270436) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490065)) (node (node (lf 352291) (lf 13690830864) (lf 352291) (lf 352291)) (node (lf 12684992669) (lf 11677581358) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 130853024677926) (lf 1892547) (lf 1892547)) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 774708756306296856) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 6641602571436743295004) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 78074452492296) (lf 128107132035269) (lf 128107132035269)) (lf 139104127590605)) (node (node (lf 44531361882121) (lf 12080930868) (lf 44531361882121) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 7527136360068471586846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434513) (lf 129751768203276) (lf 62127843434513) (lf 62127843434513)) (lf 135805122822326)) (node (node (lf 118209782145159) (lf 864776894657298448) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825541145) (lf 95669054717996) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 108863999754296) (lf 1728715) (lf 1728715)) (lf 3408159)) (node (node (lf 125906229502117) (lf 6420178589958019465240) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144030826654) (lf 112162266251316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 108864805060676) (lf 15906709733) (lf 15906709733)) (lf 3490139))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 6346436649659320827928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028284) (lf 963869283820683316) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 127556503011396) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 10200834072) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 94568469331996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 936859236700815496) (lf 91268592222216) (lf 936859236700815496) (lf 936859236700815496)) (lf 1135037413930598572)) (node (node (lf 1225023080250851336) (lf 12215148598) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322573477) (lf 918821192918990878) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418129) (lf 7674521152677973508110) (lf 62127843418129) (lf 62127843418129)) (lf 7852597305)) (node (node (lf 7896026205551489900678) (lf 864777994168942608) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 98967589650476) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 130854232637496) (lf 6510321693) (lf 6510321693)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 95667712540696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 12214730806) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 130857453863016) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 105563585773596) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 91268592222216) (lf 59928820162629) (lf 59928820162629)) (lf 16040902830)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 7895981175048344272936) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443400389) (lf 101164599672846) (lf 16443400389) (lf 16443400389)) (lf 2064576)) (node (node (lf 101165338640532) (lf 1135001672419213328) (lf 101165338640532) (lf 101165338640532)) (node (lf 417835) (lf 11543363628) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 130855843250256) (lf 6510338127) (lf 6510338127)) (lf 3506477))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 11342766245) (lf 1008889885857792024) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1008918473160114252) (lf 127008023060679) (lf 127008023060679)) (lf 128108541542600)) (node (node (lf 95118293049477) (lf 878297596123529256) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 6641584558137745408030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 114358336749576) (lf 130306155323533) (lf 130306155323533)) (lf 1108019665060905138)) (node (node (lf 6641530511650192507012) (lf 1597518) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 100066832859176) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 9076843000750429503508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3514795)) (node (node (lf 1288063580368977934) (lf 1135007169977434128) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107765) (lf 9297978763947629002798) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 8560036937906308562980) (lf 15101321425) (lf 15101321425)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 123158389325840) (lf 13355901063) (lf 13355901063)) (node (lf 7181017131) (lf 711654508266242076) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 16912449614) (lf 57729259970569) (lf 57729259970569)) (lf 62129722712141)) (node (node (lf 43433863667727) (lf 107214061568046) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 90169349013516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543)) (node (node (lf 100615985504407) (lf 774702701744422928) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 1008898683024703528) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 134151425392676) (lf 761939) (lf 761939)) (lf 3408153)) (node (node (lf 1466531) (lf 123152819290128) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 11677859886) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 107764488110136) (lf 1990851) (lf 1990851)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8264898033328603856920) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 1135006070466281524) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 9076843027138708570180) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 734173611149213724) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 783712104586002460) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249731208) (lf 114358336749576) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1957999)) (node (node (lf 12013707411) (lf 918839882200670272) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 1008893184392675358) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 91268994875406) (lf 62128917192721) (lf 62128917192721)) (lf 206715971502136)) (node (node (lf 31337759301653) (lf 1134993975837704208) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 100067101294636) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843421) (lf 114362363281476) (lf 1843421) (lf 1843421)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 105560633098304) (lf 13758963909) (lf 13758963909)) (node (lf 15503777959) (lf 134156257230956) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 13087506460) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328850567594852366) (lf 8265060165114212745244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 101164197019656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722695761)) (node (node (lf 10537312403) (lf 1008918479804039244) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 94569274638376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832672917) (lf 8707800029585975410702) (lf 14832672917) (lf 14832672917)) (lf 3162371)) (node (node (lf 1286173) (lf 900815587817930768) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 1008900882047959084) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 1933420) (lf 6375989279) (lf 6375989279)) (lf 3522863))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335497) (lf 963853890657894424) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035937878814244998) (lf 117661435084876) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 128108541313192)) (node (node (lf 774704907278172292) (lf 11274616867) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953428137) (lf 8264898036627138740254) (lf 12953428137) (lf 12953428137)) (node (lf 8117504253868195217548) (lf 130851011411976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389566565)) (node (node (lf 17044108140551) (lf 15033720928) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925158) (lf 9298059825442386935848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 114359276273686) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211529)) (node (node (lf 104464276177038) (lf 12885426192) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953559221) (lf 109962840309806) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9076843009546522525732) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 138546787147792) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611234443) (lf 6346436651858344083484) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077006856) (lf 138552827412566) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 62129722466349)) (node (node (lf 86871016292486) (lf 13087653934) (lf 86871016292486) (lf 86871016292486)) (node (lf 8929043885775664726162) (lf 9297942726354516951070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 9076626823570268815372) (lf 62127843434573) (lf 62127843434573)) (lf 7986667575)) (node (node (lf 118209782161559) (lf 1008889885857349648) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 11275206696) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 114360350015526) (lf 680011) (lf 680011)) (lf 3375389)) (node (node (lf 88255274414891845003001860) (lf 917520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 100067638165556) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 8707800052675719594040) (lf 7315726437) (lf 7315726437)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 7895981166252251250712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 129755660517446) (lf 7449927751) (lf 7449927751))) (node (node (lf 9814001136676590682123) (lf 783715955829489692) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 12684992653) (lf 8264952078723155656732) (lf 12684992653) (lf 12684992653)) (node (lf 5167996939) (lf 134149546344456) (lf 5167996939) (lf 5167996939)) (lf 62129856897071)) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 963857189192777758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034097864) (lf 1163278) (lf 15034097864) (lf 15034097864)) (lf 1711436585662906428)) (node (node (lf 1261038683667218452) (lf 11274616848) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 833265998702641304) (lf 900814490990870572) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810637) (lf 114362497499206) (lf 1810637) (lf 1810637)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495621) (lf 12885819456) (lf 13490495621) (lf 13490495621)) (lf 7584161893)) (node (node (lf 42333143965709) (lf 918823944785068062) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452267) (lf 1134992876326469660) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 7674728314962298044424) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792527921232)) (node (node (lf 10537345173) (lf 13690830915) (lf 10537345173) (lf 10537345173)) (node (lf 105015777091735) (lf 95668786282536) (lf 105015777091735) (lf 105015777091735)) (node (lf 134155184259220) (lf 135249460641806) (lf 134155184259220) (lf 134155184259220)) (lf 3227907)) (node (node (lf 1279072875734867980) (lf 11677319184) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 104466222563498) (lf 138550008840236) (lf 104466222563498) (lf 104466222563498)) (node (lf 123160269340830) (lf 129757942218856) (lf 123160269340830) (lf 123160269340830)) (lf 3506485))) (node (node (node (lf 9597689991) (lf 107212987154448) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 123155503644696) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453701) (lf 13691125836) (lf 44535120453701) (lf 44535120453701)) (lf 16040960235)) (node (node (lf 918828892453707908) (lf 810742501865848876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12886327464) (lf 6641602572536254922782) (lf 12886327464) (lf 12886327464)) (node (lf 8707854109071898083468) (lf 81373255860236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549875)) (node (node (lf 30238650327059) (lf 917539) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 9298077839840896450600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 107762206408726) (lf 135804653068487) (lf 135804653068487)) (lf 3375377)) (node (node (lf 999903581552427150) (lf 1008918473160097808) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058221) (lf 1008901980485697582) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9076626837863919976486) (lf 1876131) (lf 1876131)) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 548880) (lf 40134926082057) (lf 40134926082057)) (node (lf 15771984011) (lf 8264898035527627112476) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 16912449648) (lf 128107132035271) (lf 128107132035271)) (lf 139104127639757)) (node (node (lf 9346855575561) (lf 98966986162228) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 114358605185036) (lf 44535523123217) (lf 44535523123217)) (lf 135805928259766)) (node (node (lf 100615985488007) (lf 774704900767711248) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953443865) (lf 7084333445201925619756) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 134151559610406) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 99517145063557) (lf 702645109988229144) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 109963242962996) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 134152767569976) (lf 7852564549) (lf 7852564549)) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 7895990173451506008088) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 130855843250256) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 89620667285532) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 100066027552796) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 7305649318299359805448) (lf 13758980235) (lf 13758980235)) (lf 16040935654)) (node (node (lf 29138736029701) (lf 12885450816) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 1134993975838375966) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 134149948997646) (lf 1728659) (lf 1728659)) (lf 16980549821)) (node (node (lf 101715094462601) (lf 864785690750451728) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 8265060173910305767468) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 135253218738246) (lf 14832738461) (lf 14832738461)) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 7896125281440327368728) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 117661166649416) (lf 1630279) (lf 1630279)) (lf 7047028777)) (node (node (lf 81000834017446539126980612) (lf 10940039198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 123155772080156) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 7674737322161552801800) (lf 112713566560397) (lf 112713566560397)) (lf 16577896691)) (node (node (lf 99516339626117) (lf 13087146062) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 9297969753449839362088) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 130851816718356) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 120958896808084) (lf 1135006070465789968) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362575901) (lf 7527091332868290822190) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818524) (lf 135255768875116) (lf 193520556818524) (lf 193520556818524)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 105557613084688) (lf 10134610055) (lf 10134610055)) (node (lf 15637749897) (lf 6346391615862070296604) (lf 15637749897) (lf 15637749897)) (node (lf 44535120453641) (lf 123152819290190) (lf 44535120453641) (lf 44535120453641)) (lf 15772246187)) (node (node (lf 25840603766799) (lf 11544059948) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717969971) (lf 774706002561171486) (lf 7717969971) (lf 7717969971)) (node (lf 61028197523471) (lf 114358605185036) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461493)) (node (node (lf 87421443301523) (lf 16912449603) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 11274928168) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 101166076067876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522833)) (node (node (lf 417827) (lf 123151745400848) (lf 417827) (lf 417827)) (node (lf 16980091053) (lf 963865985285799982) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 134151559610406) (lf 1892515) (lf 1892515)) (lf 3391821))) (node (node (node (lf 110511187370119) (lf 810737553325326360) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 6715389547731715719196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 81372987424776) (lf 114912455598217) (lf 114912455598217)) (lf 139104127590573)) (node (node (lf 1224988445433233416) (lf 12080144436) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337380) (lf 9298023791147809767454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 135249326424076) (lf 62127843418185) (lf 62127843418185)) (lf 1112522164304265398)) (node (node (lf 6715326495144419672198) (lf 1134992876326060048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060556353738) (lf 114361557975096) (lf 122060556353738) (lf 122060556353738)) (lf 3440927)) (node (node (lf 125906229436549) (lf 711652309242986520) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 963869282075787316) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8560181070686570725444) (lf 16443580645) (lf 16443580645)) (lf 3539291))))) (node (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 6641584554839210524696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 117659824472116) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 129755526299716) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 10939990040) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11611234469) (lf 6715398554930970476572) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 101164197019656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1067481769849749676)) (node (node (lf 1225023080250834952) (lf 12214362166) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322573461) (lf 9298077834343338311710) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192777) (lf 82472901722126) (lf 62128917192777) (lf 62128917192777)) (lf 1693418338862825528)) (node (node (lf 7896026205551422750854) (lf 900806791724777488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107875993) (lf 7084369473998944649260) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369933) (lf 134152767569976) (lf 8389369933) (lf 8389369933)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 138550679928886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 134155988795496) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 10469269532) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026049777679) (lf 109961632350236) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 8560036922513145774088) (lf 44535388872717) (lf 44535388872717)) (lf 131407344877742)) (node (node (lf 99516071190675) (lf 112155421147203) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 8264916056523206393896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14161584277) (lf 108861181181966) (lf 14161584277) (lf 14161584277)) (lf 16913268928)) (node (node (lf 828746454143238280) (lf 11543085072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414164371881738282) (lf 8265105209906579554348) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510338079) (lf 134154378182736) (lf 6510338079) (lf 6510338079)) (lf 3522861))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 12416524455) (lf 83570400542744) (lf 12416524455) (lf 12416524455)) (node (lf 118210990497927) (lf 13690847308) (lf 118210990497927) (lf 118210990497927)) (lf 128108541542568)) (node (node (lf 112710479093893) (lf 918826693899681832) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745468585) (lf 7527028273677414498334) (lf 11745468585) (lf 11745468585)) (node (lf 130306960629957) (lf 8560226073697495678984) (lf 130306960629957) (lf 130306960629957)) (lf 2007157)) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 105564391079976) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996332616565440534) (lf 91269531746326) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3547567)) (node (node (lf 1288081172555022350) (lf 12214255632) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4094009373) (lf 100067235512366) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 101166076067876) (lf 15101305041) (lf 15101305041)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 7516741648) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 711654510547943452) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 1008923971792142422) (lf 57729796874249) (lf 57729796874249)) (lf 62129722662989)) (node (node (lf 96217938911371) (lf 11677319203) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 91268860657676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7986896983)) (node (node (lf 118208171548823) (lf 783709901133381648) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 9298167911833444024360) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 135250937036836) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 1351717) (lf 1135030259721961488) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 138550143057966) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 9076680890955053170744) (lf 1990819) (lf 1990819)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 756688307798474776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559225) (lf 12080513076) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 114362497499206) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294652502150) (lf 878288799225069596) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12684992677) (lf 9297942725255005323292) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 1114120) (lf 1663051) (lf 1663051)) (lf 62129856929871)) (node (node (lf 14161191059) (lf 105564055650368) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 86868935426078) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 101164599672846) (lf 123709085556937) (lf 123709085556937)) (lf 2072701)) (node (node (lf 31337759301641) (lf 10603446288) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 7527136367765052981292) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305037) (lf 1605700) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 98966247473176) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 12885540928) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 135255903092846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 878297595452440606) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 112160655638556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 8560117987306438590472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657386792662171752)) (node (node (lf 12147925139) (lf 112157702848579) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 6715398561528040243240) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443285653) (lf 8781587005880947834894) (lf 16443285653) (lf 16443285653)) (lf 3187075)) (node (node (lf 1279055281468375052) (lf 963865983540641808) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1949806) (lf 15101321431) (lf 15101321431)) (lf 3277107))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 9298122867041077215256) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 1008918474234003532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108407095464)) (node (node (lf 918820095354028164) (lf 11275624488) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564794618024) (lf 756691606333358110) (lf 105564794618024) (lf 105564794618024)) (node (lf 8707800064226900869260) (lf 135249057988616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566517)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 109962437656616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1228822) (lf 135804116164807) (lf 135804116164807)) (lf 3293449)) (node (node (lf 122056462221454) (lf 109956397858832) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953559213) (lf 918829989012013102) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 101166210285606) (lf 1925349) (lf 1925349)) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 138551552344080) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772000427) (lf 6420223628153316507676) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 1135030259722092640) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005)) (node (node (lf 95667109314694) (lf 864790095440904244) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 107761535320076) (lf 44535523155985) (lf 44535523155985)) (lf 135805995245751)) (node (node (lf 100615985488019) (lf 83570400100368) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638497305) (lf 138549740404776) (lf 31339638497305) (lf 31339638497305)) (node (lf 1558297154291384394) (lf 1359910) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3391773)) (node (node (lf 88255274414894044026257412) (lf 16912449552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 105565196386356) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 127555697705016) (lf 7852597349) (lf 7852597349)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 8264916047727113371672) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 918834387058524214) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 130855172161606) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 15906349229) (lf 98966515908636) (lf 15906349229) (lf 15906349229)) (node (lf 7181295691) (lf 135249057988616) (lf 7181295691) (lf 7181295691)) (lf 62129856700463)) (node (node (lf 29138736029715) (lf 105564055928896) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002839869819446395028) (lf 117658348077086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 127552879132686) (lf 1728595) (lf 1728595)) (lf 1711436585126035516)) (node (node (lf 1261038683667218440) (lf 783720896249823248) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 864792845495894168) (lf 9298059827641410191404) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2072797) (lf 1622086) (lf 2072797) (lf 2072797)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369609413) (lf 138551351017536) (lf 15369609413) (lf 15369609413)) (lf 7584161865)) (node (node (lf 42334217707533) (lf 107212987547678) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 10469621788) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 107761266884616) (lf 130306155323595) (lf 130306155323595)) (lf 7986896947)) (node (node (lf 99516071190661) (lf 13691805772) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 7084360464600666636328) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154513055892) (lf 101165002326036) (lf 134154513055892) (lf 134154513055892)) (lf 3260675)) (node (node (lf 103914386137229) (lf 918833285130780688) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 134155988795496) (lf 1843297) (lf 1843297)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 94560953065488) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 10201464856) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 138552156323916) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091)) (node (node (lf 1171471) (lf 864785690750451747) (lf 1171471) (lf 1171471)) (node (lf 12886311080) (lf 7084324430306089467934) (lf 12886311080) (lf 12886311080)) (node (lf 61028331806791) (lf 90169349013516) (lf 61028331806791) (lf 61028331806791)) (lf 139104664576181)) (node (node (lf 47830836371475) (lf 917571) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 112161460944936) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 114359276273686) (lf 135804116066455) (lf 135804116066455)) (lf 3408145)) (node (node (lf 303139) (lf 112157702848528) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 95665028448302) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 114360350015526) (lf 1925351) (lf 1925351)) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 1597456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 92369446043676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 76974940848136) (lf 114912455614601) (lf 114912455614601)) (lf 139104127639725)) (node (node (lf 44531361898509) (lf 98963563241524) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192783) (lf 8707800028486463782924) (lf 62128917192783) (lf 62128917192783)) (lf 135805928128694)) (node (node (lf 118208171532423) (lf 783712100156669968) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543145) (lf 783720900679024684) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 135251071254566) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 125906229469349) (lf 8264843990133075312664) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 918833287546896436) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 135252279214136) (lf 7852564517) (lf 7852564517)) (lf 3391835)))) (node (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 8264925054926368129048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 1008906379606097974) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 134154378182736) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 85767142006812) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7379562406379015110684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 90169080578056) (lf 15772246155) (lf 15772246155)) (lf 131407344877742)) (node (node (lf 29139004465157) (lf 13087801408) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 10604118046) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 135249460641806) (lf 16309215443) (lf 16309215443)) (lf 1139544861982818492)) (node (node (lf 101715094446217) (lf 918828887084204048) (lf 101715094446217) (lf 101715094446217)) (node (lf 499755) (lf 112161729380396) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 1704016) (lf 16980353181) (lf 16980353181)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 918817894384107544) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 47834058006599) (lf 123158724870216) (lf 47834058006599) (lf 47834058006599)) (lf 108807456308923179341512744)) (node (node (lf 95118293049483) (lf 10603749406) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452239) (lf 10469900316) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 108860778528776) (lf 130305886871693) (lf 130305886871693)) (lf 16443662515)) (node (node (lf 10537312389) (lf 138546787237955) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 98967321215016) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 134150351650836) (lf 65426781003847) (lf 65426781003847)) (lf 3416479)) (node (node (lf 120958896808076) (lf 12080021520) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389140541) (lf 819750794927980590) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 134156391448686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 112155286855696) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 6641539521041959993372) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 1135030259721961550) (lf 57729259986953) (lf 57729259986953)) (lf 1071986469458493610)) (node (node (lf 43432789811215) (lf 13087637548) (lf 43432789811215) (lf 43432789811215)) (node (lf 7717937171) (lf 7895981169550786134046) (lf 7717937171) (lf 7717937171)) (node (lf 100949364644900102929465414) (lf 1146892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980549813)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 8265105207707556298792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 114360215797796) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178773)) (node (node (lf 1351843) (lf 7516831760) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 117659421818926) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 135251071254566) (lf 1990891) (lf 1990891)) (lf 3457357))) (node (node (node (lf 110512261111943) (lf 819744752580083736) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865973856059428) (lf 7084324429206577840156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 82472499068936) (lf 128106595131529) (lf 128106595131529)) (lf 130307497500845)) (node (node (lf 10035389073414974177288) (lf 13087703092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 105563719991326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 9076842996352382992396) (lf 44535388905489) (lf 44535388905489)) (lf 7986913385)) (node (node (lf 7895918115861830975622) (lf 10469212176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974313) (lf 8264952087519248678956) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1507384) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 6641602578041397330052) (lf 7895918115857467949080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 98963563331636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 9002902928456405270596) (lf 15638241477) (lf 15638241477)) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7084306412609045069848) (lf 1368103) (lf 1368103)) (node (lf 175926223011896) (lf 1008905280094470196) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 130855037943876) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 10201096216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234445) (lf 7084333436405832597532) (lf 11611234445) (lf 11611234445)) (node (lf 1044945627757707400) (lf 107761266884616) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1135037413930401964)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 112160789856286) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 8559964868217642598414) (lf 53331750363153) (lf 53331750363153)) (lf 206716105818168)) (node (node (lf 1253401) (lf 918821190502694928) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 7527091331768779194412) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241755165) (lf 135252279214136) (lf 6241755165) (lf 6241755165)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 7084360455804573614104) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 109964048269376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 135255500439656) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 10940022812) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142112669538808283150) (lf 918820091125661724) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 8707610875103090622472) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281)) (node (node (lf 10268876947) (lf 112163272900684) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 774711502401011752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443400341) (lf 8781541969884674048014) (lf 16443400341) (lf 16443400341)) (lf 1835200)) (node (node (lf 101165338640520) (lf 819750793317302288) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 963864885774172204) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 135253889826896) (lf 6376054863) (lf 6376054863)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 11342766217) (lf 10201186328) (lf 11342766217) (lf 11342766217)) (node (lf 1035945575462789314) (lf 8265105227498765598796) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1049465172316979368)) (node (node (lf 112711552835717) (lf 1008913530189774888) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953444525) (lf 756691604051656734) (lf 12953444525) (lf 12953444525)) (node (lf 121509793800333) (lf 9002947931467330224136) (lf 121509793800333) (lf 121509793800333)) (lf 8389566579)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 8265042157312772997160) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 101165136543766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3383707)) (node (node (lf 1288081174635470870) (lf 918839882200645648) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107757) (lf 9298023799943902789678) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 8560118002699601379364) (lf 123709958095056) (lf 123709958095056)) (lf 3506497))) (node (node (node (lf 1122313) (lf 13087146000) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 9297870667660967264284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532530700077023300) (lf 123159664394326) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 68727060930637)) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 7674674273965792755724) (lf 1712209) (lf 1712209)) (lf 7986896951)) (node (node (lf 100615582834823) (lf 900803493189845008) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 123156577386536) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 101166210285606) (lf 778323) (lf 778323)) (lf 3490073)) (node (node (lf 29140078370853) (lf 15033171984) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 108863999754296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581245) (lf 138550545711156) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 9002947965552190685254) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812294652502148) (lf 756694358065217564) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11611185293) (lf 95667980976156) (lf 11611185293) (lf 11611185293)) (node (lf 5302231115) (lf 127552476479496) (lf 5302231115) (lf 5302231115)) (lf 62129856929839)) (node (node (lf 12013723795) (lf 105558351306816) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1134993975838097438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027423944) (lf 108861181181966) (lf 14027423944) (lf 14027423944)) (lf 1711436585663037532)) (node (node (lf 31337759285257) (lf 810740295393411088) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992488) (lf 9298023798844391161900) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980386013) (lf 127556503011396) (lf 16980386013) (lf 16980386013)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 7084369463003828371480) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 117660629778496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 135256305746036) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 810737553727979550) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745452199) (lf 963856087936253980) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 8707691939896383438856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792662171728)) (node (node (lf 86321931657349) (lf 112163273179212) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 783718699374067752) (lf 101717107957911) (lf 101717107957911)) (node (lf 134155184259268) (lf 127552879132686) (lf 134155184259268) (lf 134155184259268)) (lf 3195139)) (node (node (lf 1279072873654419468) (lf 95665028186128) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1998964) (lf 15101321375) (lf 15101321375)) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 12416524453) (lf 117657945423896) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 9298167931624653324364) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449976939)) (node (node (lf 918828891447050372) (lf 13087604776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11678351528) (lf 92369580261406) (lf 11678351528) (lf 11678351528)) (node (lf 8707854109071898132620) (lf 8707908112678497615880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852564533)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 7896125290236420390952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 101165136543766) (lf 118211661586583) (lf 118211661586583)) (lf 3391755)) (node (node (lf 122058542669974) (lf 109958679560208) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559197) (lf 112161863598126) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 8560118003799113007142) (lf 1990885) (lf 1990885)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 286736) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 6641584557038233780252) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 15033303136) (lf 128106595147973) (lf 128106595147973)) (lf 110016824881924623630630988)) (node (node (lf 95668115988618) (lf 900818892459933748) (lf 95668115988618) (lf 95668115988618)) (node (lf 29140480991253) (lf 7527082316872943042590) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 9002893890470824935436) (lf 53331750412361) (lf 53331750412361)) (lf 135805189939383)) (node (node (lf 118208171532435) (lf 10200743952) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 6641611587432091074604) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 127554489745446) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 99517413531813) (lf 6198808653873847435288) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 7896107282434980642868) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 129754720993336) (lf 7047258181) (lf 7047258181)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 94568200896536) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 135253218738246) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 11476770955) (lf 11476770955)) (node (lf 15906218125) (lf 7084369465202851627036) (lf 15906218125) (lf 15906218125)) (node (lf 99740291179273090748661770) (lf 6125057697579801018376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143666995246)) (node (node (lf 29139004465171) (lf 1135012670153392192) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 1008893185466564638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761491) (lf 129751902421006) (lf 1761491) (lf 1761491)) (lf 14020088509751603462204)) (node (node (lf 1261038683667202056) (lf 810742494416699408) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 864792845361676440) (lf 109962706092076) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810589) (lf 127556637229126) (lf 1810589) (lf 1810589)) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 109961363914776) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758931077) (lf 112163608428616) (lf 13758931077) (lf 13758931077)) (lf 7584161833)) (node (node (lf 24740957888517) (lf 107212987826206) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745419407) (lf 117658213859356) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 8560172030501967134728) (lf 114912724082829) (lf 114912724082829)) (lf 7718199347)) (node (node (lf 10268876933) (lf 117660831105102) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 7527082322370501181480) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 1212436) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3293443)) (node (node (lf 103364630315148) (lf 98961281417232) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362575925) (lf 7084369475098456277038) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 135255500439656) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 107214061027344) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 138548666662936) (lf 12416524425) (lf 12416524425)) (node (lf 40136939708425) (lf 1008923970718318670) (lf 40136939708425) (lf 40136939708425)) (lf 15906726059)) (node (node (lf 17043571204107) (lf 1135001675037114412) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 7379472335485979164702) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 91268860657676) (lf 44535523106831) (lf 44535523106831)) (lf 16443662517)) (node (node (lf 47830836371463) (lf 1597552) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 1008898681950814248) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 127553416003606) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457297)) (node (node (lf 319523) (lf 1135019264605519888) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 1135002771931119662) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 734172511369134104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 5534662808028219293704) (lf 128106595147913) (lf 128106595147913)) (lf 130307900154029)) (node (node (lf 44531361898505) (lf 1135006073083625524) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 127552744914956) (lf 53331750412305) (lf 53331750412305)) (lf 1112522164304265398)) (node (node (lf 118209782210711) (lf 810733698323546128) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 9297942734051098345516) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 107764488110136) (lf 1827019) (lf 1827019)) (lf 3359007)) (node (node (lf 99517413499013) (lf 85772107743256) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 9298077846437966217268) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 8707908139066776682552) (lf 6778560549) (lf 6778560549)) (lf 3473755)))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 783709905562746904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 135253889826896) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 89620667564060) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 8560027915313891016712) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 131407344877742)) (node (node (lf 10182836929063844724740) (lf 1135017068199903304) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424767508519) (lf 138549069316126) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 8781388847497343172622) (lf 14430134419) (lf 14430134419)) (lf 16980385985)) (node (node (lf 828746454143238280) (lf 1008900880973791248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 94565516820524) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 127557308317776) (lf 1826911) (lf 1826911)) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 112160387203096) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 98531217785703672605851654) (lf 13422690376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608430249)) (node (node (lf 112710479093899) (lf 13087522846) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 8560181037701221892104) (lf 130306155323589) (lf 130306155323589)) (lf 16577880243)) (node (node (lf 12147990677) (lf 1335374) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 7896026211044618059816) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 9076626827968315326484) (lf 47834326425623) (lf 47834326425623)) (lf 3449251)) (node (node (lf 990895282651824268) (lf 864791188308672528) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 6789149506826970382372) (lf 193520556818512) (lf 193520556818512)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 5235040272) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 7084261378811794538524) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 15033172046) (lf 57729796874309) (lf 57729796874309)) (lf 1941613)) (node (node (lf 43433863553039) (lf 810743601377476654) (lf 43433863553039) (lf 43433863553039)) (node (lf 92487031301390908245950482) (lf 774706004842872862) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 129751768203276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443547829)) (node (node (lf 118207768879251) (lf 711652306021711888) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 963862686750916648) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 1343524) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277077)) (node (node (lf 1368227) (lf 638992) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 123156980039726) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 8707908129171172032550) (lf 1925315) (lf 1925315)) (lf 3490125))) (node (node (node (lf 110511187370117) (lf 1008913529116033048) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 8264916049926136627228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035209) (lf 82472499068936) (lf 128107132035209) (lf 128107132035209)) (lf 139104127393965)) (node (node (lf 10035389073414974177288) (lf 107214598438966) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 7896107270340352737310) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192781) (lf 82472901722126) (lf 62128917192781) (lf 62128917192781)) (lf 7986913337)) (node (node (lf 7896026205551489900690) (lf 774706000279355408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 810742498443296812) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 127555697705016) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 8412526040113757855906) (lf 8264852997332330070040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 12080234548) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 114362363281476) (lf 15638241445) (lf 15638241445)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p26769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c07440d3839e0fdc35040d181a200140694e6f87ea39ba776c5930856132a6cdc3e9029a071a6bcc3eb01c607226b4c3e31dd9352636c86d30bcd35161e3866d0e29343e2de84030963201c40487c6895b12b42b284b08e6316143338e5c811f151c3f7877a811b023c001808c8e5f1d2c00087310e5d33fe32c849e8ecb026425b80ce81e3018c078444f90761d92078c41d0aaa189c2274041808a011c0248043008203c46878d491ad20adc0ef8efb1b2e33fc3148d9b0e0235e41228337043933fe77d8d9703be3bf41128d79068e1c046cd40f1808a011c0218041083a3bfc67f8d45056e18ac078844f1d7e16c4780c3f5039d3bfe0238043008235b47808eff1a253c0615b8d129dfb077c77e4eff9d7e18ac20e80f102ee113a77ec245066e088a294c4730c95148e29185290af53bee0ef861f0492088215fc09b057e03a277cc5fb0c893bde17483b29deb164c2674ef3883a11cc30e844c9de31c046ee4eef85c20d2a776c3bd0805348e69787011a453bae20d81dd007e0072774c5170af53b9e305803f08711e1642087849dcb1874767478b82160eca39dc73b0f153b8e15a82af07653b6604e80ea889310742244ecf883a112a3c0c41d1db11d163c085bd0e8a202a3bbcecf0eed3b8626f8edf8e821df276ec6050d093b6e329869a9db318ac2254ed7821e05ea76ac10902f53b4e2c88e469da30f642034ecf90a21ffa766c13d02560072765c127026e0072764c5dd0dc1101e2cb84069d8f164c2984ec5883a113a761ceb30b793b0620e862b089d3afe0ef862b04493af62c6850d09953aee33f8b969d73145c29b47e390a21f8a3afc8210ebd3ade2c684ca8f9b21043e64eb58c56088a3f5c8510fd51f963b688008e831d043f2479f908e1e7a759ce5910011fbe39f87ee9d63166c757c3cf03791f3e3e787fd0f1139262cc84d097e3166c7244b938b3a2e4a086c50d021a1a8461f8bcb18722e5634a8dac97270f740de4b4b8d9a0f0c389472d8c36190a326c5cb0de50436396810d0e3e14342c682c90822103c163864d154a2d2609f81ba923f36a43818d7c8c9b247c6d6864d1b5e2fcc3668c408c9b192c5a486e10bba179434181ff1b5219346be4b498c9618243008da90c9a36046ad86a716922e4c0f38bf08c9b36ac6af86a7046e2d22325c64b0b96193248fce9b1d521b846d78bf30d9a247c5a58b9503fe0dbc756c1e71ab53aa62eb85dd0d353a6e2e585cd0d353a16721884c9cff1884379472d821a143438f872d187d20a63a088288f5f0f14742472d89ce31042c483c905920b1c5a68b970c6e19a472d87148d4739642f6c3c11d35043639186a30a1a170c2c685ed184e139c7468aa51c920f740de81bb0e861cf405184b7017e15ec086801d13a21cb406a805b00a604043ab87410f8a10141aa8377034e28da396c1d118721cb45cb8e7f16011e361a9877387620b0a3a1c0c503791cf60f081e3076517b62868c270b1a170c28686a30e4617b46d7871b0e32139c2f68daf0e860b541348c3f077630e44e88b4d0e5a0dd431b84050f821f1439e87410f5e1d5c08080a3053a0794304864d1afe0ecc18482d705f62fca3a1c4e7058a2e5c61c89d101621cb408087570e821f1436e840506d62fca396c0d501ba074458045ed87760a7c3628ea51d4e3aa42f68703080a35f416a87c7048a095c12787431ada32346af81d70c1e011c00f820f0f1a1cb43a4878300ea07a40f580b105ee1dcc0d64ea99b521b1475282d5049209647558db10c36190c2e685cf0bf21a6c38e83a907563aa41614eab8dfe35f2754c6f10de60d240bb81790aa203ac24d857a9d4f089c16a4ea587b619fc38e4ea38c6e1ac2750c6fd1b513a7e0298089000a03aa74ec05b01d53a6e2c486cd0e2539d61f08e749d331d043ab81009d2f1f043b6c8470ed93a5641283fe9d271f1c08087598e861d62748c0e703a13a3e42387ae9d1b107c210857a9d170b6417e4e5b9cb61aca744c1130d8a14ca73fc3b91cfd3a1e33482809d0b162433487149d070b8473e4e8181ba39fe2d58e569cfb09a41e983b29cf716240d848458226064a412ce590f811d1e1e386690d5e209441387470e7a1f8c42287150ac2393273cc3d5026206ea4c2c9cd01c6261273bc7470fd6151a73ac2d9064d39ce2c487129ce304e40d44e6f82c6073a736c83f0f191a8e28684e70d462742732c0e31cdd1a8e1d783a71cda0fec35183f507ee1c8c61f86a118720fec5e58c1301be1a541af84051b060b4416987c5049e19fc3a0829d0eae028c08046a38b1a2c0461c80dd0b56395c1dc83bb1cc91a8635085d50d4539be34a8d189cdb102c6134e6b9a3203be077800d01e11f263a287c88f571d143d5480d8e5a20342e44e6987ee0b42733c167034d39965528e49172d1e9e42887a69cc7042400e4e618a2e14ca72fc1f304b9397635787151cb7209c72cc8471089395e1f28e558806394e0e48e518f7e393e42887768eff20243bf4e4d8aca138a725c3a1050139260648e4787b206f2722c3e30776100c05887c70366390e3a187729c8302c40d98e3f82021db442387549c7b13d471dc5a30b79101e09981ba880b101c1cc84049c73160c1dd81b09c6f16941f281c69c6b020c0d44e338d2a1ac22e0c499099116fe2e085610b7d38c61ae83e10809) (q (ReplayFast.packedGroup 6 0x3c2674d8f089f8318647de4fbf853e0b3a7dec5f90c893eee20882d49f730cbc0c04fab805a02127b5c58b0a613d1e09681109e570e9c1a94f1f879e06ea78bc3f103953c361fa81ca9dff02640664ef18c363dba748c02d01113a1e2988579099539d62bb85c68573091c02b82b89c8316bc0e64d0980b2112248fc49b01411e361f9878c908f342407a8cd4902b1efc2004029908e17bc01488150f9a109a428ce4f038d211e2f7863c907f3c443c9874e9077180c21c48379d363bfa418cea91f3920ae1fa8f368c4b16440dc42b98572189411048218ebe0002226c62b0899205e3148f1e90230f14720455f8c42157a1a3c613068d20261e38f46900f3bc46e647fd878e3a1a3fdc91f1b5d1fe60168faa8fef014c7d547f58bf23daa3a6c41b0e991fce0858f168fcf042c79547438dfa3c320f6c59b0e8507560ea81ec83d707540f54429882610a2109c3571ce9075e0eb8212841b075c106420f83ae083a3e5c3f71d21110620a84408eeb1f2c3ba47698f961da23adc7cb0eb51e6e404879a8fbf202440347dd90121f9a3dec8090fbd1d9e40487668e6b1ef439a47398f7a1ce239bc7fd0e6d1f6e41587dc8faf20ac3eb479790561e5a3abc82b0ead1ec641d87b08f33211c3cc43a5908e0e92049c84701251f6642387da8ca3214432847ad90a21eb23dac8510f690b7e41082de892f20dc24b472b907e1caa35cc8310d71194640b86508b9320442e4456d8ff615b23ddc7f70ad91eb63f9856c8f371fe42b647998fea15b224bc7d9092d0e963dd83a485bf1eb416f42678f32099a39ac79b04cd000639a80008e671ccc000472b8e56000239bc73700011ce639c80009f6f17743414fb58c46111a3a7c0510e9d3d7e20e8f5e9e8707747a141e98be207a2788c0511e2133fe20f8cfe9af316ac6bc42bf80ba0afa13ac1e104e908860ef8220843f077c10f449f883e127a102c1dd0409080e0ee820283ff07740ff420183ba080210ec1df0439113620e844c85d7078c17541fd83ba07f2739c3c91ce510e620d84389f17189c7c54f7d83c23df23e9c05d0fa53afe0328ebe9dcf106c7734ea58b323a927d9c3b1075e0d2a7d8c01d0bb208827d7c5170aad3eb60ad801c9f57095c0424fa980b23b127d3c143002a032a7d2c057048e02127d1c2d31cfa0b52741c3f31d050ce602b824b06711e563de87949f43095c20883969f3f126c267432d865a0eca7cbc0531f2d3e7631086f09f3301547cc4f9b830200540764f998302001c0424f97810a0014076433983be0ce27a0ce9707f93b060328ec08abf157c378452b8a563d027c3c1d7054a083a213c413084d08460eb82109efb195c7be4f69848a0cdc1ca434783ae3e1c1528f68844b01840ef834704493e5604c857a9f27017c76243398c520ce27c8c6290de13e3e32a857a8a9b154c2a64f8d80be3c627c5c41d00c6155422648418b2614ca323c25b0c8d112e20e8059089520664208818903f20dc40f47b990a21ee41d2481b8c3a206a7c4c25b01193e1e30984db087d3ad635d86f28a73077c75a408b8332022a29ac5350ae214e27c2c59703713e0e2fd8f789f0315e47bfc5770aad1f4e15b8efa8f271e4c3e94f77802a001c06544c7898e12ec2bd481b8bfa3dda2a6c54d0af51d263a4881a9efb0ac4144809b04e93dee38c8722868b0cfc1a283b2901f210440785c89ef3186c322422383be088a324c61d08de17f43244f7788de190a19cc33904453dd62098021084d3dce3b687789ee309c41d94f6f8d761bc27b6c61f1ed70924322474f83ae185c10840938e9e024a7b4c7d30f26083a7b3c25701190a1e149828707651e4e3fe87928d4b15dc264455f8bba1a922aec55d0aea157a3c0c0650f013d9628b855a8e9b1aec30385e686a31ff43a6434f869e0eb41a84f63800e000c0bd4f61800605f2223c41d088d3d7e02f844a863307cc0a0831586320ea418a4f5d8b163d6e2d685c69d6b019475a4f5982ca16c42ad4f578a1a1a227aac4790bfa190a7a9c02d010a003406741839afa063c69b417f8306003c0bf4f519ea23d4c6b082351afd3d4e11c823b1ab53d466478c85046e32027a7c1dd006e07f27a6c37906ea289a7a5c10902851a262c585c68d0f1a242e686869e9314342c684d29e8f161405a8d450cda0a0442587a190561e823d2c7cb0f493d1613082aa9e87182c1024f418a4a15ea3a3c4f90e8d3cfe04a80ca9e7b1aec3704f3b8d76181c3704f39874e3cde2d781d09e6b163c3914f33866a0cc41d94f3187e60d22797c10902f93cb627c80df0d2a34b2621c4f90a16140c6214aab816a2aaa795c3050285387670e8e1883d30754012827903d1387670e87031bd11be609f83128deb1bd42eb86f89e5319fc3904f2182563c82112c62904493c9e076826b012a0a723dbc83b0f6d3c963758a328a4314842cb812b0a653c8e2cb852d03753c862cb81ba9e3f1bcc37883470ab13c762d785c69e3702540664f19812a03aa78bc2ff02853c560f0826b00393c4e00885e69e23185c21fc415087d38be71787031be920d641088349e1f0b841d94f0d8dfe37b23a4c83f0e913c2e007801501d53c2630c86449e0f0f8c1ff48398776100239fc73f10711c3e2c0870e884b104c21247d1907e1f42782c1d503d13c0e02a80869dff18643214efd84d2) (ReplayFast.packedGroup 6 0x455600a81809f53122c7d48480a2a7015c10e5151885613228a7c09b04e9453606e85ab0391452e2158534a29304fc0df51178b2e445a8a3c0b5228b13b483551438a3214ba8a0c0b5020144fe1368fec9d2b0f8474a513d9ce6044c3628534a27716a40e4513987ca072289bc0dd1cad20261de906f1012213c1d087c9080544d61fa83b29fab00dc7ea513385c2441a5a4c3d5169144c60ac85a9038d44be33385031cb641f2896c7c9221d44ae2bc84c8a2530f4c09f80c9037d41f6333907ca24f162485051258f5e162474290a086e70dcc202512387620a72890c29d04d20b4a856c0b5218918f6307863ca05b168c85641e9878a40b2012c02503d143fe2fa90fea1d7012487550c789d2431a86bc5a921ad1ec61b787b0a07f0f0481f4fb9821e3ee216fc1db05bd099e0ec82668e6b076439a4497882e125a88fc3c521a944161e49104a2030164880442580561092802c0512009402602a90089693165c5a44e2f87e23cda37ece2f0dfa1c046f95007879e101a085c30502153f5e01f8fd684ab0954803444d80ca11327a1c03f1e8544761f890b8a23715fc27f85bca1ab161c86a5119837a432c0675117837606f404a8ecca0970f242c4876d1cb206c48258e72a22b0854798511387720ff2262c587098944462d085830b75443e1bb8404811f023c0e3510d8392402c081510b87aa101a410c09100462082884c5a9029e071a883c16307ea0d22882c5890365440e2cd81bc898b02cc0d944b980620944876432b897213142bd432986560e7c19446978c9e1a5a085c10b1ff1440623a8e90a1ff0bdc0f5424f849e0c4a87ec42b091526ae12c8f78930b26144d5434780a20d1a789c0131e2543ee7618714853700dc14d50f98e32104439150f7807e43b287ac03b0a6943ce0cc8084a1e33f04161429b8c0a0a6c10047f58c3e1fd2877c471011143b6148907e936b265c05c89b4a1d7115c21f50e9806a032a873c02d0199439615e80ee8c7b17ac119863ca1c716241e48714a1c33944200475180ca1d4286fc7a10f89416e2c4905a9043208408f50dd8c323b6a84cc61f0c893b267648682a00300ec84c46218c423b6a3c4c03d1e950d4620d841d090d07a60f4878906a24002851c5a52145436e30f8220a1b30f9420050d7829e071286ac0b9036540b6274857f017206cc81690c6a1a7180c300852ea1a31edc3e146598cb215ea867c597013a15ea866c583207d432e5c98035109105d60b781750039432628b8530a1330c3484c50c78afe41aa36dc6d50db6179a862c06d0209430e1fa85b102ee073a860c48b0906187476250bf8b06428285ec3f502c6072a85dc5b102ca073285cc5b102ca073a85bc3f502e6072a85ac58321421f942dd50b389ee168c858c583214242be3f285bca15b037427b81c921571ddc2df50a98b7e0404853c75b1015429606281bea1470724141c7770b7509fe141839d04fd42861e280b10365427e2d28afca13b195424f48498b3a212284dc3b920e142663048204a0ef167483b509782663e12840c3d5210135162bf8ec31a89425610a834ea12704cc298509182d2069a83bc13110930f740dd47b18d9a0f1c33487111092212c3d887a120ed091612282c2a11f18a410f508d8b022d2a845c2611011422628f8110939b13d44e65087805e0222842c05d0439420e130866b01720a02840c131036d41fe3028200a097044c825507d8b0a1c523bfc77f055541ee30281fe8eff1dfc3d45079895e15a42db507783ce09f483ac3a305f541ce30486050e3941c61308280a0df16146a2506d87ba101a835c48f095d41a681e87c0a0cf0864798506583de0c3a831c423099541863758212a0bf05141a7505d8cce416e1ff9059904a1c52254d0290951415e31b8708a0ab1edc3bd50538a36044241ec7c91079414631b86b2a09f0e3403c81a6a09b145c2ac504b8d8a0c4a824c48f09c5411e73a84cea08b04e418950198b9e4062398c5030e61410e2d78e6ea083189c223503f823206c281ece59169540ee28b852ea07315a425750378b223c7a81ac151064d40ce2ba852ea06340b4255502f8c3e087a816c7db0ee140ae313844aa0531ef442650278c1207fa812c8490e7e1c2a811c49f0af5408642587db095d407e299852f203b00f441d501b8c021b8480cc5dd0d01405e01d81fca02b1d0426f50138bfe07fa808c5911d5d403e2c881bca01b018c224500b8eae1df2196c3f3065a0b0a804c1991e5d257e4b4896501c6257a803c5ff00620802731c05b1cc5401630b820ea007042c1755001808201da7ffc03704013ff620583b29ff716c40e84ff98d7a0baa7fbc03b0c120c341014ff5948a13a45284cff813233fa7f9c02100ed3fc625787db0f753fbe17a8fee9dcb018c77244258bee10927f7c5f503d53fb624c865c9fd70b841a64f0588a23c127f4c2270c951d463158220863b0a141d940bb8e561d4405d404f809e0c741084fe78c12080a7f2c56f0ab53f8e09c8e609fc3057c0884fdf8b1614c47eec5750b8d3c162fb8f050f9e109a7edc60b04053f66019847b01113f5e30582009fab0a3c1004fd380aa066c0424fd1806207f27e7c05908ee0222269c03308fa0222266c4cd0ae6134a7e6c5bb0f3220027e5c2e1061d3f2631482209f8f09c42f34fc58baa1a027e1c09704e9))) (q (q (ReplayFast.packedGroup 6 0x2aaa09dc59b07aa04ea91bc76d214140d63759034a46b147c2bd52338772100a37cc6dd0df1481e3bd91f9889e064a495c69501be1d1a494c929125600727ffc6091ffe0c3a304c30f0c120c4a89ac2e122691d765a4875c86470984191514189da45028f9c113109146c672790d6983f0c44302917a957315dc2ac479da01603ea3aecabb15720f5c9038bdf23f20f1405882610f3a1d748f94ab995761c945ef83cb240e07e49198bad15720f1413091f305ae1e7460f8bad04c20f9c3dc479d878a1dac3ce81ad236209ea8f9c3c506220c4c0f2811323e548ce5ef83cb240e0f248fc80b104c2449c3b587710f4209ec0f283110ebb0b5c170875d0f7148c61bc806d032d47ce8f981aca363044c8d8522f80a60212916c0391e7d48ae2d881d283230d840368190a4533a5c8874825904a100a913c66b19e9481e36e9206a44b0fc40e8521d8b26132260fc2e1183d48561bc8194a41716c40bb81d2a413189c379475d87ce3082191c6950645047e3ae811e8e5f1cbc03b52078d8a47e455d8c71232f465c89351f983f22eba8f9d19504f532963ba9214977f2efc1a64ab9975a02c455c4ca1957602c45d74c979942325c11b8ca4a3e3480c6428d67046635fa8f3c0df020107e60fc8726811f16a404751c58c5e09728d0c5950e39466e7d5802d23e1423e06a81009dfb16745c982970e3935c61f4910c9a0308ac6b34c77845a359a50ec0a10ae61c72190c16720cd07e61658411058e07e218ec5d90bbe1a6a15fc363184107e65b382bf0e420f4c0fc83f1063a0c841708a1d0766481c6b3828524163212190c21f243a321218ecd0123ce01541d88fab010a07dc01791c4843f0d8c1bc8a3083f30afc1e9840b043e0b840fc91f918ee0c720fcc2e107a60d2c90d91e703f23bf4642828701e633620fcd20503f2480a10fd209040e087c8479085043a454c30f806106410afe15f83f116ce35c461082e1143a441a6b8c31b17be08246378d71233618dc1b18d7e9ae3172c10f8d70a33708247b691f2857f466c2058c2116ce2c6417083d317be253c63780db0c6e468463b82bf1a294686170921b02ce05748d04c7798ee3db28cdcb1906362d9c5ef80db04120d8c8cd5223816606ba910c577017a028290fc3c90989485e90b877a9cf70f2473d521d80da294a65dc4551975486e1708348a43301bc0ca5217889e06528d5c3c90b1246aa8fdc0a323f548564278716a427073c02d81d0a42302147d5802f036d31de1e98c7683f307e47bc515b805a021a63bc1f90bf60c4250ec2e1143a0d340e58bbf8c5201741104a1d85c20f4c0b1817323ce3bec18ec31d1ea10c861908a1d177e01b41b08c84864330848ad8c7723360c8468e520f8c6a1ac2904cc2124122874573806d06c205346a38c85241b3d8c02a8084a41348246b3836114a5482e1158d5aa41308246105207863a48169028235045e3562902cc8304523202901d203046208bc64752039ade08ec64152019b5636b43538da89ae31a846b891ff8d2a317a683c509020534067cb81ca98ef31dc680823b1a0d479e1e9805523ce02128fec2371ab147ee7219104a3f30f4c7d291e783ee479a8fbc055030120be08186b10eb71d6c41742bf857e0eca8d0c3d30766468409a8f149dfb34341d9805b1df947d60038180a3e70d8c6b351f1801a03328f7c06d16ad44a62cd9128a3db05140e751eb80de065a8a4c59722913afe8478ebf043a01842ae51e989e6040a8edc11323b5479e017830ea3cb06048f1c2e302120c3a8f0c3bd0e25477e3d0877ca3bb1efc20251db814606b28ecc1390629475627c91d4a3af13b462d4c478a06311a8ead14d21bf037474c509ba1be426a8e9c3bb07c647468c684c49ee73dcc26251cf83e60c3a8e6c5111af547161e991c4a3971b748a551c9816638fa8e3c4f90201471614e87190629470e36e8ea4a38304d418751bf877613128dec209047d46ee1f2914ca37318d435951b784de0eca8dac169088a15728d9c5710af213428d8c1e5062946be1ba8404a35b078c8b851ab8e2a3a1488251a984da0eca153ce4f0f4e0a9c3dc4fada2d2040a0b0c1611f59469e0298088a2df03248b751a58226019c0cf51a3a31a39ea8d0c3d307660c3c0fb8f149cab16a472a4e999d321df28cfc4f3087a137a693c43d1a4d46760d481a300aa022277ac0a31de945f61f581c89cfb0b8c73e51478b120f248cb81b0a14b039c8be5029a0de40a48a3413b827642928ccc361233144ee06d83eb2275466e68690851acd46661048d66a32f3a1473951958f421dc2840d0812327074404a9158a32304a409d801ca31f02cc3ed9144a31b3a5c20151518b2645428c5ce51080546261f2837721c244228c3c3151fae14d237cc3d50df1451e2c2866d228d461624d9158a30705440c95181814644128bfc3b107560c428bec0e5003945ee1888313007608028bcc19322ef1d9c3e351758cd22e6a8b9c4f920a145c6171801c8eff164c215912b0a5d0c8e6bc83eb0efd0a9e1538323038545be2cd81bea2db0a6c18b516b8272452a8b4c7590f8d459e24c849b04e9458e0dd916303793f1e39e8fc70765459602f8486a2c700d406751619d2e1012172c2e50765457e8918316a2bb0ecc39e826d0bcd456e06d80df161545660e781d100b603b28abc0850909) (ReplayFast.packedGroup 6 0x8e46514c9d993a08cc6e04dc99b9233241158dd6a3bb393c8ee528780b6017490d528581b62382941c3d522e31cf48b883b2904b0ef441291e0a50316941f2927f8b7a1ddc0e4527d816a42a293dc7df0b7d3eb67d68404a2ab00348aa5279830632120e1c3eb03850c9688f8e9724650bbe05c866b05dd0a860a792072211070e72787b50f72070c1508324989f1b1462741b79e9e405c0db433f867e3b8a90bc14f242d49de09981bea4eb0ef472b52738b2e06f2074d1f501d2179a934c05b02f918163028204825f030c09781b686830d04934421387c2084a91fc053247e03aa938c02d1e352e6e0028b9aa4df001400180eaa4db00c4042526b84523572074cf13003203a2934c10f05d71afc1754cf58a2233d2193c3e9064d454e10e915300c2067a924c59b025e4922933c79f0ff945be1ec916ea4cb18dc897510d81b644325d5cb6303ce2eaa7a1d02720f63d3c7a1901724b549760518b92a4af441c929c2b721791c463348710a49303140dc5239876e100a8f7c6e30e0d46162bb9184a2eb0fa46104c6d84c20efc1d247118d9a1c4238bc3c30e2d1d9e3b382fc989f044c17e4bada2ea313c5d6866b18d945d68f7866722e947be8f78baaa41f0da48b0903e9ee73dcc8a6520b87b60eca60fc3c1183d480e04e91c48d471a8c3e0836b080947e6414920e84270d5c10951c58b2613448e284cea3eb005c00880e88d271a4c31886b08f671ecc1d951d7802a003c07651d180ce06828e2c42b0a2547062e686e08d7b1af43704a438792290a8dbc0350285463e360851f05d544c608982f88d37176c2f0869aa227005400380cca1ab005406650d18776100a82ac3bb23a13ffe1b48f41207d3f6e24784ed09c532966528bde869b0b9c1a645ed8b1217b27d9ce9308093e9e03381e523893dc66bd8da505ea3572764c51119b535de06e90d69a03197c362871c8d9f0dac88946c98d921b3c2e44ca5a3fe31ba650c69509c531de1fa920a85df41c48ca90d484f70bbc13d476fa3f21dba60fc6a30f820dac2004bbf806a3e9a3d9c51b0a320baa3b3c7670f65047608b811d0e7118063008ec896af42f40b18bbf220d2c5e8c7884a840717fc10142ad855e3eca154c2ad07420aa2337c5fb0c8a175c37045ed8cde17b2109c21321a20ff2565c65f20a12aae01781429487487c742907c94170fa489849ff8b961b8243fc15b05d51d763b681b0807f00fc7ed432782b216a41939055038d1aa62fd86e08cdf2134721903e8567001c007808483f316241e48ca52209064623a855882530644094837b0e4d04a63ae866f03f21c84159875d02520642107cc771afd04a642482e10b3a231c80083d707e60ecc137911902523dc439e90cb172641dc771921b0d52083c6ad8d67045648e464246a9a4360b841a5887f0db6007430d805524062d9a159c19103f20acc1bd837d05a90ace3ae82b30cdf0b2439342b383f21c840c882e10566166415fc6dd118d0ace39083d70eba06441f981f905c20acc8e08c1e83231c9c20887210eba06441fb82bf07ae41dc3548b93109216740fc8acb0592495c6428b17148613e46bd84c30e3a0c14800820f1dc634046ad42bf857e1c9a159c1f915560aca15fc4110eba0afc354866f03f227fa15fc66f03f20e245d782bf24ba336215fc75d05920afa337c72708221d74390866f0d5207e406882c92476321458b8a4309f235ec26192608d530b24505466f8eba06441fb90b907120b2437a82bf1b0e193e61085f18dd6319a15fc2bf16cd0ace28891d719b5083e25083d70e1a0a7c176830520021c6477183b31ab636046b382b1056617c46868d83009a193c30a820f0f1e20643c2866f03d61aa40158d7b098235da565c51123ae35ea0c8c72708221c840c88b930eba2b2c0fc82c9141627fe6508cd883231044390875d15960f5c1648a0b13fe06449298c2093ff028c56581f9247632144ff8b1695971c9c0fc87210eba0b241c48fff20ee30846378ca119b22d5c1b18aca96af3364924836316ad3ffe0518c2118de317c9248b18983f46dc7ff424f849e0c5a60ed26323ea033a518c3b9050127fe5188a43249227fc0368aca8323064460e48c787ae307c38e487f90fe0de446350e9862600ec1884fffa1d23ffa8ebcc4323ae3132931c00d0006033a929cb1914a62d9c62f806d24a5473e00c800b019547068e783b283e707cc8e0526187ae1b748d0525f886e0504763525787ee495a92ec0b11575496e2c984d10af214da92cc0330999495e90880e724ab01540e552518c1200c4187442588a21092528c5d70c8906465288b17032147be3368c4c948747bc521524f84de02fc48f4d7187c20ff258bca5100da2d8a0c8cb63162e316c1f4814d248616ac06e877b1ae2493c22784ed014606449288c4ca4a716ac06e84f91ae149462cd8113037d493e07d900b0385493628b8b4188563b1a0fdc1fb06291bde31486f69417087c5a0836514151826187860904013c660298f18a497145c2c9842b0a5d492606e84f91d32490a923c5d50d0549160b9816d0039490e1f4914ca39f0ec413780cb006a473a920c5931dd12e6e00180ec8ebb07e416884110eb92aae5558a7f01662e6a91fc005010948f60029158a4773eac016800d019528c6518806d168148e602a8faaa137426c9194aab8162)) (q (ReplayFast.packedGroup 6 0x106c94c48ad90c6249c4a744db89b6250a42bc45908ca32c2429c85310ae0374456485381c6037c429531f926a22ac0598874a61f168c4a1413388361084099930ea6334bfc86648fd928622ac44488fd0b464c624a8c3e52465228645081f912a14b1e1f18402a2af17642e8841d0026002c20d9156a533362c94c8da092934b1c2df4907920e1bac4a441d783ae1f528abc64522ad0bbe1e282ee916f25740fc88aa83d319ac0f44867916e219a974c3e521a1352e1de907c9147442472890d89123224497388a29277053c6a54861927613d4285886091b3160c1dd92e891730b8430444b189621002436c86d217e2362446c8b9111940f681e8800a63b160c408531b81be3f6a98cc5b9262f1f9486648b983f222e298ac119032544361f5910ca0d713ac8354dd38dd6374a989c3dd0dc120f641e870aa6230f740df530f8b2e14da986c6eb1aa14c2e1e5930486270f5c1894c8f88ae323a193c2d906b61bac193530988361084983c5950a613a5e74b81b0a60b0b841bd8312a6070b841bd83ed06914c0688f92ff8fca16fa97cd20525b524ee43384f71275416e40085b690c7218c82d528f8bb2174432248ff841223fa82dc41d0836416c241928f0ba2176412d8644a5b316b42ab528fa27a248c20d841d10c6120245bc8b701b6238a45fc8bf01b623aa93fc5ad0ab13fee1f88ffaa27b44f420d928f25f24b6412d927ea5fb0fdc85c52fb8ade06ea027c615009d4be620e841b1bf211442ec85d125b2383422f86431c214b6622892a790c6144a947c00b00261144044913ca4ff49fc6ff84551c3149fe22c84531c0544f620d841d24fe44f4946527f8836107422885d90ba24a3c3218cc8a35736346ca8457191919762d283e90cb9416e4918863083a416c89ec4510bb217443214cbb88c632ea742ce851cf5419617083d320c940c6953911e9d1b07640ed83a499df0fac93f492f8b1212a487141f9a5b207e2252c3f7039d07e64a781f90b7e106c2528800925302cc81848f18d2a3a8a431c5c30b8a3a32251c1131cf507e696c84e7083624bc0d5870d0ba2006c009800b0bc600640fc89290946218c47880cd016604a436686e119dd23c6431812911e124de2d185a1126d24be27381f9124f24bc49384ff127524be27484f5125d12963b68e59227a39ea251c4a5094646aa742ce8521c54b6620d84210b164b6429892f78d8a044c8a352d98836108496c52f5814646aa0fcc41f083610842c9852f243a132c362865f014607e2789cf1301d94bce23f864aa5e3172c2ea8684a5df1b7482252ed878e19a42c08714a1e70f3c88b505b9b52367422c8d949fe70f2482d4f7580aa43ca3cacc390d2a30fa0ebc79503ad17be2f784631ee920d62318ff28f2320d43c852eb8b961bc24f4c05704960222303c6072599275e27f866721f527564eb89e90cda27524ebc66b0cd2275a0e1c3e5076e0b641fe81c30f7d0e761ce82aaa4ff142c06d927ea5d30f942d28d0e8647038c19152e7878e19a487d527f8b4a160493f52e581ba13dc94052e386be35c22fac5af07e2073a0eac0270bea0752045c055005e022a2a9c55320814b8624c84cea5bf014c04352dd851e3f5a323c47f0c8d4b6e6ad8d6704563212603c02b03a92eae5d58c06a5b3162c29752d7879e49ca96ac5790ae614ba969c5ad20993a463bb8e90a5a3164c29744298f9e10a2594c66b16514b3e0a683e905054b362c58e60a5970f4c0f7915e9f1f16242db8eb31ce51a068698f8f0d014116170837f20894b261de866920b248ca963c6af258b20a440252c3880212c42df52c18b0625f295fc61d088d3fb63398feca57b19e436c871ca57716d439352b98b4216ea95bc3c1036107fe0fe81ff0006172c1114efd87b63bf2911c5872445472e09c91caa127165c84950ff804e43fa866c3c12199007e00f8d5ca1f7160487d4f4187763d0295ac3e307c22f12959ccb508be3322958c3110a5a0c3a957c3c70e254ab61e281b29f63077c7d84f419e8206ca6e1c1251b854aae2d285a116294aa62d2898ca54f3a14837510987ca4422952c0611e5d20e61f28838935b26b44c0517d81b645f2951c3f907651dde0068003019519763bb85bc84e709cc32e52a18af215cc299529f87ae1c7294ec5bf253712c42025299894e336a94bc59d0e394a5604d83b2a527001c171812d0c1145261ea91489b8f146c6e3529188c637fa946d28d1c06115c708528fa51a32d422a8cbca51b11742318df89b87147c6e151198b3a2e4c04a9118a51717ec2ff8310a513394491951b1954630a405989caa2bb16642644fe187aa46b4189831103ba46427a3c5310a661b7c21c4e35871604e471a4dd78166296a6e7c5a50e8a07126e4d1b10ffd371e1718f469b870b8c7f04dc187ca100a4d6c9a7141626b2107c20f1ab536fe09c8141010933461e9915c995b1b5c2994ca39c1a386422e8cc2993f00bc18b4c799a1a35ec07a8cd898eb31e463a8cdb01e6322a63ac0f501ee31d264cc059006202223bbc777038d31e66888cd101f231e2141c5a50506071a64bc0b5016229825c2c3e51ca52a5e5c289bf216a2a5a11ac235193e32641168239192d327e11a823b0462325a64ccc99046636fa11acc9f194608a411a8c969947373c1158cac993f371c6e1822f193d32766e48c9d045a) (ReplayFast.packedGroup 6 0x222c88188b2912b236c05a8847112e225439148978162028c5c988a6912b0b2443c83cf1189223e5c2840490ef236c4478d0b016217842e981e103c60ecc43b868303ba36ac13c8d5e90ef0f5c1ee83d1112a21dc1b488969ab3222c06e889a918b028c43c91031189342e1f983ed05a131e61f982d0911f223c05888a6911f028c84b4847908e223a460c3ed079e1cf2447c5db03be17940f1888f21860fd463c88c11a1531e611381df001200440f181dd18f1223e44782271a160e0c16a4d0b9ab210346854d5986f63a9a206c3ed081a1cf2685c227072d31e696d9107010923060b186f106a5211e11381df001200440f181dd06aa48140429107044e002400881dd03be481404480a3002e211c1138009002207740ef92050112005c11482371ade11fc6b580f501d6342a423cd590462358423f8d5d01d6211a447c2270146077c004801103ba005c10792db011211fc0758c7890f32304058888e90ef21dc058887893bb13ac82449cf8dba3f8a4e6c61d1f25141627789cd139d13be283850509de2772715c2151ddd2e7e28584f7173d275605a80b3150526866f786ff1c5526764ea899d1342199c4d14e898a22144c23c84d0948b291428584f512d129164b684f7148928e62da8a391fea28f251cc4f509fe28e2731c50b09ee2c3271dc00d0006033271cc76f1cf5370687081c69b6f162c2158ebd0af214c26d3c58701663d026c3c3e5231645f26bac3f71e6d139621e84e484e309c47f64d65a29a13dc86f4d498a0e16fa691c14f0505347628a853699a30fdc0054cb1a14e040a605c3cf0b22403c60581ba992b07449098890981717d44a18e2e97ef0ef482c840288d315042344bf58cbe49823c4c5330f1214ba5c0c19722ee10023e5c5af0f952dfe8b48104801716bc79b800b039d2cd61f28a07a40e071a502c377077a228a14cc76d1cb239ec744871285170a2c14c83b292bb186c35f84d692af096c7e0494f80fe01ec00e4943812a00d4005493783a20e9c0de4935862a3f5c92d4927a2c2428248ec58f0b5e0f740dd900f21963cdc0e780950015241e08c836922c206b2329c05f0891188e329862309ad23fe6d38d1d01ee325247ec3bd1b81208673d8821220923ae2d68fae91c7195404c849e8017002c73148dd801643ca467c00b1fc123260058cd09187002c8d648bf801645c245bc00b250522d60059190915b002c922416180160582455c00b214922860058fc69123002c88b4175801605d2446c00b1d951b6e00586da9113002c766487580163c522f3c00b1a91135e00585e6803b002c00e44d589aa34c426b8e1489ab135426c8d2490db40ac2ac48679e7e4712431c2c501112186430886316f6199c5bf48638cda19a45fa486197ee2e043358c0a90a731645ee869518d11e563ca8bca8df709643254647805e01540cc80868bc713dc71d45df87ca0eec2c185d9a31a06ca2e8c3691145136e2858d0e8843079c13f441f883e281c1b58a04883f0dc41bb8b3486a3001c7b042238a8236520fcc36b0961002e1a8800b03f22574111800b0b0632c4400876d1c72044c984400b801622aa20ec3bb25c504ce1fa816306fe3faa005cb49001617442f18407262604ca005c00b06a3218c4a7400b80160d4448e441b8a164a721a8c35110161f24887888886a321842df43479c9e442218ec3b706d21002111c91d001721d4005822310c6253c5f88927044314446ce40e980da040a005c00b116e250c431894f09b6218c4a7930f10c2088c2de88010fb223f48e18935263e006e930865f218d00661f6834680270dec777400b84460b1c00580190bb2004c110801b082217642ef85e30ba203a432288bf1a45006e371911d111a241a00cc2cb0445002e18e8223058e088c00d8013001600641658fb0863b0d4420d8223058e0c74475441b8bb2178c88e86f0863b088c16385df0bb217442f180e9083a255c18e841b1a31107642980db1169106e34a894286a3088c2ec85d105960b1c32283511186238c31b8db686a317642e88223059619141a88db70c6e233a1a8c223059623241a8888d11fe35d21a8c223058e177c2ec85d10bc603a44338d1c868f0dec7f542238026088c0058347010a10849478351254d0d1e20d841d06a2089c0098019059203b41238346883b4a9c210441b844e004c00c82c901da09241a3d13d063a10746d68d951a260d1c6b6422ba46e2002111c41b223a002c2e888ad0402176400985e3083e035478b90bd04461bec48388cf1aca35d4114822b1b0e3f4c64a441f8836447400585d1115a080421085d90bc6107c378886d111a241c6b28d75119e08ac1168c950c8e36da446c38302c60d3a436c5d90026494c111441fa23a176400985e3003203b485e86fb120e347220dc8ad0842218c80384110bb21744322894f09ce21b48e7841f08361fec38c8e490a2121b644688a10b4a21b444848ada00e0b2421084e710c6253c456911d10ea24dc46e90b5115522b626d88ad10e9248e7618b4a90db160c0fc90af10d922b645588dd117e204226dc583115510864568421239e107c77689228843136c20d84212125136e431894f10c2136a658d30f0b75136e491831d0bbe17642e8841d0bc600648ab8d931b460b2478984db1a21248e89e8922915b002c00c80cf0bbe174434288ad126a)))) (q (q (ReplayFast.packedGroup 6 0x1b3481285e091af0f7494b4007800e000c0c048d3967a29d45b38b61141e233686687e5222123161b584b083c313dc0f045d1876e1742460c45f1975078e0f1895c914f00bc7ba4047808e2472009c3ed0025222e2c5903a910b0f5c977487d84b64bca438c5992579218e2fb8c0683ab0bdc0ea44bd897a238a388c677227d1b0e8aa8c1c8d370f8c84d45e1877e1c42109c3b70425176e1b290348afb0d948c1443b8b4e467a0f9c38b03e5002634d85e116b6037427b851710c61a6c2ed80090ac215f42b285b50b7e40b43ff83eb07d2393c3f18b331686071427184df028a1a2c21d82710d8610ac297855d0dde179a361c187011a192c2898b4d00de21c466245e196c217845ad42e985d21b0a438c63516d5218e2bf8b548d37160c53a85b5141e401c393468387ba3a9433f80c922de3fdc890460f86d64a722f2c4f70a162d622f0c4f701ba37242df45db8b022db22e9c51b0a6112c625885ba876b0b9c0ae8f308617161c7a042f3801221c2108c3bb07ca169446c840301ea394a004c21100121c9a108c40b0d05083627b91e683c3037c98e41dd87821312004c1dd0012011c0f0821107ee0fcc43e83df0419084600482110bc2239a108c1dd03c2002402383df110a0ddc106c20d08090786836800883bf0c2c1c840eb87ae44d2013c503239246fa00bc3f306a500461dd890680131a6c0088017001203ac0ef81e1004e0b0c1ef83ef1232231445340278012009c0eec71f1231009e34d8011002e03ac17988c5111500262d7858f0b8e139c00481e103c61c7c0ee802707b63a941d988a707be24641dd84030f821db48df8930804f1c7c1688d7507ee035439e83b507ae009c48c88a711b608440588e9283bb07840f181dd0e321c6c14e8e69076500262c785db0ba600240f0801103c6005c05180cb019a0f6c38f88c1119a139c086850d0c863b3c94683b307be218c1fb860f0bb60044767800903c607748d58105010e066c0cc87570bca0c3c3e2923911f1218e2ed80111d9e1a6c004801701d624648d5810510c61d5c44587c521a12336004801701960f6c066867f0b1e1c7c46088cd0b8d233e6c58cbb1b3d23362bb85c322b923060f081e3118216bc1d9891907be004400b80eb1a263564462c3bb080608363df8e4f041923060048017019a13042e345e1909216bc02383f10b3a0a7c2f0801705a22fc477e889f893e226e293857a91271a9c06d8e989117227c449888b1cca226a45dc19b0ab522c61dd8587036121f61bb835f10f9211e3628846915f0df4715489786224bdc187475d82261d7244aceb325712206344858b206521ee2d28d9a90f31bac38348778b4a21462c085ba908f044c9664813816206b23c3c59d26211d7e1e389d68d4f16948be469f88f614d2341c3d10e7918f6425884f0f421f2451883a107fd183e2d78011002e39040e783f701d9083610688ba8bdf1634823421191f208446b889028bcb238448a85e10bb6004400b858d1e3a03b434f890d0a1a42ec06f869512123b3c6938910881b03748e342f387ca22ea166c5a9029e2cd20dac5ab0369084648c835712050836438914d127d06d62478ff082430f047ff404787ba1cf2013c2cd19ba103401380470d8a17842e980090022005c06588cf02421a0c43b81b511e623dc3348daa836b002400b80cb024206d446082d0836b1b342ed85d30bca078c0ee83f30592245c1b58d5b11420bdc0da8d3482430f744608120808f342c1668009002e011c10680cb19b908360ef802703c60d2c2e9800903c200440f18017116e0ecc1ee8f3c808f002400b82cd19c2032c460875f002e00240138011059a338406588cf11823614023820d07e647d468d821106d64a144584211915e036c46f420d808e005c0048011119e23040ee8d631b0a077c0f081e306920ecc0a281b51a7a0bcc46988ed11ee22bc1f29233104a1efc2b08850808f005c0048011119e23040ee8d631b0a077c0f081e307ea441c1d981b51a7a0bcc476837710f5009e2068227059a174c0ef80090bca005c18d837d19ba033c01387870dc235cc10690c304b2095c6da8c930c1e011c108878f1cda1f34409863d0bde346a31ec1df1ae617842ed85d30022225c15e8ec50d0636f46cc8db908ba1a9c31e420d881a174c2f2837d0f0e1b84013801706360b341c08cdd00220b440758009002e0a7c0ef8d73019e089c68d804d04ae0834649878f0f9a17be07b8da504b213046da85ef1b211e1e0048017059a10341c08cdd0ebe032a013c009002e0b34206838119ba032c013875f87ba048663c873c804f10341be8385108e002400b82cd0702337406580cf03560d5411381e110f223b420287c3089e009c0da82591e663a846d840278d8a002400881dd229623bc0379219010e320463d802721fe041c3c3875f024121e6366895890ef234c36688d6908f21ec3668880881b233420682cd0012005c42381df03ba335466b822919b1103620682d4908f032c46082d4859b211c46d80b5112a21dc43c88c5079e0b3244bc011002e03b243bc895112e07048fa88771296343406d88e6929722541c082d0916716942d58c5e912f225446d80b1016a028c0088017112e03b445d91591e6e15bc2cf873d076a229c0518b931d5e24644ac893f11ce252c1f184f70b02343a44bc3a707ea) (q (ReplayFast.packedGroup 6 0x1840c0468389ea4b9a05dc76d1cb202ea254c7ff10a102ee0c583c90b1239ec0d9907d020e008c05d41fd83fa409c4794419858a1a0a0c5c4a90832062c254858310bd22f62cc84ce86271b1418948a984de22b2443c3bb02b216a46e0487382320dc4745486b87e216c44968ffa8ed3186c39ec73d0c89031605f80c500391cf62fd85f911ad101e20383a7217104f642485b10a2e04ac09e873d219e05d400e84451a4d1cf62d885170b2e073449b8f9502e9105e2cb8e60882b40f42dd418b831625344548769082e1cf44ad841507ba246c203888706ee21ac4394415925e22f443989291282037420a492f8b623fec1f88b93109224b617981ce91f7167428b86dd027e14ca39ec769128d105620a8741100a16fa20bc9470952105c45e85b10e7a248448d473d8e7a2d2447d473d8b020dac39e44198b46250220bc5a50831105620a8417120b168c26f47698ed222a247ac7d920b51da63b4895b0952168420c47f187ee22ac0e54769a0da221c4548769029e12a42d08419117a05440a2895b120a1fc478644198832105c2c08fcc8fe30f743f88890912b160444a8b4a90d724a494e485f8832105c7e647f180be10546ca4769895222a420a84190b4215143f788030b7616fc2c0886b0b42105420c85450fde200c2df87f10ed22d244248113032624a447a84f510bd23d61b888f49253142c27b893890d721ac27b893c924b22247c24921879e0fc44a5491387e224c478f490f84120ca2254c18b1299104e24c84d6831725540c589210c6a104c20a84a89217163408685c6908f39643b68e7b108e39ca474c5ad1ec91fa6446801d086e14c23d5c4470892172c00184388c0315643138f5e8a870f6476980bd0376030c4ac44e18dea36c2254cd8d1b52206c6ca43df80660164043439d8cbe1b1446b418b92aa21cc4a0890b0316150c254860109ce105420b88a9008e0f7c1fa83f7120a23a41af80df0d2a13843f487c90f560e7478346018a86242c28686008953242c28689330a86256c1de85850951216e21990c88c03216c300893290cb096412b848a90bb1bd448e479b8eda4602254c413082e140c33384a920f91dfe2158c7b0d8a1dfc96a865f25ea3bb22a1c91b0e3e1e6c43585430826105c48584e70a1a2194497885c8a87150c48d479b8f36242e0c588438b5e1a220c5c18b1179150e0c5854311791e6e0c584e70a1a1e6c48d89330826105c45e85430b0e02cc25587e10eea487c4ad4543927e22a20c5c18b0a861e6e38f891a8c03104c20b91bf0b0e24a22a1c9411ab20f9420a841712aa21cc06e914d09f23b820c5c18b12b506d606e888e831735642a184190f36062c2c88eaf014625544a086011266161427581b48317062c454479b8a86070448d8843192616143cd484387ca1de43e081c71086063420984151b2a242c6c64843877a43620c5c419082e16241e487ad0f321dac3df88430ef239ec81f87131b36044c362890f124a053c0c590d9259a244a492c1c707ca246a487c11311f64c2c482490b88e2323244ec5851133199c5fb460197e23d5c2bb850d169210ac8a886011101216e42d8899125a13e442e489989da13ac432485b924a24e4281885e8adb0eec7b9454392b6150c443856d0f770fec391456d8832105420b8d591ac6139c286856d121e242c42d85851a7915b6803856d0b12161444c456d8832105c2b687bb0eea1d046b8892510be487c44e4d71882a105c26f80dd10e5358e7ae89469ab316ac4a04d3d81ba40543dd4d358cce438a497c667125d1fb6362924a8f37104c20a8d951b1a11b42388d9d191a1e6c215885c8f3703e407b8cdd1f1a344a2a1c8870b52106420a84171a6a256c3cc87ed0a8a150c0a2841708321e6c426856d0eea1e643e08d3d077a0f948f086ff080134f66ac8d3d1235356620984151b2a363473d84710226068269ac95b0b0a34d269ed007115134d6209893308563632693c5b12099342e036836d032d33861e58f0e99af335c06f80db1619335e5ea80dd15d1335636b84d683a722ac0e94cd18d8a1c2a662c5bf214e43125a7d2610dba45b2189c2e106252c8e5a78b230cd62d7a65dc0dd2156071264ac7e503b9324e20b84190f3132061e490fa98f7164c8a38e73022621348fd8e8698f319cc26b4a2786be0d941ad8a26983b0ef474a91e0981716bc45681ce980f20a43cb87570c6e01b4862837920a209e41204b3587ba44624aec01d028602f493949438076080a3b9c26905850eb61d6877283af01440eb8f1085e70bcc4a1494f85e6253a311c2f30c4525661798cd080170bcc005494b85e6325249fc2f31815237617988dc916b0bcc45a48ad85e622b20b0c2f302c122ae17988aa91230bcc448417585e605d2446c2f311191b6e17986da91130bcc444474d85e61d322f3c2f30bcd135e17984d6803b0bcc00e49318ade073a48ec6eb1b61245633489149233366c7288e30922f15fc32e491589ea160472e491189ee343a486c5810bc524262d5890381ba49d247cc50b25cd1cf6834840485e70bcc391840f08161cf247bc3f7241523ce7eb90f491df166438e46398c7201c423548c383ee230a1a1c343067a0eca476c0631d89239e083804b0e55238e97d81ce91c30b9c84448df8aee15d477691db168106d633381b491b7143490e48d986e2) (ReplayFast.packedGroup 6 0x35ac18f8b3e872700945a487b321961b2c2b683d110e208142ce8eaf017e3c7c4448f2107e224fc28984c30982235c3698e2b11561fc485b805500c601840858487114218fc1c992f916c115b636587b30b3a00941f88eaf127e0f444f08b3522c6144478b80970d860d0c1d98ce1065e15b416482c31ea606dc34592f916ba2d7c5918c4912911b2e012893f13c22fc428882c70adb2fbc63440178436005a012cc69185e27844ad8025156e0eec6de427b81624752122c5ab1b2100964ad8c2f13c215b439387b3156e00945d480b10776316413d84f907ee091452790431aea2b9406a8e930805091613d80b107760ddc4838405180a1f043e286dd24c21db43cf87571052301c32f81ad146209fc0808b610d5e044c12f81e501aa1a2c1228314804b3a9436e86c50cfe16bc62c8c050d96293c012904317ba0fdc134920b039e056c7fc46cb86d610143e1844f0776046448391eb01461b2c61d49598a1a10ac241427b81620eec4ac8bdd24661a6c3e0865f0eda49840d6827b18091b2e2158f488adb31a4617872713c2256c62586cb0ada2adc6e48a4e8d971b2c55b495b985e278439387b31c5620d44ad8c6c9c57214c3508dac98db316458a925d23a920d61fb80468adb2adc4ad8b150ada31622ecc73b13c10aae1dd85d884f71e7c1db83e304c209ec636402587c60dac20287c510521d5c3e08e8f0f7e1e9c1db84f901be1a5471991e70d5e040c15586370c6a009483a474981860072318c6310d321d2441a4d018afe312a397c0410e5d1c1631b90511a021c126c8c3b9226d315e27c8c569a7b02d433582809553160c2bf8aa89a1701b41b6819498d70dc403686371a16090417b870a93bb19ec33a84d68ccb18cc33286b28def168c06f86bf8d2a27721a2c3450d7e1bda097c3f704d20f6409788e30fe222ac0b0922103a1238e0ad812311c5300e8e88104974f18dc8de4aff878206ca3d9cc6b1a7a1c8c3d98e2b1c7e2bfc4f082c9081e10447288ba71b22300a728c1391ca12e9e6c89197174d39862e78fb69ca716342e1857a9ca306a492882e105c6068c0d48e4780aa061271fc723058e1eca69ecc690e421c8c71587b31a7a16bc7ab82c71c8e27826ccc65f236534f64f08d991c7e31a23d9c7b31a7936468928ba88f671c846c88e2b13c216bc3d98c691eae391e5d48c3b0f5e18d433485091cb51ece57f87210e46364471783f1079a391c82185af0b1a456404e809b0f6615ea723c2cb0b5e3d5c71783f1071239c491e91a69b2331a44f08d911c7f1c8c71583c913c20b2c625926516c138ae55b8aff200e1c8a6e4d04315ca41546254dbd98b23a0458a4b17879216243338b1720f936e61af8f0698f7140c63d4db58fbe178a097c3d9025d366662c8ba92052312a6c8cba91896422c5ee4d85818a3ac26b9c509237135c62cd8eb124923c7c05f812302c21fc26b3c73704cd354631b836f0e15341e6b3902f1afd311e32f91c498071b34601428d850a0a341d947458b4a1d143534bfb8a16311a5f7cc4317a31a844298da296130d946a84aff95fe31aa492c0a3124911ae211846a95ff1eec0ea4ae587c2306a4adc3e51629150e2c8854291cf01bc8f4418b8316239a410c18b10411cbe0c5872e8d93062c364411d83160472399c18b0e6500060c580008e73062c39c472b83161caa407c18b101d20360c5880c8e6f062c39b46cba45246fa127c2e1049d0756527895b185e2adc36581d4928f18d438446cb98d22784892894683ab36144f08ab703aa1b2c0778d7110a61a845e88ae516262bfc58480df1ae520be0378d068d9727842d783f11c5e17d406a9159000a026c8aa86a110a633843658f4b1a7604645fd84f91eae20bc5f74d8593c22adc6348a43189535ce284882e9ae314343bf482f80de18d44174d599c7e44124adc95b185e07546ac89e1162a31a48088bf101462ea462c91d5081a0e8493387549ac711e42974d599a7a27846258c592052251a69ec9e1162a03bc350885317a3346406d80dd17a1324e24086271f5131ee06d81010ea61d5472787d9207245f24adc95b03a929061ea893092b724fc61741d598ce293c0ea88f3189227824acc3e317b907560ea8c2e92ab22ac927473b8e762ada0eac1d518cd17c62f88db0928b168c5204915878e24520eac1d518d627841638c59175231a42d188f883db3ac40f68f21017e22b43f8473b98b242cc5d44731891a028c8e246cb8bda300a2e4c48d09c508f605181130d8a197c95091c483ab31ac4f08a4f03aa256c5d48bf116921cc20eac18b12b22ea44a28bdd156e31a428585bf12aa2004402876d1cb21e5c41491051cf639cc87186930146044c36286cb0d8e197c33092cb2616172411e873b03a9312627b8c5896af142c2808c488e6331a46028c4b0786214c3984955956e301498b895492b731a447c85a318b1256655b912518d108f65b08c1b06c20824036823c92ab243462c494d8a1623ca2efc5971c8d084610885de929710446ad4947858e2ea24a0c2e124ad24f61708b569273421410e80611e2d24de00c92a5002524ce1fb8d75039e056c45549318b22403c0dd8035125b0fd460580951e6d24a62d5869501c635e476f89dc864b0c9433580b9223e0e848ca8a30912f0f4c0f782e1112d246e93d884c91e70ddc94e485f821e))) (q (q (ReplayFast.packedGroup 6 0xfc7fb90c88fa7277c6bc898c8a5316d4390800925761f4c7b68ffb0bf63a942f242258b6a1c842ca851700123a644c992bb082229642948f971cca3fec112808511c215dc2f28f2922a114a600485b523e24be429482911916498447f8943249928f64708a3c94b3192c04691f0947b399404245e5936627ac4ef898d12522762220c7932009087679d90c882bf185c2204009a5760b1c95d821d223a3b0c2f28e990b6a1c84004911d01de144451e8ea50822057c0d381a308ea01ec7fb855d1f92083a0afc51102d605a40af8ebf149201fc29446c3a49a04dc09386c3001a29223a8c0df158d1d3644681a8843b17947618e99257616d4208840b14b208940778f970b62484c861821d0a521c82112c511081610447fd8ab90d421c843888bcd0ea208943a680571f9215723a6cea50aba18a47c1874c844b1d4433f8dc9044a031c21791b31efe39225e6c5111d4a14a423f8bcd041e000c02a921b1fcd2ae620887211d7e144433f852908f611d423f920d041e0a3c8d98ab91c9114a628885991d4a19fc97c91f1051e14a47448f831f0129662f285b50a224aec2058e9914b203bc2d89159013a49025e6c47f24da083a51ec5991d4a19fc23984791f0646d47c0855d09a2057c60048bd8a2e4c1a2f2ce99257616d45e680ef0b620fc488e8f9722b2464c861809d210a10442f28c8b25f228f414888bd0e4117962f28d9c97fb110c30d855c979b4aec5e68bfd18291a962b786a497fb142c27b92bb1ff63b0c2088cd712b634341bc836f148a36f45fe4c159a223fec2ad4bcd9d324aec52ccffb00132f3452c8bf100112f362f28e80801315fc0048ac4947b14042858a3d179a466460a4d6b9ad649ac6bd4ecb813a4272326c5cf0c9929662c1800914b13b0e2da85131626367274cc2cb257539a628b8e6511c2021a732c033005e14c2470c05500b2413228ec51d1cc905c60b888e09ccb1bb41744d6f9ec638ec6b7455b8ab6036c732455b9622037c57642eb876639a4175855a9adf43540bd4d61835208a62968486841f083c114823123f908a66b082291add3a566cf8d7b046235aa749c18319193a2e6be8c8d045e35b2743c5cb1f89322e6bd8c8b045e35aa740cacf0e8a2cca736ce3b22b527ee51180db01be27ea734d18f0765399606e8bd8979b142c2808bcc850b0f341428ffc9ca31f9490f49cf8b2a273a632c4f718c938fe2408033091138ae2b8912a9b9305e40b88a489b7b04e49264d9187c20f8c4d34d71825a2d02683c5170aae018c7b24d0187c22bda647c309224131b630e855c98cf168c24784e909bd31962858c2a98af044c9264c49a4964bdc9264c1ba11a3acc4864c058b02160c5504c01818e2922300c1650b6218047ac48f784d223da41dc03310752fee1f1923897df2fbc5fd8455191d2fee6cb846319112fbe6c48d8f08ba321a524ca49018200725f5cd1301e633725f3c3e524712f461c88a251af92e9e02d8ed4945f0f640dd4a27813a127a512ca25144e28ba512ca2714492e960bc8171003928961bb836b144928be517837117cd2d7e2b88fe48cfb0b841a946778cfa19dc26b474d8e9a121a524ca490039080e101803f090d132e289852b09952d7661680df17912d5e65885be967f110c31f8480964721d49054175817a05d2572cae514660d5c5164b138a0e13dc61c495b89ee256a0e9c3f703a52b961ae836917d52b2628584f718c12aa62df90a70209293e21a92d0949321d448f4175818605d2518c02f0f0d28a6136829c9437005428f9022920f05a44834749817a1d220fcc3b703f216f2504c2e72415256e2808c44875f127c2ee85d50de507461d7921310e905be2d883f703a2073c0b788aa929716042d186950b6e4b14751490782be007247fc9d90d9713a44ef46c3803a253c84845d9888a15622b6c695148d130e02f801c87271ecc012871f0513319c144831f0bb10a2601282c70f66009438f831f13c2319c144839307060b2c6348b610a1618dc4428c0506de35ec6bf887d0352069c4a1816721b64be21c9cc6917ba104460d82cb16c20d8c10486371a0d0a2638f83d109860a242b68ab685130a248e18392851344d4144926089872adc6348bdd0a16306c52785bf100a1e5c26186c30ada0e1c5b046c386ca01b45d344c3949e306c1b28d7c8727319c95584c315522c541c985bc8adb31a42858c052632293a18fc025200e15b43d98849004a278438f831f0d8629245ae8ba506f204a480b86cb18011b0e4f08c49004a1ecc4f088490b3a3abc18f856d1692405c3618a291412284c444c36f0d97079c4a546c3814633145b0431f804a0b2401287b30e3e167475780a3063e27846338b1517ba31a428588928adb1b0c3d9802517e21674757831f13c21c7c26182c70ada319a361c2cb004915b60518b610ada03243618893198a286a2b6d2ab0ada2c5440288930eae431450d46c393fa2c4c56e8ac90b7e301c402456d9a0216f2261cbfb16ae31921c9c7ff1c9e1a9c5ee431f8f66167401283f121963abc1e886cb063e238c1c98d71017e03140b0904f059d0e4e01289e1127e130c110431f804a2d243d990cb0d9615b41e88871040a167475780bf1e3e222479089e1127e130c1c9831e8987312462b8c64863f10446bd8bd111561fc416490b700aa018437a88ff25f2) (ReplayFast.packedGroup 6 0x3ca455e8c6b15293ca6059810494f315fc049897d13c24444400876d1cb2447c4d289eb1a6a27b404989e112fa4444400876d207e26f44f588ff100a20a4165899317ea4142210c197032a044c0a2891287470544375854684fb0efc1b681e7084209f405183a314f121164228f1e9e2b217460c4f1390ba2bda788c6f51e1f24746084f078dd62bda764cd4d1d6705440a78af69d330fac6914cf787c2305a563c3e5160d024e67b809312b62b1a687c06d16ad33de0f480931851254e4a989d899e31f9471e4ced9cb24bb2672c50b216107a604981e9147d338e0368361032907a604989d912b607a40048c530b7e20145ce8c0705922d52669c8771d664bb258dc1130dba4c2a4a9cb9d21663112115c22b0b7d06be0f389928127024c0d781e912a605bc58d896f216640a44fb90cb14ad2c6e0d78a4692a7002450b492fa53638f20d7c95b11e6256c049857f14d606bc4978b1b19a602d4619866b19c6254c2de4ce390021f648638c2c99a724bc4e54b1b925e00245c841af801216d40688b1b035e02d476441af94d600242bf8e9515064c642df8b8310021db40d781130a2e16545ebc6dd0a652c6e0048e9894d716d4390496d81aa42a24a9c5a31859246e32a86848d2f0ef44eb40938d2e024c500481f9aca291a34bc5a5012615fc004896d0b7a200452a896f142e1f6433580b5228a291a309c5011a8908b656f866d1635024e049891b0459024e004857f10021f640498bd715c62c7405a866b228a2c42049c5b50e4e2f5c004809303d1052e401873f100a20a4828863706f2197c53540938a0215fc14f8093100a1d5c40087d9029602d4856866b228a0b245ad414b900a1d5c5d180dd01d20b2459540938a021694402875710021f643ff87e31c9e15fc63089531762123c8a680dd1fb6319c05a83a1038a03f430984af0126052c0a3806b0d2e207c3994bd78b6a1c9c4ad81e9100a20a400489eb134a19ac8288b6f8592264a5a5c3f31e1d2a064b880b912fd08b611685be94f344c43c34a6b99a2235a20fc41f06da3d324b1c66b15c524864149050923716942bf85ba922b40fc88f8b828f7b1a5448a44ffa04a2d2a274c4ff09d21e8c8384617a46a0072274c57f0fbe1ef483c422d89d22c42014ccf119a6338c6728cf719da185c22a822d00511c3e3368c728d97168c5d144179252291a0f4c1e9179e07a44ec896303d2105c2c087030d96311458383eb20591c0e2c18aac8def142c48d92ec8d9724bc62a441792c607a420b8b070b6224840f489d9001231145ce81e11559105e0f483eb1a1e31120f4c1e90a021b2a0f4c1e90dee105c38180b50ad22f8433585bf10021f648638bd68ad315fc2b44703882e1bdc0f48f131361105e37b800903d226545ba8b771486199c53b85bf10023964846870f16de1b1409f84168def258c0f48f110dee02d42bf87452152035406f8ffb1e0d1bde78880090d0e2ecc3818f0d0b7e1ffc3f1857f0e8a2b7c37b8ada8e0716fc40088050eda396453c8829243e2a0433386b30e1e41443818a6b070e37ba788cf1113da3c4e48d906e9e2300244d24a799cb21db490f908d14f1375e05a8dd69e1b16c44904f07a1162c3a770cb1f16962bd2600cc01093d07ee36f814103f53b7e333866b15c13b3654d911f17153b0e096814100393afe1b8931483d3256c0f44e9992fa4c044d24e9593aa25f405c89a483d316d428881e901de0bbe4c28d1083d316d44b18511001224bc06886a105de07a45f142ef85de368c66d8e95016a2ec2177c97d134a0bbc4f541e997b22a3c0f48b789d2b1a5455a82ef1745300632d83b290b7165442d496d89fe14044b64b4f89d630024c2c55b1309221e1f4888696270f5c5a746398a1218e2282cb130a0921ce1e088728d07168c34141d58e1a07520ebc61703ad33861f68ce098170fd460548db8856236a680c3e51a013a06004839287bf11c41ef48af80a63eaa1abc3f3115d070e1ab81c28c7b0ee431e4dc187ca370243cc36510f139261f183e515d9343e5e780e32145258e687896292b7256c47f4963988a258c27b88fe8963160c1dd84b09a1f258c28088fe8fab1ce43ea49639c92258c6874e4992c62f22712c5a31621258e4b188f31c49258e4b1857f1851258e7248963213e16f43ff8e4f1af230b2724c96315f93896712857f147d389651a896314024a040718a469b9316948558d9a84db09ac136849e9b7b0c5c32f91228ad33514837866d0ad240826c8c3772585343e4798a22982b0f8c9194c018d2a30024b1d0c312c5300633586ae979b2ec43338bb29573314c9768c5492c7002455c88ff139636445e685a312c615fc4ec49639a1e16f41dc880b225a258a5e6c8f312d12ae64ad800915722d745c8927d18512ae655c857f158f23cc51f4ab9a56a2ae42d185e31a1e202c1dc87c9142e38c45c54ab991e6291a139c49d04e5296645a8786806f081401d80370f0d28c60168a308a6f1b7429b4009a5760b1c00449859366263407189de8fa718742ab46c39c9e17963e989b2844b1bf47124009a576089488e8e99001203bc4c989850bca1044361498581de16d432585050a2634446cf863b130914a62088e94844b002474c8225132616d439085170b2a14a47328fa48a5316d439085952576104474c83cd0a523d4414892610e3a)) (q (ReplayFast.packedGroup 6 0x47fc5ef44b189621d82348c4990bcd1a3e36e924a8d1b21442f344e589e213922f8c6f50be230822cec6d9149d0d4e94481c6859b0ddc16642c187660b041a9403787ba167483980368243161c0904665803a223442d44d98c6e414426c86ac8557161c1554125824a04d400e46638c6e1c2c328c6b109231a4434686c884cb1244347866304ca1942318c35f110d07660ec81db0f7118461e3912e83ef07dc00e45438b1614ca14cc3c9053105d60ba8a0e8a7304fc51644ad875609bc8b14417a4de4b7a18bc7bf1c9e46ec52340a98152294a131c2e1062d02a6404871f015104163508d18815320240548a55146a28fc50b810504c60c944f88c150f8a20a45a789f284c704143358b9301461a6c5114105946a105c51f8835053e285c500896f0cd60ee44a883e50a0602d43e087c523aa1e7c3ec8757105234f42568101020a1acc82886af04c603643184417947e285c19289f682eb01c451b40a994aa28fc0548809146a29e41ed8a2312de140c20b8a01126228cc769835f01463ecc06a8e4102ea217418f40a994aa28fc40482c50a7228d42a1858f053e0f6c13b8883140225bc5078969235e18dc1f285030f7e1f043e287c31c9e20a439f91bb20a21ac433287050cc6184434c881d1046203c37386b514663a0c51683b7074a1cd406b80a91f6514e6404858f0a723c7451a89f7140225bc1f290548a73259c2c7853908fe2aa4162909904d20f6c5078a591d1514e64b385c30b1e0b1413483db14b22c4c1ed871d141e09a452c8ab90a723a0c31b88211afd14e61ed826914b2283c5a584750a7247c25a5c3db04d2121c8cd829d00623f9c181920b05764802310c621163736c47508dae96271c643fd4ab987b61c741ed843324c2148c7f38eff22412aa61ed867b0bf61c724b3c96714f3288c51a89f723a625ba4b3c2c50c96259c51b86350a1e367a52cc39716960e524b3c4fb0a06259a504c26907e628222b6c56d144520f631b883c92d30dd4507485189161874241482186de3d32404ca53147e202452b8821142e25bc8148a46904328fc52a8851104224fc50048219042295a428c2c714ae199c2c288512022028c5118c7b12dd21464fb8a4312ca24a44b4482192de290c4fb4107820e2082404c85114a628d451f8a5514ae0ef483e884f0f9235a4511889d07ca28042a1896f1012285a428ca3f13ee295452b8a4312dd1dbe52c903e8caf1dbc81f44b18ac639da1b9ca790ac64b3a1aec3b923110a2e27b8cba80d301a40498c4b0b420a2c614865706e6305c67b815106ba12c455683dd0b3a06ec202811322f10dce034809318960a2c32b8373155a1be4034828b1852314c5fc8369083627621b9c0690126312c14586571852160c88883bb1002202c3b687c9036240fc1b9811317f22d54127c3d70dba093a32bcc290b4231544288801101639643e48ab91ad20dcc5ce8bcf058a2d52145c09300d20a2c60b885d18950a2e0348c530b6a29ac1458aad12b614442df814b16aa2d241c08bf906e235ea145c069012629ac32b8b0707a20fb46258583222220043b6903f17f20dec170828b2269195e6258657155a314c4ec850b0b7e1ffc0a58e4f16aa44ec1648bce8caf160c8888d2310020e643b6903f03622c6c5fc428ba4c21b7432b831105163b7215fc595057d29e61f486eb011d27064e080b1170d1dbe08c83710edd296608c876e86530d74194499b915a074a4b6c3e30639030e00280030186296248ac37b1f95234e0498392915301b490a48a58732131237cc2e1027e452437c837d16251f461bc8d7c8e5709bc5a545b9858a2b3a274c8a9226901a603492ba892702d433586b304fe3e9c08244219336447c4bc406980d2088628085b5044105260a7819480d327ac21089a50cd623fc0498069063e16842bf85b710021f646a289ed1726028c0a4442180d22d240498069063e124c280857f0b4216ec21084e90b721bd46d886eb1e7916e628085b91726432c05180bd115a25b478b45b9863e15fc2d085bb0a02108416582c70e5513a62bf85a10b7614042dc84219006113c4008e5900da13a40a58379032a10840a78b1c8f071bac5a1472b96663a64567460d82a2338a2dcc2cb167a22545b644e980da0de42108195029e3b82249c57f012601a418f85a10b7627ac27489ed0596264c1bc849289d322545a489bc8927200c5c980a30e7e20043ec86370e161b1446b865f0293431c4ef4069812629e42dc8e950a0215fc27482ed11a62af455b88a51506168495c866b198a2aa44a487ff1002201403580690fd61e7c3ec882904fe451425784ad0cca1acc0f58491092618343c187d1101a1cac87586e50292152a469c50126022ea45d8911114861ffc4008bb30f6a1db436e84c524460e641cd81130bb64c2c76644e98a0216d448a8abd152a2a0c1df866b198a13a446982c9151d24562bf92ff122916e62bf8a791d0214042d085b91006113c402875710021db43ff87b518d63ca47a982cb14e93d4e26283990736176c79ec2cb16853ca60368379032a05447948a9a98d729ac2bf8a791d0214042d085b910061cfc22788010eda024c6358f3d059629d458d92229e7b01b491883790226065498581450d8a47bc00c4c6b8afe3a0428085a10b72200c39f844f100a1e5c3ab85b518d60b2c4694c6b80da) (ReplayFast.packedGroup 6 0x8467408a0b00122a144d68211176d15ae74082d089c7139400d8aed17ca41dc2d28a8f0b0616ec3ff8e4f09c63a045058885178913965da801b25762d3c35885b70796139474085a10ad617ac4b28a1f13e2288428591111f1e1ffc40086c51c9e1db45058e7b1432044c98245eb8ad616dc35884e500123a041e5814f0bd60b841bd82cb0c1a21dc34989b08c1b2004401844f0c1a412c4ba88a914d918364d888a9166117ae1b9814f0b42269c1458bbc8ad716dc35884e5001227e4306898089cb0f2c2f585a50d0613942c08877259e200433882e106f6412c2b5897489cb13944d846b18b6e44a42f585a513662de45f188f917c91a0e4b28a1f142223e45104373829e0dca338cbc316e2334c5e045eb95d6260457486f715a116de5768b492386138e2d284e2892b261485141f393522dcc5e39127150d006e53c801b092a2ed45e483f1223a0e240f982cb0b6d07ce88e81f3059d16de49e8bdc83e72f741e582e1226a42f434181f323ae16da24ac01b176a125400d85ea8ad715ac54645eb969e288c2f5867117e226cc306c6931006113c4008e810796470c1658a8f0c1a0b841bd904b17c918365e2860d166519c64d985eb169219c4349c5bf0a162a2c8888bda8ce320043b68a8f217e2de22f5c9b3001217ac5f18ccf16f117ae1e584dd151d15ae54586f714ed13965f08b77199e2a32271ca8f136642d45bc449580360b7653c8bc8840f175c4ff401b8036081c4de40778b06168428585bd100a20a434987570ffe1f8c3ef80df0d2a1afc10687d91d461ac435784e309ca0294057804100ee1cbc2f5856b092a1d2c40c880f0ce21b1c37282dd0d71081e417801b14f22fb416582071d022a546068b3d0b06142c31b92b9100a20a4358869517fd081e1038ed1105d20362c1880c847b02cc0588b7a840f006c41789bd12723a042d085b5181a28b428580690b7e1ffc3f1823d0cfe081c5ff423d945a16fc400876d00d22a542d085b5181e3e3c6408e7b047a441249cca2d17e201a2417c01b105e26f46068b83199e2a52417c01b137a006c49c8b9317fe028c4174939803624e44cb89bb13721ef44db4939803630345c186f7181d24d65cd92de90230e2c487480d8a1620423eec36320ad1e6e2c0850b190216f432f88010f3646ca3d3d10521c6028c6cc473189ee037c27145b781360072103c0df105e1a5439884e28037006c53c85b5040e4aec88e83930f4e1c844f589df0b42160c27a86950b6e20144148bf50d5d1ea637589c48f4f0e242da8721121e44741c985a10d4242d45d88b95174508262d090b5194d081e3d3911d07120e4c2d0880d12fa082455e82cb15062ad427b80df0d2a0aa43d4820685531f7c3ee8e4d0b6d081e7a282a907ce081c8998a9a84130e2488e83f1127a24e453a86f515360d8c1048dd2921f1b74930829123b120361f88e790ade42023d3d10b1545006e00d87a68fb313dc06f8cb10bc51e9e3ec92bb14d62d24034897d157a142c2df880510521ffc3d383d7156a1a8406f86951a1e2d5c15489490d6229d403382070cbe18bc1c382cb101a097480088ee90d71a54616482f89ee037c85447d9969227da0f4c4dd03d11a0e1f8837b250e42da26ec59b1e3e21ac0de43619cb21db41e491051cf61c5405181130cbe24d20f0c6eb1849006e53c8cbb06c20784034896f00d2160c2f18a3f100202cc3ec801a83c30d840f089eb0d2a13d426e89ea8a7b0b2c4d244dd97ea25220f0c36103c213dc36e92611d4a197c5d8869512910d861b0806912de01a42c185e3147e394460a4361905e168c2c185b512de27b44f589cb07921a0c34a84f51c7a43ec4d287ff1002197c74087e30f6a1db472c91051cf61c4c05181130d8a4714965930b091a264c4e28fcd09ba0d840a8853d121d20be27b81e1105e285c51a8a5714aa0b2c4a58a0e905f16d42c185e31006113c4028757100239643b687ff0fc6037c27b81e10b4620bc7408ce30d2a42a427189490146311e2468c46905f160c5d98bb10792356473d87150e2620bc05181130cbe1b145cb842b24b532ee65d8069148d32ee4ef8c610a1633dc63191c319762e8a67bc9df0a160f248928ba31d02168488890fb1f1e2004402865f0d8a1db43eb91051cf6028c089925b2596108c2158b5b0c7230e2671ca55186627ac5d88c730792441473d87130e2a028c08986c50cbe4c2c9658c230c1a2daa667c50b19774bfc85f4bdd8dea36c45e286eb17b931ae2cc8c6a994f2ea43758b8a9897312c3758c1698f7168c55a4c6b8dba498428b832b1d7125162d08944982b01a452b4b8798c61a54639491f84d6247a5a7c06914452d2e4e78024962701a44b74ab989ee2ad253cc3fb2575296655f890d1569293e27b85be8fd3164c3f4434d82ba0d324f9c589259125a632f8ef492cf081c82f485d81c2012c05d483d87523caa119c3a9022108be119822f046208ec653422f9bbe08bc667483384b20e5a119cdf7195e08cc6e84823a566330a410c03d08712076031817c901b37c46a0818f1995202600181428f2309b42bd47358a82064a38ec6f51d6a189c6934705a35e0dd441e46e7a31635e2368c80d10661b4236cc2e7024e414a258c119032612c43b746c98f221b4235ad2f11f791ab61bd82e12516191484c861b00251a6e1e290828d33))))) (q (q (q (ReplayFast.packedGroup 6 0x1db41b083cb07124944170842110d2268c4bd89c30dee06c41f480ab016e0a0c85181530316047a210c2ed011e04e41e5838924a20b8496085a50b76200472c81870a0e4b044b9899910aa0fa432e4361a58216942dd88011cb21db4176808f030e25e44e48859084239cc32e86c507d20d841bf89be88d7023c960898b12e225fc4c190310712261c2358801255216ea235ce5906c21b143af42099692023c09c868f062a044423583cb0712494417087d90b4a082442f90b515320fa48168ab290bf2e241f4902d174108262d2808f02720e242c085bb100239641048507a55e1b148c342098b4a16042dd8801011e04e41e5838924a20b8410483e9050605140d142099cb21db453d91051ce6141c10447d982221a4c0888315011e04e4347846b07121c548c386c5232e29a238ac11115c5141e362836088d7023c09c8067180a217c2d287d90b7620044028e590fae21dc1e38613216a4abc38a8a9f14e21b1432f914b1d222a7492d863b0a0e11aa43bc5a50b76200472c876d05da023c0c388d514fa197490f8e7307d22e343628a9706fe0d8242fcad514be427c85a482f824a49423eccaa1216a2e3a3afce73255e296a347c3fb0d1d1c966eb8c9715b11a3e2da87248bd714042b443159f7639c4047421b85322002092c2e106421cac09241338b4a3892088c08f22160fdc04785eb05c2058c099837f06423cc410d90b91cde42f42ba80e5024a067c08887f100623dbc18a45eb8bd60fdc04790b901860092210c421138d17ae04783891282023c2da85eb20ee1c822f5c08f223a030c1c9420981662702061c6f51b621bac54d82091389023e06182ed011e13962da82c70e4d0afe400876d14d226348508ae281871a3c15f8069018613942d08a390fb11396034809309ca28ec2f58a13149a16943af42bfa5761a3c176808f059220bc170837b057d20be46980690c11206628d8d70901f3c2c934468f8b6a1c8439382ed011e0b240618411057e0b84347839302fe203a347c5b50e421b74176808f0e4e0b2434785130a0a192c70e480f9d921822406cac90fcb09d44f547d980d2285c0348a3f1a8a3052397c45b1c211ca66668c7f0a8232f235fc8af24b11ad60188c9e8c1314ec37a8f251b6114de6aa85411c1914a602b808483630f142c181b0886f18fc32084d683f743a40fd8cd4818716d439380c305da0b2404740c38b6a182429d82ed011e0fdc29b80e501ce0ac421b83d5116a22dc89a800712261ca406182d4886f14dc176808f056e10dc2da851100d228e406a872708220b1c35f85291ad609546454537886e01a4304853b05da023c2da87270e420f2c20882c71e2e256c2888b4924c20afc94980d10d6a0b8442f91f718ea14a44b044378b6a1c9c2da82ed011e0fdc1e587d90e5e039407382b1117e073c2ba856f0e42050421b85368d7f1afc4f747d98c1214ec176808f07ee1cbc07280e705620f2c45f8ce1000d1cbe176808f05921cba3a2ce090a82354a397c4111e2e0bb404782c70b6a1cbc17082bf0e411cbe176808f058e0f2c9498b490c1214ec0c087770e5e48942bb8eed0a0a3672397c6090a760bb404782c707964a4c0c0806116921ddc00391f707ee16d427392250aee1c848e282bf0cbe41fc1d892f905861a2c4a48b6a8def441495689a28c13234c1c985b50e4216c4176808f0c123fec07280e71d8631aa35fca0d12c22034501460985da023c012809302de13d628b925e86e709d44f58abd176242cc63042758a1613d44ef408f811e1a0c108801b140209d4727913b12dd0c464fd895e84eb1ffc52285be811f1a0c95d821100360f2c29d827507d6053c74c8563011e1b8c18883ed05c20dec35f801900260d44187828d04861822188c27516923a642c18373153509d603485b504ea470c39042758dee01a429d85b50e420dec17085930796498436e88c70ce64c2c188824326063cbc006827519c11bde29d817f15ee05441b284111a8d1b961bb8d7c8d8f123483146bf82260fac2d0853b1d32053c2b18a07011e0d543718feb254a3bba341c3930b6a1c844e786830422006c53580930b6a03bc34785050a263444071c0e301b6277a35ccb1d15c61ef458846b196221a5458e469393161ac4570468380361a0c34946b194ce42cc587469380122b8c4c68e251cc642c4534468391f629aa338cb1f15c640c4534465d8792169485182830b761f9408346398a021d12306c5810b06299a2f5c0691495139603489fc89c7142c3a244a99af213d48554211976a07ce00d84e509c607cc57682110272401c740858125721ffc7278a0b100a1f5c4008e590eda0e241e584a90792412c0d990e31ce60b2c17080a30cbe1b145968bc1134e290c5dd916b24b62ee42dbc4230c7112a6740858125721ffc7278a0b100239644ba8a85208a1b143898399205a2a22108c01b09ca138c0f98aed0b4a0e241e58581030e401c1088b7514ee23444ca83c90a1616f43ff88011c9e1db482582e116e20fa432e81070391084610885810b7642d44008ced135d084654588f912e907ce00d8aed03e6138c1de85a507ca12a47278e370392160427281870b7620043b68e8d020e442c54741f3803613942718aed0b4a1c342c085bb0ffe2004727876d1cb2442c5438e730d8a07cc1e990450421041e02581070361) (q (ReplayFast.packedGroup 6 0x3a3c3ff8e4f06e2169406e902d0d7210340e2839f031201ac02280a7028e0be417e873904f212444a446d99d0202aa277c58109dd1b3e34a820d08761abc051848d0cbe46cc2bd46cba38a172634a85c888d301bc90c863508d2251a363d13b0a1642aa0a9c58102a5086e10d83ac8d7313dc06e81028d6331145638d65160d1ab692191bb18211a4e09d8ab68b2f165c93b468f81ba1a0e080900b038919ce02a817c8ce30f047b941b99e9e405c0dc46658dd63042224c449201a017c0e54507876e141a32ec3b70cb90f9e5e483e7182119761f185068b7705940d04107820e1f02277c5a11245137616380aa88cf0ef482e412586fe049221dc5a30e6110861e586ac83d30f3c0f443d587ca10821d8c3cf09b90d160c3808e86470bb4341428b8182247a0f9c2ed03e501a60c3806884370ec41a242178b420a2a0feca8f0d2a2ad2055d2bb200e07f405583d50b4a085a055c0ab08ce10ec19181fd04362e5c21585a50b0613bc2de85e309ce1dfc5d044ef8b2620043b68e590ce22eca10dc1fd134902ae233843b0646160c2c980ab03fa25fc5708ad7189210ac3bf87b309ce16842de8adf0f36086a233c43b064602ac0fe807908ce2e0c27785a50b0626945cf8b970b7a20043b68ba918ae4ada277c58300f22b4c4bf8adb15ba2b5c1e085e30cca4932233c07903fa0c8c2c1843b257220043b68b83172e4adc57f842b0226028c1b087190a6910ee191859303fa10ec23387b30a2e160c36585bb10020a645d9446783fa2ec40fe83d50646160c95d84ef0b4a16f43ff8e4f0c6a01e421d8b8310021db495b811308a216d428983d110e226945d48ba3248622f45c58e19103605ac396855c88770c8c2c980ab03fa2ec427784510b6a144c88888050fae20043b687ff0fc6160c03c8ae3134a2e0c5d18aff01ba10f431a80a308761b1c23343d583fa0f52191c1fd2576401c54141fd8ce607f463090b313d507f6339865d0b4a339495d807913be26f419189b3059207f444489928ce74aec32e900700f22af455a8323151e401c54a82c903fa222453a46718f4e0a62332c75d1001197695d90070156197495d80ab1c4a401c05b465d94ca26248598b0c8c73253c733801c8c2726846dd42bf8a0242ba10bca83057e085a302c6b115d918061648a748bd7187c39e4569988a03744ec45078b422312282ce4b0d9d13363348c5488d71ae4576442187d62f22203c57f0c7105760ae86d88413140410443e992a21efc72791bb15690f560558ae2874f392491c4361a3663b1a0e9c16310fd056e77684cd0e324b5209bc5930af6126c3f440c38a2e16c40b285591eca189c92084990bce492c9688601065648ac1d388ee815702ac061911d0725030e09b80ab004a256c203815b03a6030c2d881651eca145c2ac85950a9a0d8463b86d90c02017c04e866486c316c40b28f650a2e15642ca854d0c4e1bcc2ee849f013a42ea0e9c6cb042e2a0a061c0c3216602c44a9856918c504de09b900702b602ac09b911d0e7504de0558025218602ac01285b102ca3d9428b871d108204dc09381d305a1056e05589e1080e25f488e89cb00f226f44ef836b02b627aa15fc9a50a022e72119c76d10024ae210bc58300f226945ce8b83041332542de40ab862a02ac06885b50a22256c10b820919b602cc4a942098156256c2d08a83157a2ad4556857f1d2a082210bc0ab2582256c2d089d913be27ac4d281230413123c33588f5095d048e74a89d881872a0c55a8aad20522afa055c0ab200e048c16840aba5760fc403c85b50156058c73790bd070615dc06182cf00362e6c79f91c50c0a1c847be83d10cf219cc1d98ef709ae1c6410b834f03c6097404185130a0a3dc2061ce6f02c61b6485e87f101ce0822055c0c30b4202aa104c0050aea1fa2061c53b0636030a0adc583125d048e924812302b625540b0412387ee1fc40e7812311c615d411941bf957225f209dc6eb153504d661a8c2d18661ef45c841318afe1c0a08fc13500fe06a205bc98d19ca29a203cc11f05da01e4341801b026204ec30680b682630bb403c801b0276023c44286830a763c4a08fd10b011d044655c85be815708245c5407994f204ec088807901562d2452f40ab811e04ec088900714d101e603c80ab0f66160c0d5813b022202de15f92b88157160c0d5813b02220afc0df4079811e02ac1c5813b0272044428b89cf016e0d8409880791082047c4b84131811e044409d8361139e0f54803898315f6427c09843d594ce25c453087250bd50d8652d900715a902de04789cf0a2e04ec09c811103560d841ea88410d8a02dc4c643d58356023c4e7813b022219c4583436182761c52083c76d1c9e07240ec8106827729ac047813b062b401c95d413b837e04ec04789cf072622142d287ff1c9e282c104cc23138a339454d413b811e273c1c9813b0ffe06fe2df808f037e472c28241bf92b616fa09dc08f110a393c5058b8a8263184c57c40799b8604c41ea813b0b3606fc05f80c5120e01e20d2cbcd173901e603c81a4836341dc047418b85c244520a9c5a50b7620041e48e8d0cb902ae047831501560f5c0a989cf0b2a0e4c73c80c282a70b841bf882e823f1b1405bc60d0d264abc8cb884d1b6a298a055cb4904121a3c18a811105da023c0c392c1027211ac2d285bb1002) (ReplayFast.packedGroup 6 0x123c1638c28818b1f8c2d087ad0a7e241203bc0ab00360b1c616406b862a25ba00dc0c501ae01dc035801b151e2f645f1858303e5031606b80d900d6024c03b8bd9136613dc2df88050eae01a41e78f210b363abc06280a317ba423c85b40d781ae1b6403b8a2281af01dc511806b01b20fc406b80ab0b4201dc035801b0b6a2f8c54789b304ea160c2de88010eda2bfc0ee80a3179e46148e2865f0cfe32045f240d980ee0b7206bc077062a288a049d11d03d101de035801b00ee01a4049870d078604c406b88950f6603648668c490eda20046a4890d187103662c0870d00d2296455a8801100a037c72c875711ce1c4c3f68aa481af01ac00d809300ee01a40b0813100d6006c04983c30b021c3403b80d91d0204d406b894d18c103660988ac900ee024c035801b0786160438680690b6a168495c80d90ffe30b45ae8c33026a1f8c65090fb0192311a0f9ccf1219905861d881f2812701ac03b81310126058400d8ac9041216fc56480690ffe20043f1876d219a2af463d8ab5156e037c2d885c92481082656480690b6a16844668abd156a16fc06f86950ffe42a44a487e30146197c365416180d20ec418f85931e3e044c1e78f211d6203140518ac90b7e20144018757089e0834630850b0afa42a460c80d5216d024e098807700d6006c104856b026201dc035801b012630d40b08c72812701dc035801b01260da44b6841b0f8e31843ef8a4e812701dc2d080690b6a30cc6328c2d16ba21ac2df90a912920aa43ff88050146197c41687e30eae47142bb8092841315ac4668aa3157a05861b4841a826304c403b806b0036277c4f586a10d2a054e1b884111b0504c603b806b0036272c1f183b70fca364203bc153026205844fb807703f3285c4b790b3148d01de13b81530262058452a89f7110625bc7408077148d058605581611d0201ac00d865d0b0606fc30741618b6a4aec0fc872100d60fc48c280ab1d02006c2da867f0516471405180c702c23c5c06a82090b0608cc57f4209837e42a20fcc0ab1d024b043f292b9258a085a098c15300d6006c098820901563a0432e806b0036054c0fc8209826200244fb8a3f12de251410441f9826201ac00d80ab1d0216844ad85bd100a20a410b81f900d602ac165895b0262006c2da82110d4214441c18da31af60dbc5b5869516b5085e05589cb13be0b2c4c988f113d5084603580ab1d02002400d86f5257236c4400813b0eda0f042628c4a83f32a8c8d88c290b060afc57f415380d6006c0a9858107860c540fc82110b0225bc06b8a46842328d4758896f148e028c2f190a7041907e60a9806b003600240f9c895063d054e18a8a5712de291c06f84f712de2e4c05190a881b30f8c0fc40d78b460f8c48840b794ae4234516406b80d62c7406c8e8100d62b8c05b80d708d62c7a05bc133016d035e03580d91d02035c57183230a1600dc07789850d4218148548d1f04f2252206cc5a102a6035c285806b01b22bd403c808f0272470c8948b1f0c1a29a464085bd0cbe2004402876d1cb21f5c8828e7301461b14965916b24b62b3c2db8b0081b301ac576815301ae142c06c8a0103e6142c2df880510521d5c3ff87e3119a29a429d85b50b66024c58840d980d6035c28580d903e713bc58f40d980d6054c21d8a690b06035c28585a10b7a02ac06c8afd10061cfc75286c51aa20b2c567415380124aac03480d700d62c1c5768a0102a6446c402880b10521f240f98b1f148635a4534900715f907ce055850b102249845658ace82a701a457a8b07140215fc88d80d910022bf43b6900703ba29a206cce490921035e4c6806b80d607cc06b80d90d4e101c3bc8e4f0eda39643ff8d49011e01e46298c3f0272470c894842b168231cc3d38abc81b327ac06bc06b03e60c8c363808f03e60fac191834500f20bb42d280d713da0364894815312f903664ec89d707920ef44be90071395035e0478079110a470c4e289d911fe056448b406b892a08442468be311ca12a424a848d00d62f941088be30a1613ba035c495064212345f1850b11ca08442d283a70ac6160c547843b1446053c2df87ff100a200c72787eb0fae113c39f8371042e435c2a3854508d205240c980d901ae1ba421f806b022a1f521d3c321092a12345f1850b042216942da85bd0ffe20044058e4f0eda1f244c290d7144602ac1d3867f077e2a3a254ce8101562de4511804517b1125624683eb092a40b46304495891a1a9c3be874101b616942718cef0a1615942c188930146328455a8b9318c512364d989eb0952277a190c321091a084403485a5179e2f8c511911b1002202c3b687c903ba0e9c5474491876e136a1d3c211074e401c5e4448d880e12346778c52891b1a9c3be875701b6101c0348c5518a628fc271850b0156160c08083db091a2ab2190c9b316260c842489007258112461f584948643272c4ec857f136600244f092b9101626f43e48bfa83ef0f4c1bf872b024a0b847e5832103ed1236051859685170a2c04a920288772fc405540a78856029a049c5950b6a083434a86cf014610ec2158787091a132a004c093001202aa1dfc3c1256e06cc08980a3238a0d842598d9c85fb168406e8217091e319c29f879885f3354431b8650828f0b9c4cd40a790f215f41d186c502263472022c3bf0a1616fc40287571002))) (q (q (ReplayFast.packedGroup 6 0x1e201bc3cf07e205cc24a92250ade3abc78f8035115a025c1a1816d0e92361449f803725e23b6c161807980f2024a01bc16d02e6361449f81af092a0f3c912856f1d5e1d2478f8035115a025c89a834307e20ecc7dc851106360d1426d803711ae3c8c860844925f20da416486a10012386c6ec8e151996135422d883e86d3192c0ee8368868b05cc24a816d1b0a24fc64885111a2e368407b8344892b05cc46e418f9b0232440c78d38868b12a424a84eb0689142e49f84e486b30fc41e78359039e043c1d9435987e20f3c2b7878b1e3d0c56621835909da0c52235c12908d5141e09480be8a0b16ac0e345019ace1ee227bc3bb231100260048ca489df002434c40a9801202a2272c0090be1138e0048baa89bb00248ba44db80122eb210fc009043d132e0048a14895f002457344a98012278a24ac00913a512460048be8891b00245be446b801228aa234c00914a510fe00489f4887700244cf441b80122c9220ac00916c9101e0048a7e877f002454943b1801229ca1d3c00916a10e760048b6286e700244c8436980122d1a1b3c00918b90d660048c5a868b00244ed4323801225aa190c00913c90c560048c4c85fb002458542f9801231ba16ec00918a10afe1e28812855304e45eb428b80a64592141c0e5115909f64568e9c84eb272c4de85d11319098639190370e4108ce6a6880f1a2508ae6bc869523f21df2112c5ad1ead088e04e852a84430024610835b1811085e42e81c681730ee42c384eb017219ac24784af0fc21f243d285048423088c6d8420d80122aea083c3e50b120eec41c8dc1020e1efa104c3e507761b9a0fcc42b22a207ce38c852e83db16ac0da41e9844a1b143a186fd1c4d077641181dd1c32118470141dd88ca4a420eac009187906fe5fc8c0d170618dc30841bd95e62b4c578902915dd06c62d78932835f401c0a541618b5e47b20acc70d0e45052e836872282930024638413580122d9a099c009163104c633680b50c7a41ba097c009175d04ae0048c0882530024094411b8012308208acbf105a1044600480dd01b62f4a070c0090c9d036613087fc81af00245ef40bf8012279a05bc5a91b0d02ae80192a2814f31844ef85091871024e0048c5e811f06bc4d2407980121a842888c6f13ce3cb45ef4077801230c200dc2e1079a0e0c1428fca8013006c00484e500f1010e50481f680134aec00485830086006c4de8c0d0a1608ac1638b82801300240218a9480d30b1c50b404380d2002403b92bb008607e41b9931880ef006c27280aa80d301dc004806913ee25f45518ab911e501de004806913ee25f400d8abd037e16fc40282c71506301c3004069801225f40348009022101a603480ab10161f24004801b235e01ae1628a7480d3006c0558009058e2a8a021c2c7003500260218009068a26f4606850b11e6010c004834500d2006c4de8bed181a142c75880a3198a0b2459e40438012010c40688f2808b4934627924a808700240c38043008a22540ea80930b0204cc20a40458086272c60d8c2c8087010c95d8ac900d629ac00d800900ee0c7c0498045011e2c72022c009008a372461140458b7e006c0048069018a1ffc727887b12022e2c0228c1880ef14ec37a8077123a308a03bc01b059200242df88030e7e113c40287d70ffe1fac2d080690b360dc40a584691686029c5a6406b80d631cc00485bf100a01a400d8bf11766301c1648b6c80d701ac18f80930012006c03b8b1d0b7e20143ab82c916d601b435c8c6080ef01ac18f80930012006c03b808f811e16fa03bc009003601a406285bf02960b2459588cb008a2d6a035c0090b7e200c2278069003601dc0358b1d029e342c1648b6a80ef00242df801b00d201dc035808f82960b245674077801216fc401844f0ffe393c0a78d771a16035c5ad40438fca010c00489cb138a0d6403b89e1012637244c64077801201a42cd81510b7e200c22788448087010c4e589ed13d63a044d28009003616fc40088030f3e3a3c39f82c91326036413e404380860024034801b139601ac4c64043939627ac004801b10de16fc3ff8e4f21ae053c401873f089e20144148371032605244ef811b022a010c070873905f22dba035c3cf03d9002603b806b016e01ac03b8a550a16023c09780770012280400d8a351d62432c4248093017e0c7c30488ad02561fc2047c08f0c1e28b2097c077147e0884035400980ee01ac00480b7811e295c05b884d0fbe243452340098012166c03b806b07ba04bc51a81bd07ca028c40f412f80d601dc52a850b011e28b42df88051006035c414873f141e414406cc39d1aa1035e164801a818b0b1c20c400980ee01ac004831f147e15fc2d285010b7a1ffc40087e30afe0bf4523407780ee006c055812f018a2fc458340c580ee1b642d0801b015604bc035857f0a0216f44008e5909ba2bf40628b1f1a962c72062c077003602ac09786d90afe168403585010b7a137457e880b0f9206c42028af506ce16e203bc43b00d601dc2bf80ab07b2006c80385971852028c055812f0d6101de03b83e50db2168406280d701b2056414140d9984a305c34b8c2281af031403b83e5003602ac06b8e83181a2fe444e8c0e81af0f9428386d8818b01dc97283e50db2168483b8bff0922318203bc0770db202ac00d84f701ba178c6e787ff018a) (ReplayFast.packedGroup 6 0x16a461383bb1cae037461c4061822207540988c27035e0184086c71f188101860ea85911e3e00dc580901101460c6c61d89d100c20b2c5cb810d187e0f1c89d866923be41c2030c9d1187628dc580814f02262d34046837900da22a41508c7d0ec20fac797806300c2393c6448c831aee075a098cc3b02c2310411081d506ee281458085af12620f645cb89d10262242c61b4161987607541ee8931160206bc0b08a36844306bc51b4161a3e60b32083cc3b188207541ba822707f6041c580811120860584498859114820f645f981b9072e3ab45cb416182223104552858906ea30ec0838b0103aa410c51b85ed17e605841f18bcb1d0627444938b9682c30dd46208c3b020e2c040ea9043146e0ef420087c3089e058445489d082c307541fa8160820f0ef41f288a30b5228dc0d78aa5183e041a0f3c3971d5907664bb89d51521055e11e89b482ab1c94540898681770624054409187ca0d7c1538814800316242d483e5077a04d444e8403062a2fdc41287bf0f82198472781d90eda071c882815702aa0244011800101761cdc39980b701ba099c24b83a50f321adc17882de8293181c21c412b87c2304a08dc29f00b904462708c3b0dd6304a082c0db0c6e03bc68a40e1822200240824093858e1a840048dac808b046c3938045017e0fc4106809308d611a42f6814901c216c48f6835b02320f041d8819305ba1d8c3b68e8f035a21cc05886c51d4a04ba070c35b051203840a881e6812744742724045841a04cc08d8491017e011426e88b30392393c3df841d00ba01da022c12902560c9c14482d90782088426e88b3012607247b9877905ba3a3c02281d505f214241154491817e0374049448d828a38e217ec3cb122906ee2c886250376456c0298f388223044425780df05f911ae094812a887f027c1d941d182a241820b6c3f5226a073c0b681d086cf3acc792436399460d8c1b38cbc88773c1c58a441b8b9e4baa20ac2071edd101e203841516522d4a20ac6690cce2c82203cc53164e19b45b441a584ee069409143d18bce0ed21dfc6151f0d0ed6445803d25990c3e1c3830e8763161c32b43af8cf231e21d3ce97258d0e761be906486e70f4c4128bf70d8a36f21b7c64510a2192a1b3c45919910d8e232872e84e309c46294295852a0eca11dc23b18650d362b88fdc84c70f4c13143438b1e2aa2137c26f119e230442b433f8f062d82190c8c30519062669b8c8d0312353218ac3bd234509c65e78695188909be467826f08c2114c65f426f996e116c6fd423b90d62f22117c3db0cea28a210fc5731ce908665af8f5a83ff0dc415041e7896215843b741e38d2a30620e1c665185d06de79a85c6833f15441d7857a826b0f9472a41258b5244ec886877900ce1db425181a881af44d42bd82b10cb6453a065c14d038501e61be818a80bb1c8406b80bf045a01e409a819f019606dc02e8411081e0dbc092812a836f032c1b7846a8197067c208805d058e079c2348411019606dc02e84110c96078c03f92f9190a336415b80f31a19078e32583ef0822103c0ff805d043218e4137864b07de0ecc78483ad013a087c2cc822f04e21c6433c81e3069e452c45392f8845f3a247cf421f862a473210cc2b70fea426415782190bf6287400e41ff876a0cfc1a640cb882206bc16381b71eee192c16380d10b32103c20883ef03fe087c065826f093608bc43e847d09921fd4878422f834e0d0c78482c2843f00d401681a883ff017420882b7012a253c97c41b78c6e35fa0cfc2c700ba1044094819f06de123444483630921067e6ad819f025d01e606b80bf045a104402e82c700f206dc09741e78252138c6ad41b7830e04d410f81291ab6067e0f3812a80f3035c05f822d08220b1c03c813500da06ac0c38379190a48ec66c80b1025d01e611680d7017e04a40c3841100ba0b1c09a8079077e2224203407980f24be42f58f5080f3212403c88a7041e1da41a74125824a3f2a02ec411058e141c83d9027081e01748d08f4309b5017616385071fa2404c83d81ff073a0c8416385071e9e41ec20790171fa201740cf901303fe409c0db841511de12541d341ff9922360411d8db2833f41ec7e890172026106c265822f033e07fc191c2af068506de38681b71fa2404c83d81e5064608bc1b383b0864706dc7e8901703fe0abc1a19125033e10fa190c2c70a0e409c83d8323087612a404b866906420f4447743238a0e0dcc1638fd1202e404c83d822f03fe0abc207805d0686067c19144958a06128433580b519e9112631b836886cf02c413f879f0f42209c42587af082a45cc1b343699cb6438a116c10d0592035a086c10d05921c7c5f2410d85920b2c5bc822d05960b244d9866906d2212c4148d7317b213e48148bcf0d6604343178f5d108613e4334870d01de156c3a387951a5610ac1a28fa886d31ebc2f08a8f16922ed21accc9119be03cc68b43458b96491a116c2c917c5069674a80b11559063e0d2818f0cd613320c7c70f18a505ce76f8ad90cd22c120a9c22d1605025e4ce871f017d01e65188528806f3c3401b405d8822063a01bc50b127e06bc01b8f1707e2073c03c800908d215bc757809501da017498186a102a604aa03cc0371e2e0fc40e7856f1d5e244c01a88ab05620d6201bc1af127e0f3c0b681731b0a125401b92110592)) (q (ReplayFast.packedGroup 6 0x338401f44a3894611a41f885af242617d47cd8e2e894711a42d780a907e24614920449781de1a842b68d18843b162c10e92cc892b14dc70f44939a6634142a08d24892334a469284011a5d1236022802d2339122e6d884859d5636ba23bcdb11afa1c046d4446799820f64663446587160112088c58b0a2e4134088857a88bb1bac611437f8b5a4902126c083008905c60b89098849703bc076805b0be909066a78de70a8237d20b8c24b049a06ca0aed1671f86133a038c071077e090209bc07108b2443207cc3f301f104a621581f9026e14bc24c807b0d1902862868eec80ef11d42388fde808b1044022819b014201dc7208129234d01de050837f00ee11746d440a180fe011405081b105a502860ae80450b5a066c0a58077044a01ec0db84750ab2147c4a7857909ce1c8c03f835500ce11940b888750142028c57e8d0108ce261c185897088cf2dfc20240a1844a337405080d508ce260c52f80b315f1119e7d6898c88cb05540cec0d119b90576022819b033a00940ae821108ea11c41a681b70ade14c2231d20b05a90dfe022819b0c9611dc23f834d24fe0094108808f88363de203bc4630066023c4f4819b011e0dfc68480250422070474f82d306fe20c437a833500ed118e231808f0c95118e1bf808f08bf3424082437f811e01142d6819b04320dfc1c7c8e11fb10dfe02285ad011e192c082902b1176066c10c91010a1e46cc39190f91d4a0b52082c1051b510bde10b8d94820b36541f18d8c81eb0844012408f8296041455180670296117c03f807b011e041455e819b01ea11fc1bf8a7481eb00942d48355111e07b407a410585ee0f940338045029601fc03d845f011e00942d4819b06aa20e46d387bf1c9e46ec89c8c6101ea14342b440f5804a03d46d8841b16b63de41bf40f58dc608446ce847705aa03d46d48cdd0d56041217bcc3308be00940cd8b4505ee084423b837f8c6e36a217bc45f02bb01ec03f86f506620cd416982d50e462824591408f804a25f44e5899313d616a41dd83e506aa0ff43df8e4f2272035450587c30e7e1f143cb87c10eda18dc120870b011e0dfc4e2408f871e26f404782f702ba292445889d881fb02cc06e84ed01fa1d4c3aa8e4f0eda22948a6445f833a066c022807b08bd11862c2846688bf162c86485ad1fb211c422f417180fe01ec0ce817110ea066c2c783db1eb63ccc23a855c88bf0d342ac42198b5a0d34436821888bb0efc1408acc88a31d146fc4129833601142d781cf07ee2e6c7204077858609a416a4045808a0e0c3934045808a04a403b4045a00e0112094c0bf07f604a203ac45100e9109e22884268023118c008407180e2004222dc4fd00211166279801088af13c400844558a120042229c461002110f622f8010883f1174008441d88b60042200c45900210f9e22b801087c7115400843d988a600421e3c46500210efe31d8010877b16ac347435b86b638420ecce9503b10ec613484ac861f0f2c18743a7830e107a154c5950551099e2ca8266809b01341df43a5a56a0f9a110c221253d0e8e281849285830fcc160436f9a124afc0ee4363869a2d02007c00f10110d6e6ab85411c4d08461088d4c85bb0b744f54327980215ea18ac3150ea22b0218ac0db01ba2cba037c06f00210bc609f903685bf02a45f8903714aa291c4b78a170e3e295c4958a230592283c3d8853882e712dc920415382e6054a032c62b00ca16b476241d9834a2e720abc15703b10b764ef869513650a9e37a81e8854301548fb882b02f90a660d48e9301510a2600885570e5a2fba05dc1a101750a0631a801084df0ddc0ca42678da6450a12fc36f03bb07742458010847b13ec008422b8e32222a110c58f0a0d03ce07988fc842f10f400841f787ca2e020ebc7a913c1075601b8044825304a41c7407380e600420d9c48906c600420b0c48504de0042098cbef002104ae2a585670a91044604e84c2821b164c2c483c90eda396414c81b321c615e44b440f99cfa07da008c1d5002203e42878f5c820f444c8db4105852e36aa079c3e513e61efc3e08e4f01e503e62d6890a81e716ac1f28217227101861be88968023041451b8061154a043461383770022310408385ed169a2fcc4e88589124e2e5c0f783d301e6044c1ce8c13025630747f98f410d8a197c051915e81e716241dd83a7058a2f2a008cc3b020a28dc0308aa5021a309c1bb811102622fcc4e8920f080a00442b285610b0e1efc3e180b1186e1f8c227873f172e065c75280f301f21b1461c84df0e6a1c1a098c11107760ddc4e884050f8249843b688b1035a30dc0588eba822313dc58083bb06ee04645f983d724c2197c4e884050f7e1f043f5876d0f3e46fc61b867f172e02c485082810ac2158c12f83a3226a304a086c061154a30ec0828a3703aa04445f9811906e204c4580814f1c720432098c105146e04445f9837100c22a9408c81d50e3e17d42468c40822327440308aa5020a28dc0ea83cb02622c0438f85f5022231040a282e106f6412c61f8763224a22a45cb82cb169904c64e88061154a30ec0828a37029e04c45a688a90ec2393c6bb8c388263075438f8c3f188244941658b96820b04c40308aa5022227440ea871f1882410c5808c3f224a2e5c16582c7169a192c0828bca8263274461d81d500c22a9408890431602) (ReplayFast.packedGroup 6 0x75c6d8404f879602fc1f682e1009e16b42c585170559013e027837b05320dec1e58fcb05c209441429250809f02fc38f82e106f60f2c027812501ae04540458687133a07aa045c0d7024a0b2c09890870116015c98141159dce4ac206bc44d0229013e05f858b017e013c1658421058e0b841f6837b07960ecc146826b04da45fc125852d1e6e226c2e181dd1926402400c404f87960dec1f682e1017e0ecc06b804f03ea45ec12982510486486c00980f1090e122429285c3055b06e419341f583ea106c15682ce81af14b406b842104923bc400940d785c20f2c1f683b306f6035c1a582ad059e091c760848681af3dbc3148627027204b4293921b090e120480482a10b86035a178c2f1017d0b664c2849281ff03fc106417d9c76444c0be40878b16021c734800685af16347cf42798c96007c32141eb9c0a38841f18e12814f115422d8c52809b0134673404fa2fe3382026c4a704f22e7200fc2491d3617fc05382d71aba09642fe85fb0c82172c2f4822705b2112c7af8ee5003e07ac6ea804d1a4234b40278d02809b013470d41eb8f1e1e140f58de905ea369216cc0a70bfa190412d828885af21f42fe85fb0c82144c16b86410bfa0a9216bc88b257d0a966468d8d07ce36520afccd7054a036c06f815f1c51025604e809509a1057e3348ada80a301440af42899bfe330c1f38e0c85071534820418b8d9a13fa053c641014e062c13fcc5308b627aa0c5c0a705f217f42fd86410b9609fc2fe818b0c82096c643841d1b11062e32083d908a617f427380a7094217fc2fd85cb0bd20a0c0c5825b19350a0e17c827f9116111a0c5c02b044e096412d8ca9031610a47f740a78c82115c053427d8b56366a09bc8210a56172c09b800d1d9d098e6658e1b078e114c20e8e231c0e206c70a424f86ee08e68ee910883e341047da900d0f19062e0c58e0f198e0f9c70041e7a01a04c20f2c719203d06e621f857a803f357400f802b1965062e0c58dfd083a32e20c5c45308cd05d632685510aaa0a220a3c45d18d104de2e68435093d04961bd83cb05c24a2c325872d022f09240094115a6063e2c00940a5814a04546c783d91b2d045621e84011b11043689d81250ef2139c086410385021c22080cb85107103fe08c846a81cf085c09540e580de0652057c5dd200646a2052cd931b160f8c6cf40719f7e0172034c17f22aa0fc42d7915880c312cc29540418082062c4b780ff140201a451a8469014a295c0308a1700e202bc5168a4106fa27dc2c491971c8a249c3628a23026e0c6414140af80c2285c03480a514ae28d41b584050f8239642f08a5480e301a451a8a0f06ea018450b80a514ae01044b780ff140202a4234858d235e1f043b6912713ee29040dc81e71459018603480a514ae01044b78a3508d202a45f889f70d4628b40308a0f06ea46bc3e087c50eda39643cb8e7b220a39cc08980a30d8a098c6db81e500e102960c580ff1402039c51180e5015e02940348a3512de010423480d50b5e02a40808a1711ee3a0c134867f07b6051c51680c706d60a747d681f102e90406052818b01fe28040738a2301ca01a451a896f00820fd4234804713ee03540588fb306d60dd409b8a2d141e09f40a0824e81cf01a451a80af014a03fc500804107ea11a402389f707764b1c3e28829148e0c5c52a40af814a11a4054850d14aa02bc350856d1b4502be0348a3512de029407f8a0100820fd4234804713ee062c06a80a901ca039c0578fb3014602c450b82690cfe0f6c5048f491dd60a72057c04101fe28040348a3506aa0dac1ba8137145a283c0bb83d704fd02964b78a4709f22952020ca5512de062c07f8a01022a291c27c8069146a039c07280d5008227dc5a48ae5124a3eca020c96f031603fc5008115148e13e40348a3501ce039414f8a3307c2035444183bb0202295c4f985891ab2100c50b8bf7014602bc05287bf0f821f14330876d0eae39ec0818113008208e451682d9022e140211cc3f706420dca080c069146a0eec51983e102020d7c1fe410180d228d41dd896f031603fc5008115148e13e407380e507ee28cc06a80a90f821f1474787570202028c0588a1711ee09a433f8ea507b60b5c14e86c503ca0c841af8238822b28cc4b78069146a288c17d8a5508aa04544fb83bb06221f144148a47062f0a04719431180d236e451a411580d2045405442fb88d202a428680ff1086280213fc2e106ae085427490e901023bc472f418b94aa03fc50084691aea288c4b78a470ada1a8406f8d1881ff01a451a896f01fe27dc18b92e881ff062c52b8a55038201a407f8a17015210641888496831701a451a8a470b56240c4b7413780d228d41aa836b06ea0d7c5168a0f031628ca07fca4700d228d4122896e80d325bc5238069140204dc50b80ff14a904de163813684730bec5164137948e0f2450085ab144611a405482cb14aa1a844b780ef141e3cb4286813681ff11a416f89f709f203740588d590e3e295a034c46905be27dc38f8a5714aa25bc71783c9148e13e4034836921c6212c3d0875701aa0b1c50b80b101fe09fc11c82c9141d01a6234871f14ae29543348068879311a40548a5512de0b7c4fb871f14ae0f242c483f10b5e484c717858d1446128c8c28a470ada464c07684f91256397404d8a170cbe0f3479384d10596)))) (q (q (q (ReplayFast.packedGroup 6 0x261f584190011128e0ee8285002110a614f812d0ba5022628b829f05e639944708088884b19bc1c48e7083fb07f455e4283858e03ba0a4c4250f9e218a091c2d50ee60b4a043c087024504de21482788007154c1418627208204dc767800302910a0e10d84b3050510066d484011b39125e1dd8dc089270e5c33e839486df1c8c930839685af147426b41e58c3a09e2052c1e5014a09e4287861d05ad0296052850f06dd02960f2850f0149079624984110a1e0a7c391834d03c9124e80e883b0531114e1a88f0283e709b412181f30d01107e1b781b2802332346d480111b191076646841f1b290f66179829f1cd10a26144841d196a0f6465e436f862e1eac1b7404787ea011c391442988a6192c12c825b03520a94296848482bf192c0af825b0549036e06d81f482bf186c30f86190b96192c12c825b05960b2411681a90a5a2084143821b068a401c21483d305f648b413182dd170e124c0af81f4885314942e584291041114e30d8db0883b0a2420e84531bf1124e6ee8ddb0dfe3732244c2c91309109e0c884270106121e18b85170a1e10a62598428884f109c0c884870106095c8158476890f109c0c880830209109e12d8190871f1f342134191871e0bcc14f83170a2e23847328447032202221c7c2f3071e0c5a235c03300b243ba231c4630e4511a632c827288cf13e462944598b56024c4e5445788ae11644f5445d85e609e408a87d288b7145c223444d84f2045463642d79b1a36541ec8d9c80130b5c004434386860022038c071001101de03b800888974b4c00440a181420022223cf6b00110dfe1bf800882230444004406980d20022125c24b0011087610e8008845708ac004406580ca00221b1c36300110896112800885bf0b7c00442a18542002210cc219001110fe75b8008887b150c00443d187a200221dac3b5001105260a48008837706ec004434d869a002210fc21f001106de0db8008836306c40044435906a0022214ce5300111066496800887fb24c400443eb981600221f3c84700110f8e474800887a717bc00443cd910200221e4c8eb0011011e02380088017002c00443c78f9600221d3cd7500110e16445800886e74b34004436da06e00221b4c5f500110d4e7178008864f3d6c0044321a086002218cce4100110c5e7ae8008862b3d5c00443119e92002217dcf1d00110be6344800885eb3af400442f38b5a002214fc58b00110a362d78008850f1c7c00442858a1a002213fc5c7001109b62e280088487170c004423d8b1e002210dc58d001107ae96c800883ab2b8c8928b1e83970f4c6478220835b1aa46b14163981a29bc4c78b3b166e2c5c59c41338e92177a062c9bd0ba2272a05ec2c5017a3b441638397018a02a41d38d7c814f029c0b189d88263121c098402b80563c1208dc7cf084d03ee0c68c8c81b3256400440bf801216b408840bd858e1c8a02ece871f79002605f805d02661c9c00481d480bb1c9c02e81c105f20a7c06d86a109de39aa057c0af200e02f40e5808d191902f608d90110146072c07082cb045a09b406d83eb01f61d4c3aa8e4f0f3e45345d18c6101b2318a057c0af035a0b1c12140af9692046c0d682c72022028c0e580e103d602bc3d9828517b902be08d9011035a02f45f88591206e0f3c2d68517081602bc81141eb8236401c16f9011035a02f41659037006a16440e580e103d63d6c28b8ba524fe11d464641eb8f6632340a788a71a9906b608d900705be404405190370396038401b81ad0f6607ac11e814f050a08b4167827f206e404401a83cf0822086a13fcc7d02123cbc40e895924c508f608d81eb01c206b480382df206e404401a81cb079e00dc11e82cf0822086c5a4827f159d086e7d29211245e229c1a790671062086a13fc27f0a1a087c143427f8d0e09fa143c42b11b607742fc825e84ff054c0de836d195d08f6164823c83d703840d687b30236404405181cb03d608b413f828581b61e7489d427f83d609b61648243806e08f6350820d8c0a36b20f5c1ad200e00dc0bf80e10f66072c1e786f5191a484402c8210835b046c81b9011006a16447ad8765035906460cc81908397038439081cb200e0b7a0e5c591206e404401b818700da01bc0e581eb0b5a0894208840b031a2e9c76a800d24c60a1c16382cb033e042c18a81f59b62343437f8d1a83d710440e58187006e05fc0c641cb882201bc0368187206e404401b818d05e6344c07b8d9d0a1a072c7979263058e0b2c18a41cba02240dc01a8ba5013206b62d685911dd106366be818d1a99046e39080e181c21c7c02e829f006e03ba070c71f02361c7c01b80e083170e0c3914163847a09fa097c38500890456325801f0e5903fe1b8818a81270f941a9408793aa2e640588aa680e30154043400980e21c9c1658727006e02fc049804101fe04bc03883f50592141c00486a1022a34ec8c28bbf2389024e3938071025e00dc1fa8163012639bc0e58577059200243508b9b10ce0452038c727012601c2097c1ad025e01c439341ad81261c9a097c1ad025e0b2c39341ad8e4e0e0432f8037041a02fc1fa83c5016207ac0208163039603540d687a303e906b67218759035a469407d41eb8e4e00dc10683c50cbe02fc05881eb0ee21e840fad07100b907ae10680ff1025045605f82f90a22310c6d1408b8dea) (ReplayFast.packedGroup 6 0xdd46be411f8216020c08f84270216020c03f84ad022a09340d187fb1fee11dc09780130e463dec38d9120825f1aec293852d0026052c06680990e461bc411e86270af6090c240411f80260b5208ac47f1b39042e08584271a11042e009810b0486143c2138025022a08440828061034604bc37a4115884e004c01281150421042e10c810b022a047a085c013043203d2047c28d0949011600e849b0a1d004e0858013050e011409d825b028e12140478db0828f006c337413b850e004c022810b0ff611dc00d8414823f3424200411b895a045e10d827e813f0b743508e2c803f406480d8e87003d00f61408e26803f1bc40f440138822004c00f810b034e403409881a90a5a1fea009c01f002604c420881a9007a006c218809f040a0b2c10140db807a0d4c111800a813f007c0098131082206a408581a7021200f40d98285081e090c1368d61003614942058287054e18e429582ad0d02026404f833d0682184c14e825d028d026e2ee91c0812f026c158824a80bb0a1487e4013821610440d380631d8a175c07881a90212103c20582871d82004c0c283530036223480192948027007c009820703d1007e02e82c9003e15d4207840b050e042c350809706a645644e6809b026e0ecc18a86c10235025e00f810b01b61bd402e82c9045a0b2c20881a70352149c084834d050e061404b8063050a04da06dc05d059208b4165801f0aea10440d3810b0352149c1a682870642059c779813b026e0c5404b405d803e15d420881a70352149c20782870c960c5409d805d0036250c06d832102ce05ac0b482c71e4e07d206dc01f0aea10440d4810b01b6006c4a182870c960c5402e8f090276149c207840b20060ecc08b811f058e05a208bc2af205d036e2e78a50803f05741c183ed02be04ec1438321022e04dc0c5801f0596092411682c906961af406c80978d0e03bc309815301b6025a0c5c15f026e03640ae838302be04ec14381a702ce06a409b842503160ba408b8943064201742568613028e0b1c141829f035a0bba0c5c40f02d505760af813701b210440d4811302ba0a1c08581af0276063c163818a831f3c24085811e82bb042c0d7813b071a0b2c0d48113050e062a08fc11f1b5904ee0f082870642042c0ae81af022a0a140f180ef011e0b2c06886870d42063c09d41e38216186c164841b0c89078608586f482bb186c08582870dea106c37883ed1ef217741658e61053e103c1648ef702ba064e2568d9c827704ec714415f8c3a042c0af88ed034d062e1c98db103c2063c742869282d70c8c77d415f83ca11bc239838d050e10941e6410b821605ac22e844d04f2153c0af416b82160a1c14f801b062e145c2398479035a07ac35d838482d3184c0a3d2f9080d04ee1ac82dc8217109c0854045871a0112085c411034e05ac0d48147026215540f4810b0a9e05a4179829f0e9a102c09d4147834e06a4296803d03d2154414f81390682102c0d3890705e604ee20781b8823f1bd40118db082370b2c21b868704e5045e08b84208047214c375814703c62f1200dd10b05da04e40c98e3503160e2c0f383cb071239c408f84ad00f601dc14381ff1fb21a7c23f842908b61b5c36f8393129e0b3c13b82c7003621d435091530dea391c316835307e2135c78d83b304e60c0c32f80230f06051c09d844903c1008e08d8807046234fc6758de500463712118c39f04622daa08dcd4319fa382c6e580238046046a1cfc63709aa12c2167c389079622e472381b1059d07fe0c981e70712047c73883cb0272062c1c58e35053e0bec19381ff11724a4c72341ff8326079c1c48e351ce201ec09c834d088e134c14f85330dbe132c19382fb00ee062c1c582c700361a848a986f51c8e18b4205810f1191079e0ff81e6871702ec12681a286c73a1c464868683ff273c39141e7804a064c09c818b095a38d40f386f51b6219943c1814703fe06a41aa8723080a49843e2865f124107fe0c98e35049a1c8c48782d483cf221439141938716064c0f3813906c6119426181ff048612cc291825123b107fe0f3813907160d8c23284c3084e34240ff829f0e460bec16480ef130a12421c5c1e70326498415484bf06990d8e09c81a907121c8a16fc41d1b5107fe0f3813903fe0e2c32541ff9ce2096c26141e78272111c1a681e710fa04e422d845f03cf04e422d81a903420e2c32581e68327143c14f80a524c204e4391834d07123d1c22380331ce1062e1428362821b0a1c631810d156a401c01b82df06da2d24588811317fe053c1b886cd078607fc0c9839f0ecd04364ef84db09ba291c1908b11050e062c6318c61148644946228ba3058e04345ec44dd89b60a1c6318c610bda2ffc1bd89df224a2e8c16587d116b5136e29d8f1483eb26140fa41bb837600bc32392df0631135653a8b550166264a268cb07016629a2267c51708ba128a064c0af01920b52266c23d050e2aa416a40d381a6439215ec6a1057a0e9a07bcc7f01ee341208dc5f70236218a265c29f027232b2264c21713bd130e0d48033233910062008d94896f1a9413f44b18e0233ea254c23d064d119e254846713b112be0a38db0895b12bc25484ad18c112be4ec8c5309f23112256c50313bd12a627584ed13d5033e51780cf1f09129e084803b00390fae1468f00839f07340e783f71735)) (q (ReplayFast.packedGroup 6 0x125409784ad0bfa10ac0b88729106e098c037878d05b90116179828d02fe0ccc197804504b2057a022c2f3009e0114215900d048606ca027c28d05e6203c1a8814506aa167c2b782430366018c40e8f2f002a033c0be8c75139625f424b898c808b0bcc146856f0aea14c403f8130803b0a7c00d82f30a2e0c5c0278097030615ec0228225003a00340cf8d06803b042476a801d013a0d4a022c517053e0bcc2bd810900c2341c022406185e619340ba80610871060e18b82f30a2e116c1b983cb053e15ec259829908120c0415640978282116c2198486809f145c17983cb053e0dec1f682e103722e9427a81410531001e001829f1692006c0768c8d000e0dec74981090282002c7978937103a003402d8019012e03640274097824a0b7a027c2e107da0f2c02780cd055a090c63a40198a321494378861b0261002e1e58353012e44d2003c0ed02fe001c8aa808b0dea0fc4005806d1b6206640c1400380360064001839301da06341bd80fa831b03b41b4808b09c20d9c63e806d031a06661c3833e800700641f1844b062e064422680030021064618b83e30896189c28b82f307960a7c112846d01760e1475a830507da0ab200cc01b053e006422583d908ea0c9a00cc36900360e4c08880191b620d9c6a641118796006c37a930306f60b847c886291f4a17740fd40d585e6059497e90bb039e475c0884027804e03541d391d31789063e1438c19182e304401380d501be0e9c5e2418ba1ba18820c2c52f0a6a146c0b5c10b155505a6159867282cf0fdc14682c3075a0eac156415d9db215ea0a4c29f0a2e28f20a3c50f083d020e040807d0039013614382770106013416a4083847a139c193404d850e2a8c02683e914d10136179804d13ee059404185bb2176073c09380be809b0a1c551818706ee013204ac517030e01bc14083d908ba3322026c3fb04ee013414281d91f660b4406a83a6809b145c11e8277012a43241158385167e498480085e7177e35742e088651bc201346f54095957a09dc215809501a207649138aac82770fec4c685e508b209f40a280791389048e37a84ae80a311040284117851a073a087c02501db004c02040c1a42e435a04ac603051a15ec195891a80ff018c79740738632129402f809501d9016628d8446807f1d3c3c98050806301fc7f48031008200fc02c81b3050a01cc1df8cc881130f2c1b4835300b6479203fc03f00b2036201fc21b0062089c03d803f056601fc7cb832705420c6201fc2270062016401f808d00f610ac240403f844e00c401f807b0182089c02c803100fe0224457810f1ef20acc1c9867305b1043e1138031007e01ec10d85f9096d02261798227006201ec08b407f80fe00c4113807b04360bea03fc031044e48fc018822700f601fc01f810f044e00c401f808d00f60b1c1f7821f05ea4874016923b0bf2255c7d283cf075a2284143834480ff016403f8031044e01ec04684811c7e3e94216820f0972057203fc22708220b54113803100f6086c17d82270062022403f807b028d022693787f680ff00c411382b30ce6104402c807f05760ae47ce849280ff10440128277011a1284388807f007e04ec1ca83971abe0fcc176814902460ce4228407f80f6104404684811c7e10b47d284d7024618b41f986f480f70a14046403f88fa0232018c05900f600c4142803f090204bc09d8254807f00c4142807b044e00fc87b83d2807f01ec11392dc806301ec1138031003600fa018c05900f6089c325813100620454085919c80f7022403d822700fe059c23e864a82cf004c087c2d502ce0a5c060c21f087d022602c80d91fd201ea03fc227050a192a03dc05900f601fc0d984c1026101fe03d80130436089c0168115021601fc02a848d050a0bec78c82d305aa0a4c524810f1dc6083a03dc0590112045410780c100b20a14240842d011201ec71f8013084e009408a822705a60b5415782b5056e29240b48d5f0c52061411b816b048106160098427004a0d6c0b5c10f052a0f4a060c0590112042c08a822709860412044c227002606cc09884bf05aa44841d48c9d044e004c16982b5044e004c16a82d304d2118a02cc0890856022402c80c0828f086c19340c1850a087c17a405980b203047534059844e004c0a380591f55051e0b5814701120c540328411046905ae044861d044e191423782850bf205aa060c0c101120a1414b816b8d4a0c52060c22708d6051c044846f0436031c06084bb02d63b0464e416b85e6111430b41698436135c33b92e082cf086c25b41478112089c0a382850436187423785ff09ae12642e0829b087d051e0448227028e0164238803124da064476285cb027608020a3c089050a089c0ee842d085e3f5487683d282770a441478310811302240f2813b044e3264251408983ca051c113808902760794008415f9f460e5a0a3cd090f02327209dc2270c9204ec259837f201a089c2358243096614ac0d08189008104ee113813b028e182c0aecfd507a5051e3c0822708d6327209dc22708d61e0487b8c9c825f120c144411f8bda315208ac19b00fd042e0cc807f8026042c041807f049a109c0128723022a2dac08f84771f9e084208fc83108363de43fd871924010456009812f1866004c085811f025e272c1428637022a13e46164115822a367a097c10b049a) (ReplayFast.packedGroup 6 0xf428789df0362129407389d913d60bb405c89a5086623dc13381d2808703e41fd8063029627ac01e89d912fa0c944d2810d00960d7c1b589c5008626f2025c3fb029625f401e89d913d626340318325134a043407c804b137a010c4e288871695012e1fd814b12fa00f44ec89eb131a4ba43e0876d11621f0c39f87c510521efc7278063055602b419289a501f221bc25689df0b561414080804b023a0b143318992821b00f44ec897d0b0e27ac44c89ec81f3039c1dd83fb00c6100c36187be81cf0fec0a5897c8117139c3594079864a25f201ec0cd01f2277c03c89eb0116010419080c303ae1bd44f0803d042e079470b408b830e03340738001019a01e44f0808b0207194c80681cc811703344ef821701160ddc4f582811bce1bec70840ff88560a149258b3f0d220dfa03cc0ff13be0004045897d00f226f44f5836b062a35f414086fb1b5103ce000821b050a10ac7158129024e111a03cc98d011601e407989ec80f3022c4c689eb07f608244d985ab00c6470c93089a50cbe48cc22c87bf0f8a05147278829039213644c98079027627140208631169503fe04583fb00c6277c4c685ab01fe022c09f85ab035e010448c89c50df2098207fc1af008226f4000808b07f60c742e887bf004a393c28b8d9b038e27140a28f650dde1bb4391859d08260dfa07cc7bb011503ce43780f313d5035e07782dd0d422614698408b8116035c4e540f7850211746f640d781ee035c14389ec81af00044f580130082278418a828101f225f42c480ff137a035c09284c91c2103e600089eb062a0a045f88b49134a23644de408b9396022c07bc013044a039e24380e587b2133a066c0010629014e02992548073000401c84c701990366142877e819f0a7c3c440c5850e072a03dc07b0d7d030608a8fa081770a1c63940a1853e434a04bc1150ff1024e18f8aae80ff004c6144065853e14ba031c98d07ca272a02fcbf11851013e1b98385086611b47a5844a802f000414f809b113d000600b82f318d2005c00080ed051a2c740a78c61009e0374000801305e60a34119404f93d6005e1468017131a0bcc00080ed13c2053c00984111a9a35f440783791a2612244c9401785e60004027810d18b1000600b8001051a2c7200bc001051a26341468001009e2c42000c001051a005c0d783d50b3e26140e48e4f0f7e017c35080ef1a324ba40fe405f851a261435080ef00c900061798017035e009400089eb18c230cc55e80dd077604d2000c00107ca272c616804f89f2018a000c2f3002e009402f8001139630b413d8b91009e03e4788404f939630b48a687790eda2fb41e08671009e30a2000c00100fe2764049805f05e6005c0d780250aea18c44e280f9137a2f9c1b587c10f860c2c3b6873f058a22c426a81130c6e334421e407f812600044ef805f07760bcc00b80250c62271407c89bd17ce01fc3e040938002277c02f83bb134a48cc19287c113b201fe3b6804f809e115c031c2431b39000602f83bb05e6005c012859f25d2415472b87bf0f821f1406e85691c9e1db43ab8a0b038e05140008ba301620afc089804f08aa300a000cc1907e609dc13482c500022d6c631803107b63bda02fc2f3002e06bc012857512fa2a8c55a80dd121204d455f83b705522a52027c28511bd005e02f804105e600940a78017051a013c031817f0dea01fc1bb8d4680ff30443328b08809f010400b828d01de1a844c2804f00cb08ec68c404f86ee013a031c04100c601941bb89ca80cb018c020837700c6017c02082f3004a053c00b8577186630b427c837106f235dc5f68b450ef21df43bd8e83042a0d5c3cf875710521fbc5c886e30746039c61483bd01460282031c05f00820bcc012814f0aee018c1628065047230cc5c88c2d09f203741de80c1014602d403780a11851019602f82f3004a053c2cf89cb01262692031c04100be005c179802500c6272c4f58993059a281438280c502260c4c4f6406385e6009402f8041029e018c03680c1032a03743b083471859018e02f859f16b606d45a2405f802e0bcc012828d15fa01044c68377009e017c58e84050f8a1f0c3cb844f00c6019456788a90c6e01b44b3823e80cb0a344c6804106ee10143e1844f0f8a20a43ab87c10f3e0fcc1798215212a0d2c0a282e701ca0b14339881d15c60e8c06c8b0680c70a3458e898d080a1f0c39f87c510521d5c3e0879f162213e402786e302061c2431b8acf042a0b1457183a3160e0a146bd405f80820a34179817f0dea2bdc0a8930c809f0a3407789851a19011630e8fbd1df2088200bc5750ade15dc12180170e4607e40c940179ece090c031804f008a0bcc14681b303ba019403f842b086610c405d8db10a5a033c41e809701de017c7c9801711221fca04bc28d012e03d64c28d12819f0d541798025051a0e443d48c4b03862d246808da70d25025e0328575107a1e3417482c10c461fcc46b872280ff06cc03282f3004a0a343298db11a2626140f883670f5203dc6aa4063809e0bcc12181b303ba41042158192809f090c027406188e60792027c04505e6009402789cd04220bcc02789cd025e17f44d5404f85e6013c20d89aa809f0114027806310360182031c56f0aea14bc0ef853080c30bcc07a404f80820bcc01280450ade15d4027861d103614bc12c8ef8809f))) (q (q (ReplayFast.packedGroup 6 0x2a463180f7021602dc01f8131012a2ac2098c10b016e01bc61683b906ee47cc0fb410b807e024c07b835d185903de01f80e3956a06bc02040e1a1961d945c940dd807e2ad205bc03f0a2e08f413b8317009a432c5c9876500f102a601f8c630123038455a4087850a10ac079885104ce0eba01fc091006a0a140d5803f010e337401f81ab01a20334048c03f035600d428780910eee1304054915b002102a628784c10022109c68481370209024666e803f01562e8a01fc03f012202a406e83e506ee02da06ec0dd050e30b206ec03f18c6318406e8c448123024401f83e501f2311205bc0f7188902460098c2c807f03340a5803f1b520a041df8c2b16b20eec0288393016e0b145ea40518436018c098837f090e12d41b080110216039201fc64b106e079413c861f029636b46ca8d6d185a089c1dd803f016e0b145ec403f80a200fc07182a30121052e63080cd050236a4165864a829307bc18741478eda02c20a0cbf9152a037460640cb893a01e2032c5870116032c3b587710eea1eb43ed884f0a2a12ac73984230d8a0192006cbeb0019009e013800c8277063c006400180020522026c04d0019025604a800c826b134400640d38002034a064c0c90019036e00080da80e7000403940af815e0032070c0e1001904ce0ea800c80e3000403840fd81fa0032098c00102e504be00082ac80df01bc006412b848a0032094d1410019049e0008790816f02dc006412583da0032090c1bf001904760de800c82371ab400641158d060032089d31b001903a6074800c821b46ec00641039a7a0032080c40d001903e682a800c81ef369c00640e7a37e003206fcfad00190376521800c81af475400640d58002484a065d21f001902d60009192816700048ac40b1898a0032056d125001902ae058800c814b037400640a181be003204fc0b50019022e059800c80db01b40064079800215ea03ac4f90019018e000827e809700040ae40498002139c08d40438002040a01ec64b00260086164893480230a940308010801b00f44ec800d050e27b42c289eb0cce00844de86cd0e2e212c3ed804312fa4b5c051906b13bd010e006828713da00844de803d002617b40544021800200f44ec89eb001a0a1c4f6866705e225f469a884b105200844c9863701160be2010c9eb001a0a1c4f6803d13b20bc44be8d3510961e8416489b30d3614f2006c00d1395006e74180bc801b0034021804b1f7a09640258043007a006c0548377006a3ef41138279007a01847aa847f1bce378c0f98cab1d260084293804900ea37cc3a585f3071d012e01e801b01520ddc6be801b07f61eec93088328087006c1fd800d0086012c12c836e809700f400d86e50151010e01e801b01520ddc6be8001007a4bc474383db001a00d400d83fb014a1c6431f847900860e5c29a81411d0605b406b403580020be2006c3fb0e4600344f08043006a00f400d80a906ee0fec4f5804b132618dc6f68331072e0cd47d1404b807a006c054837707f635f419d837d07d609d201ac043001a278401e801b01520fec01a897d1692011c13a4035807a006c05489d90b0e2c6c36e920f13790036000800d003600f428b80350096155c37789c48097110c30e83d9028d00d61fd87230a2e00f400d803507b211740a340358002145c14f857b00020a7c1fd801b00c612a401e80430a2e02a41bb89eb13b2012c930804f0e36179c32d8469013e05e45d2885b006a129c14e80791349027e0008f651e6635f2031c00107f6010c28b829f007a0f742bd804b2342179c23490cb1e42458c0998ba50bb1012e28b865501423dec16b4043938a003601e801b01520fec4ec83e10086009402580630a2e027c00680ad027a02ac06589dd24c225f409089bc8197000418d83fb00860094031800d007a012c28b80ad047a15ec2ea8a270156110c2ab8e7f102e059c16e8dac8173000428b8f6524121562055c00107f6010c0128063013e003401e801b0096145c05683db047a1e442ee85d707a21b4c1b9813d1436050c17283f705ba3aa46d6400d87f6010c0128063013e0c6c00d80b911f602f41fc83db0a2e08f401e80ab0bba1b4c29080010af61e4424f82ad05d6003476b40b9807a006c0548377131a05344be89df0b56125a056c03d13d60a04052845d1c4102ae28b88fb000202f41ed823d007a1e440558848813f00044d289eb007a276400d80a906ee0c941fd8043004a145c031823d00960c6c4be88fb0af60e446f7865501421a12031c3e100c627b2025c03d13b227ac33589a507f6010c01283e10636006c054837700960e4404f89bd0242145c4be80f7017a04f44d980cb1319027e01e89d913d6199c4f6404b807a27644f586670cbe49844f6404380860f844f5804b00c61bac01e801b01520544109837713b2176c194839b03b60b6c1058db90f7e1f0c132873f10f21c2431986d0808700f400d80430151018e01e801b01520ddc4f5846113b1012e01e801b0152054437583e106ee27ac4ec821308c200f400d80a902a21bac1f0837713d6012c1ff87bf0f861ed43f5873f0bb60ca409588790fba1c2416d90050c661b22025c03d003602a41f0839b0bb6010e3db87c31c61006e1fd815907f6010c00d80d50049006e02183210a761ea437a809f13da012c00d89bc809700041fd8043036e) (ReplayFast.packedGroup 6 0x2841628a8e80370134541400d8026003c14f851700f2061c8618c8d17a2498425e8ecb0019004e066806f001e061c00881bb1919004600480111579003e0018afd0006002453480030026003c03a8b10801f0a7c03180030e460a7c007851700f2004c008818707ba012447d80e1172602f467f820c801f1c8c009801106ee003c142842b003600fc064400f80060094009872306ee10143df87e3160e00ac930800f1b5602f44b1402b804a2d24001801306ee10143e288290cbe1acc39187190c5e1abc34587bf0f6a1f8c57a81d115ee000c58383dd053e003c1d88efd166a0cb43fd401180de061c0498f891919003e0018aed162218142d381128013012c01580110e4601140128009001e019466e8055005a1062007c08b035646c40048067008a00941bb84050f86113c0cb826f023205140a8872307b600240328bf9182e1b746e383f505c2014c35a8b2280130114012872300220194004800f06ee10143e0876d016201cc0158377080a1f0c22787bf0f6a00ec5fc8ebf03a205141f58c168077013c02a402b835600aa007c00f00a2017401d407380a2003c02e4009877601940078051008a0094391823d00fe0a14042867f010e031c048816100e600240788f0e812310ac02840878e46006c0284085878a0eec5c8407f877600ee614808b00ca003c0288045004a1c8c00881ab030e337402a80d11c760fd41f580b5007601b67dc88f680cb000c02880cd00ca0ddc2028b0700d71f043b680e680cb000c57e40558dea247409d404f87ea03ac741826b0165003e0288035050a06ac007802b81a201aa007c045004a00d4646806d00a211e46c6872300c20a1413b83430056357c1298f7904220a44147800e80970334028404580220254391804500962ff4048825b04b203ea025c0450e4608f4025806308ea112a025c07f008a0194391823d030e06240698dad009e14b414585270da602e4861804a809f000c0d58087047a018c3fd804f060e0bfc66e808b00aa09c416288f7056e3274562407f808a019439181ab030e01fc0c48085010f034414b9261020d021600181ab026a337203fc319008b1c8c254807f008a0194035ccdd00ab022c0558b9c807700ec3fd404580aa01fc0328723047a061c1ed80452342003c01d8f6900d6031418482c5045e025c35086db0a9e1544316406b80ca1c8c11e818707220ccc1978517025d00ee23b8e9301e208a2007c72307b6468411e81ab030e01ac7498109010a003c4ae85270076025a042c3db23420c3436a822f086e4482035c259018a20ca022c0650e46061c38c818b010a01ac41982590cf626ac02283c880d7061c58d833b072a0b141d2806b1b5902163fd84790709015623f805500fe1c8c0c3808704ae030416a8085072a0f5c17080c50e321ad2043c0030e4608f40c38055010e01fc03281ab0ff611dc38d87190aa2025c16882d5010205bc0aa8cdc812f049c14e408784a249b203fc0650e4608f40d58e3b00fe021c23f90e7012e026423b855100f1021e39180650356034414b82932342444c71d8187010e35bc36e81071d26216c199832f1645021e39180650356034414b8293234200440bb813b06ca1b740d581870722041c93c407f89521c8a035c23b01f209c2032c22500a301bc6468051030e3e22028c0930021012614280b6807f21946f4401b88560a140ad4011802230cc1bb80cd18a6458407340118356061c037801b18a6143c04580108037004c028802500860bdc630401380062c72008c0a719e639b466140038022004c0018c32802302a400840138022012402f8003017600fc001801b18a6123c23380130b560192024c003002600fc03380fd18a6006c0088187007e02940e084171a25006e001801301b202ea001c003002202a400d828700d603346144003807e01d40088187014a0704001804900d700fc0088187014a0704037809f1a25012614282251a220e4c407893a8007004c00d801103561c8c62a811f028200fc0088187002602942d58003028a07143bc83e70091004601f8011021a393c3df92e90025004600880ed1865004600d804100fe086c0358087021e109c03184870021021e01f8217012607946ca406b81da1c8c00d804100fe086c00981ab00d603cc8e580871ef60612035c01b008210ac03f401b802600fc045810101ae1d541cc81468027004c03580dc8027028c00d804100262a8a035c01b007e04ac541812506ea01aa051c01b01462af206ec01b007e02940e080ef0d4207f468c40a3807e02940e080a301de344a051c01b007e02a45518287157e01d405282c7150619a41648a7501d21d6c8284049807e02940e082328037012400d409f882e323200dc1af007e02942d5804101ea02bc619801b1722027c0518c28813f00fc0528129013e1d5406b879f07420e6408140a3807e02940518d12816f10ac07f88710002097a051c0b7035e010401f80a50b5607045c980a31e3204540a7831f044a017e0378c8c803702bc02f80af186606bc020803f014a24a45e4801b02361df43ab80e9058a2d1205bc0af0e4502a601f80a50b5603d2049c2811b5102462668644807f03740578c2d007e1c343dd403f98c602a401f8091007e02dc071803f0126093c61640b781ba02dc5d188fb017903d61bb888e816f070407780f48153)) (q (ReplayFast.packedGroup 5 0x3c1c081e9050a0a1c1658111003e054c08e83711bdd00060048013001a061c159800102d20054010802f015e050a010c0110026006e34f8034802b003c00a930300ae36fa00ad30b001d004e0c380210002000c01180110042004c35d800d0012061c01486df005600b400a812d05c6206487381490d0e006a016c517053e01f4041802d0196135a016c4430dde05ec225402b827e0db2011c009050e002405781870042004400480130002081c35d85170102008c22386f307020fb47a587e7048e0d22010c01300421054014c2870011008e1438f3a8043000c008800900261bd41f686bb001a061c14382e10dbe3e44981867302d2402400a851b00b220641b6814906c600e400dc15502a633e2009c01b0026004401a847504220e4a009c011001a061c33990090026016200dc011079211d401a4011801a061c0468257048e004400d834f07b2114a00dc18707b200240c3808d0592157c001800d0012061c04682c9041900460c3800d07b2003e2708003087500360068187011a00240108352801b00240068011005608941b48187059201a2006c00d00120da401b801b05da061c00880811e960d4c143803508f611fc34f800f00b2406c10388ab0d3a4802006c00906d200dc00d82ed030e00440408f4b06e20d4c143802324e2314c01a800d08f601648fb82cb07023a5467440118046002401b82870036061c1a988af245e00cc0088f9707e203549368369114e0dc41768c53006a01dc00692f31f320b1c74a8029066e33a2008c18700120d4c917803305660da4453801b05da0a1c01b8023002200d429a8e9b25e6406c900401b80120da41a98287030e006c016808d245e089403d8f991f2e002c1638e6100622cf2016c00906a6061c010800906d2006c0158187044a45541a982c9049500ae86180cd00120d4c0c392df0066010c01e8104804700241a98187019a0084046401b80120da41a98187053e006c1e58023070e09448f1800b011201c428b8083013a01e2011c00907e203541b481870002229c93682fd1f31006e0048353050e00dc0c38c0f00363e5c0b182c70241006e0048353006e49c41658009050e00dc343886102ae337a009c47b0069004614f818502d61b8428c8446801f3d2c04d8534801b116c10e83df07910026006800900210036004806f001e061c0dd872316920f741fe8a25072232aa004c00f030e00245a480470e4628941c8813d086a1bd43508df5004637c2004c72300260024007800d15460ddc0c3801b150635f415e8dad03fa023c1e3806c803709dc0d2819c801b004c2568009030e2a8c1bb800d00ce000400d80df156a) (ReplayFast.packedGroup 4 0x7000a002400180bf0012045c0004007800a475c001800725fa0002004c003000e059400040058006001c85d80008007001400480030016000437a8025024636c40e186930dd6009c625400b800e0c840004009835e001a001c0010006001c0618005000200d40038321050a009402182f709b5000e0028722800300d40048285000a000c00381af15fa29a4583806b000100260018007006a2c740498061026d00060008003001201040d790d114d1002600191af1a022b3c202836b15ea00040018041035e29a458e8139110a0e74099400780020102002c0ed00030014000800908223a4a002c00b000a001c0008009003a0642003c009000a00040034005801202bc0048005082235f2005c00100bd0016001800500120a1c1bc8371181a2bcc52e8ac3015a0b2c569400580120a1c0008187006e0da4006800b1e9603340028017076a033c00784110915003e0788018801b0034005c00906d204241a9805b0002061c00e800b0301003600483f1030e0a7c06d8063001a0394287400d801200dc0c383691e9600141f880db06a6194c082864b059202ca000c0130022006c008800100fa004c0068187001e40240848ed5070a14742188471005a0f22007c0350006004423f801300020024006847b070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26769 : (runProg 6 (evenMask 217) (s26769,get4 s26769 0) p26769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h72 h80 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s26769 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R Z4936 u63 63) u127 127),Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5638,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z7745,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z183,Z4114,Z183,Z183⟩,⟨(R Z1119 u24 24),(R Z5098 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z6779 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2781 u120 120)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4509 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,(R (R Z5276 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2045,Z7057,Z2045,Z2045⟩,(R u60 Z3061 60)⟩,⟨⟨Z562,(R Z4770 u72 72),Z562,Z562⟩,⟨Z1444,Z5441,Z1444,Z1444⟩,⟨(R u45 Z2332 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z4977,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5701 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4176 u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1160,Z5146,Z1160,Z1160⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z4587 u63 63) u127 127),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1370,Z5318,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z7120,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4809 u72 72) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R Z5486 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z1015 u24 24),(R Z5030 u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1791,(R (R Z5788 u63 63) u127 127),Z1791,Z1791⟩,Z2670⟩,⟨⟨Z283,Z4254,Z283,Z283⟩,⟨Z1187,Z5194,Z1187,Z1187⟩,⟨Z1963,Z6853,Z1963,Z1963⟩,(R u113 Z2939 113)⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,Z5358,Z1402,Z1402⟩,⟨Z2209,(R (R Z7274 u44 44) u108 108),Z2209,Z2209⟩,Z3335⟩,⟨⟨Z724,(R Z4840 u72 72),Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z5528 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7494 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4020 u72 72) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z5064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1831,Z1831⟩,Z2736⟩,⟨⟨Z315,Z4378,Z315,Z315⟩,⟨(R u93 Z1281 93),Z5220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2000,(R (R Z6943 u16 16) u80 80),Z2000,Z2000⟩,(R Z2994 u124 124)⟩,⟨⟨Z543,(R Z4735 u72 72),Z543,Z543⟩,⟨Z1421,(R (R Z5407 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u45 Z2297 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5582 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z7689,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4946,Z941,Z941⟩,⟨(R u128 Z1639 128),(R (R Z5646 u63 63) u127 127),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2557 113),(R (R Z7752 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4120 u63 63) u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1125 88),(R Z5107 u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1869 u108 108),(R (R Z6784 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4514,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z5286 u103 103),Z1348,Z1348⟩,⟨Z2049,(R (R Z7068 u16 16) u80 80),Z2049,Z2049⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z567,(R (R Z4780 u72 72) u120 120),Z567,Z567⟩,⟨Z1451,Z5452,Z1451,Z1451⟩,⟨(R u45 Z2339 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,Z4985,Z991,Z991⟩,⟨(R Z1737 u42 42),(R (R Z5724 u63 63) u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2616 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z251,(R (R Z4187 u63 63) u127 127),Z251,Z251⟩,⟨(R Z1171 u24 24),Z5159,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1945,Z6830,Z1945,Z1945⟩,Z2843⟩,⟨⟨Z491,Z4602,Z491,Z491⟩,⟨Z1384,Z5325,Z1384,Z1384⟩,⟨(R u106 Z2179 106),(R (R Z7145 u44 44) u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4815 u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1022 88),Z5042,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1813 u103 103),(R Z5803 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2678 u124 124)⟩,⟨⟨Z293,(R Z4300 u120 120),Z293,Z293⟩,⟨(R u88 Z1232 88),Z5202,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1971,(R (R Z6863 u44 44) u108 108),Z1971,Z1971⟩,(R u60 Z2950 60)⟩,⟨⟨Z516,(R (R Z4692 u63 63) u127 127),Z516,Z516⟩,⟨Z1407,(R Z5378 u120 120),Z1407,Z1407⟩,⟨(R Z2213 u44 44),(R (R Z7298 u16 16) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3351⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4857 u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨Z146,(R Z4041 u72 72),Z146,Z146⟩,⟨(R u93 Z1070 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1843 u44 44),(R (R (R Z5859 u63 63) u120 120) u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2749⟩,⟨⟨(R Z347 u72 72),(R (R Z4419 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5231 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,(R (R Z6985 u44 44) u108 108),Z2032,Z2032⟩,(R u60 Z3007 60)⟩,⟨⟨Z547,(R (R Z4743 u72 72) u103 103),Z547,Z547⟩,⟨Z1425,(R Z5413 u120 120),Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3439⟩,⟨⟨Z906,(R (R Z4899 u72 72) u120 120),Z906,Z906⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R (R Z7705 u44 44) u108 108),Z2522,Z2522⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z4952,Z960,Z960⟩,⟨(R u128 (R u88 Z1650 88) 128),(R (R Z5662 u63 63) u127 127),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨(R u49 Z2586 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4132,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z5118,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1879 45),(R (R Z6788 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2793⟩,⟨⟨(R Z455 u77 77),Z4530,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1355,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1355,Z1355⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7074 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z586 u16 16),(R Z4794 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z5463 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2359 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z4997,Z998,Z998⟩,⟨(R u106 Z1752 106),(R (R Z5746 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u60 Z2633 60)⟩,⟨⟨Z261,Z4210,Z261,Z261⟩,⟨(R u88 Z1177 88),(R (R Z5168 u103 103) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1950,Z6839,Z1950,Z1950⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z497,(R (R Z4618 u63 63) u127 127),Z497,Z497⟩,⟨Z1390,Z5338,Z1390,Z1390⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z7154 u44 44) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3320⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4824 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),(R Z5047 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1818,(R (R Z5810 u63 63) u127 127),Z1818,Z1818⟩,(R Z2705 u61 61)⟩,⟨⟨(R Z297 u72 72),Z4313,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5208,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1975,(R (R Z6886 u16 16) u80 80),Z1975,Z1975⟩,(R Z2971 u42 42)⟩,⟨⟨Z522,(R Z4716 u120 120),Z522,Z522⟩,⟨Z1411,Z5385,Z1411,Z1411⟩,⟨Z2231,Z7351,Z2231,Z2231⟩,Z3372⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z4867 u63 63) u72 72) u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),(R Z5560 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z7583,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩⟩,⟨⟨⟨Z160,(R (R (R Z4046 u63 63) u72 72) u127 127),Z160,Z160⟩,⟨(R u93 Z1083 93),Z5077,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R (R Z5868 u63 63) u127 127),Z1848,Z1848⟩,Z2759⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4452,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1317,(R Z5239 u103 103),Z1317,Z1317⟩,⟨Z2036,(R (R Z7002 u44 44) u108 108),Z2036,Z2036⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z554,(R Z4751 u72 72),Z554,Z554⟩,⟨(R u60 Z1429 60),Z5419,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨Z921,Z4907,Z921,Z921⟩,⟨(R u93 Z1582 93),(R Z5613 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R Z7714 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z4967,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5136,Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6795,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2813 u63 63)⟩,⟨⟨Z471,(R (R Z4550 u63 63) u127 127),Z471,Z471⟩,⟨Z1359,(R (R Z5306 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z593,(R Z4801 u72 72),Z593,Z593⟩,⟨(R u29 Z1468 29),(R Z5473 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R Z5021 u103 103),Z1005,Z1005⟩,⟨Z1761,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1761,Z1761⟩,Z2647⟩,⟨⟨Z267,Z4248,Z267,Z267⟩,⟨(R u88 Z1181 88),Z5185,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1956,Z6845,Z1956,Z1956⟩,(R Z2916 u61 61)⟩,⟨⟨(R u106 Z501 106),(R (R Z4635 u103 103) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1395,(R Z5344 u103 103),Z1395,Z1395⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7197 u16 16) u80 80),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3327⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4834 u72 72) u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5522,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7480 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4005 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1033 88),Z5057,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1824,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1824,Z1824⟩,(R u113 Z2719 113)⟩,⟨⟨Z305,Z4364,Z305,Z305⟩,⟨(R u29 Z1255 29),Z5213,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R (R Z6935 u16 16) u80 80),Z1987,Z1987⟩,(R u106 Z2989 106)⟩,⟨⟨Z531,(R (R Z4730 u63 63) u127 127),Z531,Z531⟩,⟨Z1416,(R (R Z5393 u103 103) u120 120),Z1416,Z1416⟩,⟨(R Z2237 u108 108),(R (R Z7398 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3665⟩⟩,⟨⟨⟨Z175,Z4062,Z175,Z175⟩,⟨Z1114,Z5089,Z1114,Z1114⟩,⟨Z1856,(R (R Z6733 u16 16) u80 80),Z1856,Z1856⟩,Z2777⟩,⟨⟨Z366,(R (R Z4466 u63 63) u127 127),Z366,Z366⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨Z2040,(R (R Z7017 u44 44) u108 108),Z2040,Z2040⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z558,(R Z4757 u72 72),Z558,Z558⟩,⟨(R u60 Z1433 60),(R (R Z5430 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩,⟨⟨Z927,Z4923,Z927,Z927⟩,⟨(R Z1604 u127 127),(R (R Z5624 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z4937,Z933,Z933⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5639 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,(R (R Z4117 u63 63) u127 127),Z187,Z187⟩,⟨(R Z1121 u24 24),(R (R Z5101 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z6780 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2782 u120 120)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4510 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1342,(R Z5281 u120 120),Z1342,Z1342⟩,⟨Z2046,Z7060,Z2046,Z2046⟩,(R u60 Z3067 60)⟩,⟨⟨Z563,(R Z4773 u72 72),Z563,Z563⟩,⟨Z1445,(R (R Z5442 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2333 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R (R Z4978 u63 63) u127 127),Z986,Z986⟩,⟨Z1712,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4184,Z247,Z247⟩,⟨Z1161,(R (R Z5147 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1936,(R (R Z6811 u44 44) u108 108),Z1936,Z1936⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z486,(R (R Z4588 u63 63) u127 127),Z486,Z486⟩,⟨Z1374,Z5321,Z1374,Z1374⟩,⟨(R u106 Z2170 106),(R (R Z7121 u44 44) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4811 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),(R Z5031 u103 103),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1799,(R Z5791 u103 103),Z1799,Z1799⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z290,Z4260,Z290,Z290⟩,⟨Z1200,Z5195,Z1200,Z1200⟩,⟨Z1966,(R (R Z6856 u44 44) u108 108),Z1966,Z1966⟩,(R Z2942 u125 125)⟩,⟨⟨Z506,(R (R (R Z4648 u63 63) u103 103) u127 127),Z506,Z506⟩,⟨Z1403,(R (R Z5362 u63 63) u127 127),Z1403,Z1403⟩,⟨(R Z2210 u44 44),Z7281,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3337⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4847 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),Z5530,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u128 Z2469 128),Z7495,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1051 29),(R Z5065 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1834,Z1834⟩,Z2737⟩,⟨⟨Z320,(R Z4408 u120 120),Z320,Z320⟩,⟨(R u93 Z1286 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,(R (R Z6952 u44 44) u108 108),Z2001,Z2001⟩,Z2999⟩,⟨⟨Z544,(R Z4736 u72 72),Z544,Z544⟩,⟨(R u60 Z1422 60),(R Z5408 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2298 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4894 u72 72) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4947,Z954,Z954⟩,⟨(R u128 (R u88 Z1641 88) 128),(R Z5648 u120 120),(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,⟨(R u113 Z2558 113),Z7757,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z4122,Z191,Z191⟩,⟨Z1128,(R Z5111 u120 120),Z1128,Z1128⟩,⟨(R Z1870 u108 108),(R (R Z6785 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2787⟩,⟨⟨(R u65 Z440 65),Z4519,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z5287 u103 103),Z1349,Z1349⟩,⟨Z2050,(R (R Z7069 u16 16) u80 80),Z2050,Z2050⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z568,(R Z4782 u72 72),Z568,Z568⟩,⟨Z1453,(R (R Z5453 u63 63) u127 127),Z1453,Z1453⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7445 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4986,Z992,Z992⟩,⟨(R u106 Z1749 106),(R (R Z5728 u103 103) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2617 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z255,(R (R Z4188 u63 63) u127 127),Z255,Z255⟩,⟨(R Z1172 u24 24),Z5160,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,(R (R Z6832 u44 44) u108 108),Z1946,Z1946⟩,Z2852⟩,⟨⟨(R u106 Z492 106),Z4604,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1385,(R (R Z5326 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u106 Z2180 106),Z7147,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3317⟩,⟨⟨Z671,(R Z4816 u72 72),Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z5499 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1023,(R Z5043 u120 120),Z1023,Z1023⟩,⟨(R Z1814 u103 103),(R (R Z5806 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R Z294 u72 72),(R (R Z4309 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1238 88),Z5203,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1972,(R (R Z6865 u44 44) u108 108),Z1972,Z1972⟩,(R u60 Z2957 60)⟩,⟨⟨Z517,(R (R Z4706 u63 63) u127 127),Z517,Z517⟩,⟨Z1408,Z5380,Z1408,Z1408⟩,⟨(R Z2214 u44 44),(R (R Z7299 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3352⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z4858 u63 63) u72 72) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z7555,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨Z152,(R Z4043 u72 72),Z152,Z152⟩,⟨(R u93 Z1076 93),Z5073,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u44 44),(R (R Z5862 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2750⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4420 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1304,Z5233,Z1304,Z1304⟩,⟨Z2033,Z6990,Z2033,Z2033⟩,(R u60 Z3009 60)⟩,⟨⟨Z548,(R Z4746 u72 72),Z548,Z548⟩,⟨(R u60 Z1426 60),(R (R (R Z5414 u63 63) u120 120) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3451⟩,⟨⟨Z907,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z907,Z907⟩,⟨(R u29 Z1567 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z7707,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4960,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5671 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4134,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u88 Z1135 88),Z5122,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 Z1880 45),(R (R Z6790 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2794⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨Z1356,(R Z5299 u120 120),Z1356,Z1356⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z4798 u63 63) u72 72) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1463 u124 124),(R Z5469 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R (R Z5001 u63 63) u127 127),Z999,Z999⟩,⟨(R u106 Z1753 106),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u60 Z2639 60)⟩,⟨⟨Z262,Z4218,Z262,Z262⟩,⟨(R u88 Z1178 88),(R Z5170 u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1951,Z6840,Z1951,Z1951⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u106 Z498 106),(R (R Z4619 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1392,(R (R Z5339 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z7156 u44 44) u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3321⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R Z4825 u63 63) u72 72) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5508 u63 63) u127 127),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7474 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3984 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1028 88),(R (R Z5050 u63 63) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1819,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1819,Z1819⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z299 u72 72),Z4318,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5209,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1976,(R (R Z6910 u44 44) u108 108),Z1976,Z1976⟩,(R u106 Z2978 106)⟩,⟨⟨Z524,(R (R (R Z4717 u63 63) u120 120) u127 127),Z524,Z524⟩,⟨Z1412,Z5388,Z1412,Z1412⟩,⟨Z2232,(R (R Z7355 u44 44) u108 108),Z2232,Z2232⟩,Z3392⟩,⟨⟨(R Z776 u77 77),(R Z4871 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),(R Z5561 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z7586,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649⟩⟩,⟨⟨⟨Z161,(R (R (R Z4047 u63 63) u72 72) u127 127),Z161,Z161⟩,⟨(R u93 Z1088 93),Z5083,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1850,Z1850⟩,Z2768⟩,⟨⟨Z354,(R Z4454 u120 120),Z354,Z354⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨Z2037,(R (R Z7009 u44 44) u108 108),Z2037,Z2037⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z555,(R Z4753 u72 72),Z555,Z555⟩,⟨Z1430,Z5420,Z1430,Z1430⟩,⟨(R u109 Z2315 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨Z923,(R Z4913 u103 103),Z923,Z923⟩,⟨(R u93 Z1590 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z7715 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z4973,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5697 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4158 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5137 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6797,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z473,(R (R Z4551 u63 63) u127 127),Z473,Z473⟩,⟨Z1360,(R Z5308 u120 120),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7079 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u128 Z3197 128)⟩,⟨⟨Z599,(R Z4802 u72 72),Z599,Z599⟩,⟨(R u29 Z1469 29),Z5476,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z5023,Z1009,Z1009⟩,⟨Z1765,(R (R Z5778 u63 63) u127 127),Z1765,Z1765⟩,(R u60 Z2648 60)⟩,⟨⟨Z270,(R (R Z4250 u63 63) u127 127),Z270,Z270⟩,⟨(R u88 Z1183 88),(R (R Z5186 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1957,Z6848,Z1957,Z1957⟩,(R u113 Z2921 113)⟩,⟨⟨Z502,(R (R Z4636 u103 103) u120 120),Z502,Z502⟩,⟨Z1396,Z5350,Z1396,Z1396⟩,⟨Z2189,(R (R Z7198 u16 16) u80 80),Z2189,Z2189⟩,Z3328⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4836 u72 72),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5523,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4007 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1034 88),Z5058,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1825,(R (R Z5828 u103 103) u120 120),Z1825,Z1825⟩,(R u113 Z2726 113)⟩,⟨⟨Z308,(R (R Z4366 u63 63) u127 127),Z308,Z308⟩,⟨(R u29 Z1267 29),(R Z5214 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,(R (R Z6938 u16 16) u80 80),Z1996,Z1996⟩,Z2990⟩,⟨⟨Z539,(R (R Z4731 u63 63) u127 127),Z539,Z539⟩,⟨(R u60 Z1417 60),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2238 u108 108),(R (R Z7400 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4878 u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5573 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R (R Z7615 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩⟩,⟨⟨⟨Z176,Z4070,Z176,Z176⟩,⟨(R Z1116 u24 24),Z5090,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,(R (R Z6749 u16 16) u80 80),Z1857,Z1857⟩,Z2778⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4467 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1329,Z5266,Z1329,Z1329⟩,⟨Z2042,(R (R Z7020 u44 44) u108 108),Z2042,Z2042⟩,(R Z3051 u127 127)⟩,⟨⟨Z559,(R Z4766 u72 72),Z559,Z559⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7436 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3463⟩,⟨⟨Z929,(R Z4929 u103 103),Z929,Z929⟩,⟨Z1606,(R Z5626 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7735,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z4939,Z934,Z934⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5642 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4118 u63 63) u127 127),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1122 88),Z5103,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,(R (R Z6782 u16 16) u80 80),Z1867,Z1867⟩,(R Z2783 u120 120)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4511 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1343,Z5283,Z1343,Z1343⟩,⟨Z2047,(R (R Z7061 u44 44) u108 108),Z2047,Z2047⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z564,(R Z4774 u72 72),Z564,Z564⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨(R u45 Z2337 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z4979,Z988,Z988⟩,⟨Z1735,(R (R Z5707 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,(R (R Z4185 u63 63) u127 127),Z249,Z249⟩,⟨Z1167,(R (R Z5156 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1937,Z6812,Z1937,Z1937⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z488,(R Z4591 u103 103),Z488,Z488⟩,⟨Z1381,Z5322,Z1381,Z1381⟩,⟨(R u106 Z2171 106),(R (R Z7138 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5494,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2386 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1020 88),(R (R Z5032 u103 103) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1800,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1800,Z1800⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z291,Z4278,Z291,Z291⟩,⟨(R u88 Z1228 88),Z5199,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1967,Z6857,Z1967,Z1967⟩,Z2946⟩,⟨⟨Z512,(R (R Z4689 u63 63) u127 127),Z512,Z512⟩,⟨Z1404,(R (R Z5372 u63 63) u127 127),Z1404,Z1404⟩,⟨(R Z2211 u44 44),(R (R Z7294 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3339⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4848 u63 63) u72 72) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u128 Z2475 128),(R (R Z7515 u44 44) u108 108),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4035 u72 72) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),(R Z5069 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,(R Z5853 u120 120),Z1837,Z1837⟩,Z2746⟩,⟨⟨Z340,(R (R Z4417 u63 63) u127 127),Z340,Z340⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2002,(R (R Z6964 u44 44) u108 108),Z2002,Z2002⟩,(R u60 Z3002 60)⟩,⟨⟨Z545,(R Z4737 u72 72),Z545,Z545⟩,⟨(R u60 Z1423 60),Z5410,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨Z883,(R Z4896 u72 72),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z7695,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,(R Z4948 u120 120),Z957,Z957⟩,⟨(R u88 Z1643 88),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2576 49),(R (R Z7769 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z192 u72 72),Z4124,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1132 88),Z5113,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1871,Z1871⟩,Z2790⟩,⟨⟨(R u65 Z441 65),(R Z4522 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R (R Z5288 u103 103) u120 120),Z1353,Z1353⟩,⟨Z2067,(R (R Z7071 u16 16) u80 80),Z2067,Z2067⟩,Z3158⟩,⟨⟨Z573,(R (R (R Z4783 u63 63) u72 72) u127 127),Z573,Z573⟩,⟨Z1456,Z5455,Z1456,Z1456⟩,⟨(R u109 Z2357 109),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,(R (R Z4990 u63 63) u127 127),Z993,Z993⟩,⟨Z1750,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1750,Z1750⟩,⟨Z2626,(R (R Z7828 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z256,Z4200,Z256,Z256⟩,⟨(R Z1173 u24 24),(R (R Z5164 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1947,Z6833,Z1947,Z1947⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u106 Z495 106),(R Z4607 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,Z5328,Z1388,Z1388⟩,⟨(R u106 Z2182 106),Z7148,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3318⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4820 u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5501,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1024,Z5045,Z1024,Z1024⟩,⟨Z1815,(R Z5807 u120 120),Z1815,Z1815⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R Z295 u72 72),(R (R Z4310 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5204 u120 120),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1973,(R (R Z6867 u44 44) u108 108),Z1973,Z1973⟩,(R u60 Z2959 60)⟩,⟨⟨Z518,(R (R Z4707 u63 63) u127 127),Z518,Z518⟩,⟨Z1409,(R (R Z5381 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2229,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z2229,Z2229⟩,Z3357⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4860 u72 72) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5555 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩⟩,⟨⟨⟨Z158,(R Z4044 u72 72),Z158,Z158⟩,⟨(R u93 Z1077 93),Z5074,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R Z5864 u120 120),Z1845,Z1845⟩,Z2754⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4426,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R (R Z5234 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2034,(R (R Z6994 u44 44) u108 108),Z2034,Z2034⟩,Z3041⟩,⟨⟨Z550,(R (R Z4747 u72 72) u120 120),Z550,Z550⟩,⟨Z1427,(R (R Z5417 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3452⟩,⟨⟨Z908,(R (R (R Z4903 u63 63) u72 72) u127 127),Z908,Z908⟩,⟨(R u93 Z1580 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z7712 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,Z4961,Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5676 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7778 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1136 88),(R (R Z5126 u63 63) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z1885 45),(R (R Z6791 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2797⟩,⟨⟨Z462,(R Z4538 u120 120),Z462,Z462⟩,⟨Z1357,(R (R Z5302 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2083,(R (R Z7076 u16 16) u80 80),Z2083,Z2083⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4799 u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1464 u124 124),Z5471,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R (R Z5011 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u106 Z1755 106),(R (R Z5752 u63 63) u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u60 Z2645 60)⟩,⟨⟨Z263,(R Z4224 u103 103),Z263,Z263⟩,⟨(R u88 Z1179 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1953,(R (R Z6841 u44 44) u108 108),Z1953,Z1953⟩,(R u49 Z2908 49)⟩,⟨⟨Z499,(R (R Z4620 u63 63) u127 127),Z499,Z499⟩,⟨Z1393,Z5341,Z1393,Z1393⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7191 u16 16) u80 80),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3323⟩,⟨⟨Z714,(R Z4829 u72 72),Z714,Z714⟩,⟨Z1500,(R (R Z5520 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2435,(R (R Z7476 u16 16) u80 80),Z2435,Z2435⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3989 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1031,Z1031⟩,⟨Z1821,(R (R Z5816 u63 63) u127 127),Z1821,Z1821⟩,(R u113 Z2713 113)⟩,⟨⟨Z300,Z4325,Z300,Z300⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5211,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1983,(R (R Z6932 u16 16) u80 80),Z1983,Z1983⟩,Z2979⟩,⟨⟨Z525,(R (R (R Z4719 u63 63) u120 120) u127 127),Z525,Z525⟩,⟨Z1413,(R (R Z5389 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2235,(R (R Z7370 u44 44) u108 108),Z2235,Z2235⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u72 72) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5562 u103 103) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩⟩,⟨⟨⟨Z164,(R (R (R Z4048 u63 63) u72 72) u127 127),Z164,Z164⟩,⟨Z1091,(R (R Z5087 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1851,(R (R Z6716 u16 16) u80 80),Z1851,Z1851⟩,Z2769⟩,⟨⟨Z357,(R Z4455 u120 120),Z357,Z357⟩,⟨Z1322,(R (R Z5246 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2038,Z7011,Z2038,Z2038⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z556,(R Z4754 u72 72),Z556,Z556⟩,⟨(R u60 Z1431 60),(R Z5427 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨Z924,Z4916,Z924,Z924⟩,⟨(R u93 Z1591 93),(R Z5621 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R Z7716 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z4974,Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5698 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4159 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5138,Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R (R Z6799 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z476,(R (R Z4552 u63 63) u127 127),Z476,Z476⟩,⟨Z1368,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3209 u125 125)⟩,⟨⟨Z605,(R Z4804 u72 72),Z605,Z605⟩,⟨(R u29 Z1470 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1010 u24 24),(R Z5025 u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1770,(R (R Z5782 u63 63) u127 127),Z1770,Z1770⟩,Z2651⟩,⟨⟨Z281,(R (R Z4251 u63 63) u127 127),Z281,Z281⟩,⟨(R u88 Z1184 88),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,(R (R Z6849 u44 44) u108 108),Z1960,Z1960⟩,(R u113 Z2928 113)⟩,⟨⟨(R u106 Z503 106),(R Z4643 u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,(R (R Z5351 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2203,(R (R Z7199 u16 16) u80 80),Z2203,Z2203⟩,Z3331⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z4837 u63 63) u72 72) u127 127),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),(R Z5524 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7483 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4015 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z5060,Z1039,Z1039⟩,⟨Z1828,(R Z5830 u103 103),Z1828,Z1828⟩,(R Z2731 u125 125)⟩,⟨⟨Z309,(R (R Z4368 u63 63) u127 127),Z309,Z309⟩,⟨(R u29 Z1273 29),Z5216,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1998,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1998,Z1998⟩,(R u106 Z2991 106)⟩,⟨⟨Z541,(R (R Z4732 u63 63) u127 127),Z541,Z541⟩,⟨Z1419,Z5403,Z1419,Z1419⟩,⟨(R Z2239 u108 108),(R (R Z7403 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4879 u72 72) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,⟨(R Z1117 u24 24),Z5091,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R (R Z6764 u16 16) u80 80),Z1860,Z1860⟩,Z2779⟩,⟨⟨(R Z375 u16 16),(R (R Z4468 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1330,(R (R Z5267 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2043,Z7025,Z2043,Z2043⟩,(R u60 Z3054 60)⟩,⟨⟨Z560,(R (R (R Z4767 u63 63) u72 72) u127 127),Z560,Z560⟩,⟨Z1441,Z5438,Z1441,Z1441⟩,⟨Z2329,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z2329,Z2329⟩,Z3464⟩,⟨⟨Z930,Z4931,Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5628 u103 103) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),Z7738,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4941,Z936,Z936⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5643 u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4119 u63 63) u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1124 88),Z5104,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1868 u108 108),(R (R Z6783 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z408 1),(R (R Z4512 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R (R Z5284 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2048,Z7062,Z2048,Z2048⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z565,(R Z4775 u72 72),Z565,Z565⟩,⟨Z1450,Z5445,Z1450,Z1450⟩,⟨(R u45 Z2338 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4980,Z989,Z989⟩,⟨(R Z1736 u42 42),(R (R Z5716 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2615 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z250,(R (R Z4186 u63 63) u127 127),Z250,Z250⟩,⟨(R Z1169 u24 24),(R Z5157 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,Z6813,Z1943,Z1943⟩,Z2841⟩,⟨⟨(R u106 Z489 106),(R Z4592 u103 103),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1383,(R Z5323 u120 120),Z1383,Z1383⟩,⟨(R u106 Z2172 106),Z7141,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4814 u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R Z5495 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R (R Z7466 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1021 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1812 u103 103),Z5802,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2677 u120 120)⟩,⟨⟨Z292,Z4296,Z292,Z292⟩,⟨(R u88 Z1229 88),(R Z5200 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1968,Z6860,Z1968,Z1968⟩,(R u60 Z2947 60)⟩,⟨⟨Z513,(R (R Z4691 u63 63) u127 127),Z513,Z513⟩,⟨Z1406,Z5377,Z1406,Z1406⟩,⟨(R Z2212 u44 44),(R (R Z7296 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3341⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4850 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5540,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7516,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3618⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u72 72) u120 120),Z141,Z141⟩,⟨Z1065,Z5071,Z1065,Z1065⟩,⟨(R Z1839 u44 44),(R (R Z5856 u63 63) u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2748⟩,⟨⟨Z343,(R (R Z4418 u63 63) u127 127),Z343,Z343⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6984,Z2030,Z2030⟩,(R u60 Z3003 60)⟩,⟨⟨Z546,(R Z4741 u72 72),Z546,Z546⟩,⟨Z1424,(R (R Z5411 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u45 Z2302 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3437⟩,⟨⟨Z894,(R (R (R Z4897 u63 63) u72 72) u127 127),Z894,Z894⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,(R (R Z4951 u63 63) u127 127),Z959,Z959⟩,⟨(R u128 (R u88 Z1647 88) 128),(R (R Z5652 u63 63) u127 127),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,⟨(R u49 Z2579 49),Z7773,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z193 u72 72),Z4126,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z5114 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1873 45),(R (R Z6787 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2791⟩,⟨⟨(R u65 Z446 65),(R Z4523 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R Z5290 u103 103),Z1354,Z1354⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7073 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z579,(R Z4786 u72 72),Z579,Z579⟩,⟨(R Z1461 u124 124),Z5462,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2358 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,Z4991,Z997,Z997⟩,⟨Z1751,(R (R Z5742 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2628,(R (R Z7830 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z258,Z4202,Z258,Z258⟩,⟨(R u88 Z1175 88),(R Z5166 u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1948,Z6834,Z1948,Z1948⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z496,(R Z4608 u120 120),Z496,Z496⟩,⟨Z1389,(R Z5332 u103 103),Z1389,Z1389⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7152 u44 44) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3319⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4822 u72 72) u120 120),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1026 88),(R (R Z5046 u63 63) u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1817 u103 103),Z5809,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z296 u72 72),(R (R Z4312 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z5207 u63 63) u127 127),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1974,Z6869,Z1974,Z1974⟩,(R u60 Z2961 60)⟩,⟨⟨Z519,(R (R Z4708 u63 63) u127 127),Z519,Z519⟩,⟨Z1410,Z5384,Z1410,Z1410⟩,⟨Z2230,(R (R Z7346 u44 44) u108 108),Z2230,Z2230⟩,Z3363⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4864 u72 72) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z7582,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩⟩,⟨⟨⟨Z159,(R (R (R Z4045 u63 63) u72 72) u127 127),Z159,Z159⟩,⟨(R u93 Z1082 93),Z5075,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1847,Z1847⟩,Z2755⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4430,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1315,Z5238,Z1315,Z1315⟩,⟨Z2035,Z6998,Z2035,Z2035⟩,Z3045⟩,⟨⟨Z551,(R (R (R Z4750 u63 63) u72 72) u127 127),Z551,Z551⟩,⟨(R u60 Z1428 60),Z5418,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨Z920,Z4905,Z920,Z920⟩,⟨(R u93 Z1581 93),Z5611,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z7713 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z4965 u63 63) u127 127),Z971,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5679 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7780 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),Z5127,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1894,Z6793,Z1894,Z1894⟩,(R Z2809 u63 63)⟩,⟨⟨Z465,Z4546,Z465,Z465⟩,⟨Z1358,(R Z5303 u120 120),Z1358,Z1358⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3183 u61 61)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4800 u72 72),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1465 u124 124),(R (R Z5472 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z5020 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u106 Z1756 106),(R (R Z5760 u63 63) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u60 Z2646 60)⟩,⟨⟨Z264,(R Z4240 u120 120),Z264,Z264⟩,⟨(R u88 Z1180 88),(R (R Z5182 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,Z6842,Z1954,Z1954⟩,(R u49 Z2913 49)⟩,⟨⟨(R u106 Z500 106),(R Z4628 u103 103),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1394,Z5343,Z1394,Z1394⟩,⟨(R u106 Z2187 106),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3325⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4830 u72 72) u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),Z5521,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7477 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1032 88),(R (R Z5056 u63 63) u127 127),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1822,(R Z5823 u103 103),Z1822,Z1822⟩,(R u113 Z2714 113)⟩,⟨⟨Z302,Z4362,Z302,Z302⟩,⟨Z1254,Z5212,Z1254,Z1254⟩,⟨Z1984,(R (R Z6933 u16 16) u80 80),Z1984,Z1984⟩,(R u106 Z2982 106)⟩,⟨⟨Z530,(R (R (R Z4720 u63 63) u120 120) u127 127),Z530,Z530⟩,⟨Z1414,(R Z5392 u103 103),Z1414,Z1414⟩,⟨(R Z2236 u108 108),(R (R Z7377 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5564 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩⟩,⟨⟨⟨Z165,Z4050,Z165,Z165⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨Z1854,Z6732,Z1854,Z1854⟩,Z2770⟩,⟨⟨Z360,Z4462,Z360,Z360⟩,⟨Z1327,(R (R Z5257 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2039,(R (R Z7016 u44 44) u108 108),Z2039,Z2039⟩,(R Z3049 u124 124)⟩,⟨⟨Z557,(R Z4755 u72 72),Z557,Z557⟩,⟨(R u60 Z1432 60),Z5429,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩,⟨⟨Z926,(R (R Z4920 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 Z1593 93),Z5623,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z7718,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z4975 u120 120),Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4174 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6800,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z483 u42 42),Z4582,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1369,(R (R Z5312 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z7091,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z612 u80 80),(R Z4808 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R Z7462 u16 16) u80 80),Z2382,Z2382⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),(R (R Z5028 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1788,(R (R (R Z5785 u63 63) u120 120) u127 127),Z1788,Z1788⟩,Z2664⟩,⟨⟨Z282,(R (R Z4252 u63 63) u127 127),Z282,Z282⟩,⟨Z1186,(R (R Z5192 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1962,Z6850,Z1962,Z1962⟩,(R u113 Z2934 113)⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨Z2204,Z7246,Z2204,Z2204⟩,Z3333⟩,⟨⟨(R Z722 u77 77),(R Z4838 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7490,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4019 u72 72) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5062,Z1042,Z1042⟩,⟨Z1830,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1830,Z1830⟩,Z2734⟩,⟨⟨Z310,Z4370,Z310,Z310⟩,⟨Z1278,(R Z5218 u120 120),Z1278,Z1278⟩,⟨Z1999,(R (R Z6941 u16 16) u80 80),Z1999,Z1999⟩,(R u106 Z2992 106)⟩,⟨⟨Z542,(R Z4734 u72 72),Z542,Z542⟩,⟨(R u60 Z1420 60),(R Z5404 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u108 108),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z5580 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z7618,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3677⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,⟨(R Z1118 u24 24),Z5097,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1863,(R (R Z6772 u44 44) u108 108),Z1863,Z1863⟩,Z2780⟩,⟨⟨(R Z376 u24 24),(R Z4500 u120 120),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1336,Z5271,Z1336,Z1336⟩,⟨Z2044,(R (R Z7053 u16 16) u80 80),Z2044,Z2044⟩,(R u60 Z3056 60)⟩,⟨⟨Z561,(R Z4769 u72 72),Z561,Z561⟩,⟨Z1442,(R Z5439 u120 120),Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465⟩,⟨⟨Z931,Z4932,Z931,Z931⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5631 u63 63) u103 103) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26769 ok26769)
