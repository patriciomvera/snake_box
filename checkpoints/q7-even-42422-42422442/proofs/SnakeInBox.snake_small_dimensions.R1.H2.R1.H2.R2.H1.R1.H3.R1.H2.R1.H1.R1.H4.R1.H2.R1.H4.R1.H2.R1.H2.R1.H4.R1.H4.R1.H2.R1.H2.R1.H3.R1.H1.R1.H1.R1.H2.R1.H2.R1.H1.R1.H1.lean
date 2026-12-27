import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050138345532) (lf 1130531059751780372) (lf 57349)) (node (lf 7046766601) (lf 1144000075715338268) (lf 91270471270436) (lf 7046766601)) (node (lf 98531217821732469624815622) (lf 16643981352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 7822284272944942678060) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7305658333200028598407) (lf 3326245) (lf 1130533261190987832) (lf 7305658333200028598407)) (node (lf 925741) (lf 810743593928343587) (lf 130855172161606) (lf 925741)) (node (lf 100344827939109294114897932) (lf 117661166649416) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 1135006070465986612) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516339626131) (lf 3391835) (lf 16846274670) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 963880282359513160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 8855337961075482624028) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 62129722695761) (lf 139646433083468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15101075615) (lf 1335336) (lf 8707610877302113878028) (lf 15101075615)) (node (lf 12953559197) (lf 1117015863829921888) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 1135002771930857512) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260727) (lf 1130481581190922252) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 1071941933532561430) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1008895937332641822) (lf 135250937036836) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 139649520484396) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 7896017207143898185774) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 1130534361507938372) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 1135002774548742190) (lf 15972810840) (lf 64324987412517)) (node (lf 5436465229) (lf 15033172046) (lf 5436465229) (lf 5436465229)) (node (lf 68727060930605) (lf 8855301946572114755638) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447049751) (lf 3260771) (lf 6125057697579801018376) (lf 47832447049751)) (node (lf 66524816023593) (lf 131954482479180) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 9371720695450234617886) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1008923970718318670) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 12885450816) (lf 114358605185036) (lf 1351717)) (node (lf 4228243487) (lf 1144050657881211000) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1144019866924613672) (lf 6510338079) (lf 6510338079)) (node (lf 140204310421687) (lf 1130531059214909452) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 1107975678689460260) (lf 4630814725)) (node (lf 3154436111) (lf 10939367464) (lf 8560181064089500958776) (lf 3154436111)) (node (lf 114912455614661) (lf 12080218164) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 9298059828740921819182) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154370575) (lf 3342661) (lf 1130538759688732742) (lf 3154370575)) (node (lf 134702859493557) (lf 1008913530995081268) (lf 134702859493557) (lf 134702859493557)) (node (lf 16107962577) (lf 136354475212896) (lf 16107962577) (lf 16107962577)) (node (lf 1957999) (lf 9298059838636526469184) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 3277173) (lf 7305793433487435923464) (lf 963870385950048390)) (node (lf 1007679) (lf 131948912164931) (lf 1007679) (lf 1007679)) (node (lf 66526963769417) (lf 954849988058906654) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434676557187077582389300) (lf 9298276023513268551766) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 30239724216359) (lf 15033172035) (lf 7674674275065304383502) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 123155772080156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 117653516173352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 828747553117241358) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 1071947981182058534) (lf 1543626759)) (node (lf 1071961176664260750) (lf 900827139401121836) (lf 135252279214136) (lf 1071961176664260750)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 8855446057362144362542) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 663567) (lf 3457359) (lf 138005219033176) (lf 663567)) (node (lf 65424633258007) (lf 1144014371850010678) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972254741) (lf 7379472334386467536924) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 109956397891656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386137229) (lf 3506557) (lf 6051171644292049518604) (lf 103914386137229)) (node (lf 2056363) (lf 1117009263874179139) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 864785690750451752) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 891797947497889800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 22542605918217) (lf 17047249022) (lf 9076626827968315326484) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 131951999451166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942147) (lf 1144046255204073512) (lf 942147) (lf 942147)) (node (lf 136905708437688) (lf 10403037198) (lf 136905708437688) (lf 136905708437688))))) (node (node (node (node (lf 548871) (lf 1139548161054572732) (lf 16845537300) (lf 548871)) (node (lf 11745468587) (lf 783713201077731358) (lf 9002839860469435924516) (lf 11745468587)) (node (lf 127008023044231) (lf 98967589650476) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 900814488709169196) (lf 7047258181) (lf 7047258181))) (node (node (lf 9195012228) (lf 3309863) (lf 12349300792) (lf 9195012228)) (node (lf 925761) (lf 900827139535339566) (lf 13959364688) (lf 925761)) (node (lf 61028197556295) (lf 138551887888456) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960523) (lf 8855392017465150701620) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108525670533) (lf 3539291) (lf 16846340214) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1144024264971190339) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1116978477548535836) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 1008923970718318668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188507292) (lf 11543273516) (lf 7305793435686459179020) (lf 123158188507292)) (node (lf 16980091061) (lf 1144037459110920259) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1080962874132037672) (lf 8389369885) (lf 8389369885)) (node (lf 113038991888536552793096246) (lf 738675560435449868) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1597587) (lf 3195139) (lf 1130538756467507222) (lf 1597587)) (node (lf 103915460010125) (lf 1134993975838007326) (lf 108862791794726) (lf 103915460010125)) (node (lf 57729259986953) (lf 109962840309806) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7896026214343152943150) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 3350935) (lf 13154607172) (lf 5167751181)) (node (lf 64324987297813) (lf 1144021519413788718) (lf 134155988795496) (lf 64324987297813)) (node (lf 7583965263) (lf 17046683726) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091627) (lf 8855337975369133785142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777044238822162438) (lf 3211625) (lf 90169080578056) (lf 10256777044238822162438)) (node (lf 136901614297269) (lf 138549404860492) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 783713201681711134) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16309182643) (lf 1144037459110920270) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414891845003001860) (lf 1335372) (lf 127552744914956) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 86871887822876) (lf 12953575599) (lf 12953575599)) (node (lf 8523604047) (lf 1080973869248479272) (lf 8523604047) (lf 8523604047)) (node (lf 140204310192311) (lf 1130534357749841932) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 1130504672680280102) (lf 13221568645)) (node (lf 7449468943) (lf 117660831105064) (lf 8707800052675719594040) (lf 7449468943)) (node (lf 114912455614601) (lf 131953475846196) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 963865983540887598) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3260743) (lf 138002668650576) (lf 96217938911371)) (node (lf 134702322458773) (lf 1144013269854871604) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 138554572243056) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 1080969471202000960) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 253979) (lf 3277175) (lf 7674737322161552801800) (lf 253979)) (node (lf 1548467) (lf 138549404860494) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1116979577060179998) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 1130480481410842632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811120685952352403462) (lf 16107044931) (lf 936826793724870670) (lf 88859811120685952352403462)) (node (lf 565315) (lf 139648446742556) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 139646433083432) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077753) (lf 1130512367651176462) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 1130538757541249062) (lf 4764917767)) (node (lf 4362461229) (lf 107213927071788) (lf 114362363281476) (lf 4362461229)) (node (lf 44535388921925) (lf 12885524544) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 7896026217641687826484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1225023080049508360) (lf 3391829) (lf 2056280) (lf 1225023080049508360)) (node (lf 93696104730989123407855638) (lf 105558351306816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 8855247889082935050268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017710) (lf 1144024264971239496) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960965571011592206) (lf 3408255) (lf 7674485122781442850828) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 1135023667417153620) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 963864884028997672) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 137997836812296) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7046766631) (lf 819740898585133084) (lf 9932832788) (lf 7046766631)) (node (lf 125908377215173) (lf 11543085096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 783720898263105580) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 1130485979774369812) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 1130504671606538262) (lf 1138821)) (node (lf 15772016811) (lf 864777994370547742) (lf 108862657576996) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 11543347244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 1080958476085723180) (lf 7315693605) (lf 7315693605))) (node (node (lf 13422895238) (lf 3244337) (lf 936856485035114564) (lf 13422895238)) (node (lf 12282405043) (lf 107214061289518) (lf 127557308317776) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 14362001484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 9150548929844295155764) (lf 16040943819) (lf 16040943819))) (node (node (lf 954848892909928580) (lf 3440993) (lf 76974940848136) (lf 954848892909928580)) (node (lf 31339772813353) (lf 116559171977292) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426781003799) (lf 9371900838335818137628) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 1080987063388209228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 303139) (lf 11677491246) (lf 8707745985290935238668) (lf 303139)) (node (lf 1564735) (lf 1135039055815114819) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 963870381587218472) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538359) (lf 1130504670935449612) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 882795697320525860) (lf 1409359877)) (node (lf 1062952877763674276) (lf 94568939094056) (lf 11140792358) (lf 1062952877763674276)) (node (lf 57730333745221) (lf 117659421818926) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 864786791201767470) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3506497) (lf 138001997561926) (lf 774704907278172292)) (node (lf 101716973740197) (lf 98966985867316) (lf 134156391448686) (lf 101716973740197)) (node (lf 62128917192781) (lf 138552693194836) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 9150548930943806783542) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 3244397) (lf 8560036922513145774088) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 139646433067075) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106603593) (lf 9297942726354516951070) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329415253) (lf 9298122900026426048596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125905692565637) (lf 1597518) (lf 7674512145478718750734) (lf 125905692565637)) (node (lf 12819292319) (lf 98966515908636) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 5235114024) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968232630) (lf 16845471756) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 1130512369261789222) (lf 11074183301)) (node (lf 96218744414351) (lf 138551552344104) (lf 1044936275599753272) (lf 96218744414351)) (node (lf 128106595131529) (lf 105565330604086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1080959575597367342) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3375437) (lf 1130537660848177232) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 100060793167926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 139654889193596) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291535) (lf 1116998268757852224) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269899) (lf 3506553) (lf 1044909887320686600) (lf 1269899)) (node (lf 1564851) (lf 139651063988302) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 8855401012569777553438) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 698140414741495816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127005875298439) (lf 16643981379) (lf 127552879132686) (lf 127005875298439)) (node (lf 1614019) (lf 98966650126366) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1135023662652096552) (lf 843877) (lf 843877)) (node (lf 13872496543862660726840) (lf 1044920335231418382) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 891813891691561016) (lf 11208302727)) (node (lf 532527) (lf 1080971124496269356) (lf 127556503011396) (lf 532527)) (node (lf 59928820162629) (lf 123158187999296) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 7822284277342989189172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013707411) (lf 3359063) (lf 1130538761970434152) (lf 12013707411)) (node (lf 135802505339063) (lf 1008911876090257472) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 9150404801462079504412) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696983726) (lf 9150548940839411433544) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546511) (lf 3539327) (lf 7674512144379207122956) (lf 10671546511)) (node (lf 4094074925) (lf 1080981571400237142) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1144008871808172072) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 1071941932593037320) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825541157) (lf 85767007789084) (lf 101165136543766) (lf 3825541157)) (node (lf 954873085387358340) (lf 12885426216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990887) (lf 9371729710346070769708) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 828747553519894548) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 1130512368188047382) (lf 1138823)) (node (lf 3020201997) (lf 86866653634590) (lf 127554355527716) (lf 3020201997)) (node (lf 48933166964805) (lf 123156845821996) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 8855401020266358947884) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3359031) (lf 1130531062973005892) (lf 11476770955)) (node (lf 16308953267) (lf 1008901980485607470) (lf 134154378182736) (lf 16308953267)) (node (lf 1712209) (lf 16912449612) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 7379562420672666271798) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 954862087519248516) (lf 3539297) (lf 639585919782993928) (lf 954862087519248516)) (node (lf 66524279136297) (lf 123156241842252) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151126) (lf 9372080982320913285148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124957392) (lf 1135043453861691468) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1351843) (lf 12215148598) (lf 8707754992490189996044) (lf 1351843)) (node (lf 8523358271) (lf 1135043453861691459) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 105558351282216) (lf 1826911) (lf 1826911)) (node (lf 136905775440087) (lf 936833944040112140) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 1130531060825522212) (lf 2483134469)) (node (lf 1062952877763625100) (lf 107215269134376) (lf 7305793459875714990136) (lf 1062952877763625100)) (node (lf 48933703852041) (lf 138550143057966) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 9298023799943902789678) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 3195205) (lf 1130533262130511942) (lf 774704907278172292)) (node (lf 134702322573477) (lf 954862082686738484) (lf 134702322573477) (lf 134702322573477)) (node (lf 7584096337) (lf 136353804124246) (lf 7584096337) (lf 7584096337)) (node (lf 1080994218402152620) (lf 900825483691229248) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145159) (lf 3285391) (lf 7674674271766769500168) (lf 118209782145159)) (node (lf 516157) (lf 117658683621454) (lf 516157) (lf 516157)) (node (lf 66526426882121) (lf 819741998700740638) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 8855446079352376918102) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026915284114751620) (lf 14362632278) (lf 90169483231246) (lf 1026915284114751620)) (node (lf 17114325151) (lf 10469605404) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 131948912148520) (lf 17114587295) (lf 17114587295)) (node (lf 2039929) (lf 1130485979371716622) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1006706695) (lf 3211543) (lf 1044926383417786406) (lf 1006706695)) (node (lf 131403384938639) (lf 878297596391964716) (lf 129754720993336) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 116560447045686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 9298113871936450363438) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739465) (lf 3490125) (lf 138004279394392) (lf 1006739465)) (node (lf 31339772698647) (lf 963870381587324982) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 954848888546983964) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 9150539929242110165056) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10478164998020038606860) (lf 3391869) (lf 130851011411976) (lf 10478164998020038606860)) (node (lf 1466539) (lf 1080980469741125716) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 9372062969021915398174) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1130494775062216712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1035927981061849222) (lf 16913031292) (lf 6789140490831622602772) (lf 1035927981061849222)) (node (lf 1613893) (lf 10603839518) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1080987063388209192) (lf 876647) (lf 876647)) (node (lf 136905775456441) (lf 1071941932995690510) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 101165472350264) (lf 13355835527)) (node (lf 368681) (lf 1135014320024813612) (lf 114362497499206) (lf 368681)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 9371810779537410097204) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1220629) (lf 3539287) (lf 15838961772) (lf 1220629)) (node (lf 135801968418983) (lf 1135012667535679552) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 864776895597117468) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584211053) (lf 123151745400908) (lf 7584211053) (lf 7584211053))) (node (node (lf 105014031999119) (lf 13087506460) (lf 90169349013516) (lf 105014031999119)) (node (lf 8389107757) (lf 1135024764781297750) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 95662746484776) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511255) (lf 1130538755527983112) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57728185999397) (lf 1080949679992627228) (lf 134150485868566) (lf 57728185999397)) (node (lf 1630279) (lf 14227767336) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7084369473998944649260) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 1130512368053829652) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155653) (lf 114852565098911132447113276) (lf 1130533258775068692) (lf 155653)) (node (lf 57728185999369) (lf 107212987236382) (lf 7231952429390097743908) (lf 57728185999369)) (node (lf 127008023060679) (lf 16912449576) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 8265006130714777223212) (lf 1876069) (lf 1876069))) (node (node (lf 1122313) (lf 3162407) (lf 1130534360702631992) (lf 1122313)) (node (lf 532521) (lf 810743601377476654) (lf 134153707094086) (lf 532521)) (node (lf 61028331806791) (lf 123158724870216) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621465800) (lf 954862082686828596) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 117108525670547) (lf 3440987) (lf 1130538762775740532) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1080973874818842696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 954848888547278876) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 1117009263874179148) (lf 7584194665) (lf 7584194665))) (node (node (lf 15101075613) (lf 548904) (lf 91268860657676) (lf 15101075613)) (node (lf 16980123837) (lf 1135030262339436640) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 1144009971319816232) (lf 6241820701) (lf 6241820701)) (node (lf 69826975162455) (lf 698139315498287116) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1335435) (lf 1148555359906676926) (lf 1130534358420930582) (lf 1335435)) (node (lf 95119232770189) (lf 1080971123556745246) (lf 8560118003799113007142) (lf 95119232770189)) (node (lf 44535120453641) (lf 98967723868206) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 9297969756748374245422) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3359035) (lf 1130537660042870852) (lf 1155085)) (node (lf 31339638464533) (lf 1135002771931029550) (lf 1108019656671527000) (lf 31339638464533)) (node (lf 5436465225) (lf 16107044942) (lf 5436465225) (lf 5436465225)) (node (lf 62129722466349) (lf 9298023804341949300790) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832446984199) (lf 3309923) (lf 6789140484234552836104) (lf 47832446984199)) (node (lf 11511308765289750364200) (lf 136350381572172) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108007568553951430) (lf 6641611579735509680158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662515) (lf 1080981565829988430) (lf 16443662515) (lf 16443662515))) (node (node (lf 29140078370853) (lf 13087801408) (lf 1044912086343942156) (lf 29140078370853)) (node (lf 8523341871) (lf 1144052854756982908) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 109956263641128) (lf 6376054863) (lf 6376054863)) (node (lf 135805995245751) (lf 1062934733606715404) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 11007123492) (lf 9463472261)) (node (lf 7449468967) (lf 13086851112) (lf 108863999754296) (lf 7449468967)) (node (lf 128106595147973) (lf 12080234548) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 9371846805035894243374) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301854223) (lf 3162439) (lf 13288824902) (lf 5301854223)) (node (lf 101716973625493) (lf 1080971125033140276) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 138553498501216) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574823) (lf 9371846814931498893376) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963870386419851398) (lf 3309941) (lf 882780299661443080) (lf 963870386419851398)) (node (lf 417835) (lf 131954482479182) (lf 417835) (lf 417835)) (node (lf 103972048137830297584173128) (lf 954849988058923038) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582258228) (lf 9372062999808240975958) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 88859811120685952419553314) (lf 15033983072) (lf 101164599672846) (lf 88859811120685952419553314)) (node (lf 12953575609) (lf 131951865233436) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 123151745400872) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440295481) (lf 1130504671069667342) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 1130534359494672422) (lf 2617368583)) (node (lf 1071961176664227982) (lf 94568939356204) (lf 891820484265033796) (lf 1071961176664227982)) (node (lf 5302231115) (lf 138550679928886) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 9372062977818008420398) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 106505) (lf 3539279) (lf 720923) (lf 106505)) (node (lf 65424633159703) (lf 900825483422728227) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 7895981168451274506268) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485231) (lf 1080973869248512072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8117414155484147122316) (lf 3539325) (lf 6124958620587021942796) (lf 8117414155484147122316)) (node (lf 2056347) (lf 1117009268907638868) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 900814488306286632) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 1130512367248523272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112241189) (lf 711654507528044572) (lf 101165002326036) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 136350046027806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1144050653250650152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 9530466318) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548883) (lf 1139548160517701820) (lf 738675561106538518) (lf 548883)) (node (lf 11611234443) (lf 878297595452440606) (lf 101166076067876) (lf 11611234443)) (node (lf 1035945575462789314) (lf 100067101294636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 8855337969871575646252) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960357789828) (lf 3326247) (lf 16845832248) (lf 109960357789828)) (node (lf 11216124835161132335144) (lf 95668450983982) (lf 8707908152260916215888) (lf 11216124835161132335144)) (node (lf 61028197556239) (lf 139651399532616) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 9150539922645040398388) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 3318163) (lf 5239505895649074839560) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1144024269602144328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 1134992876326453276) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 1117010363385823308) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958558) (lf 13087637548) (lf 7674728317161321299980) (lf 15033958558)) (node (lf 12684992669) (lf 1144037463741677664) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1135006070465789992) (lf 15101305045) (lf 15101305045)) (node (lf 113039213249465437307715638) (lf 747682759690207244) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 16845553686) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 1135014319085289502) (lf 936839987864404006) (lf 130304812884133)) (node (lf 48933703852101) (lf 11677564974) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 9371765740242601426990) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3375425) (lf 13154345028) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 819754092724666420) (lf 135255500439656) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 117661971955796) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 100060793241654) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84023517546408279781031942) (lf 3260777) (lf 6789149491433807593480) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 138546787221571) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553853078) (lf 7895990176750040891422) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 1144046255204073550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414894044026257412) (lf 622659) (lf 129751768203276) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 10469310492) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 1117002666804314152) (lf 6375989279) (lf 6375989279)) (node (lf 135805189939383) (lf 1130537656284774412) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 882796796832153638) (lf 10000375941)) (node (lf 61026049810471) (lf 131954482479144) (lf 8781587028970692018232) (lf 61026049810471)) (node (lf 128106595147913) (lf 136351522422836) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1080959575597350958) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3293511) (lf 1130531063778312272) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 900819991971561526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102158438002440724053245970) (lf 139654083887216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438324303) (lf 1116998268757835840) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1286299) (lf 3309943) (lf 108860778528776) (lf 1286299)) (node (lf 1548459) (lf 138546787237955) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1134993975838097438) (lf 761939) (lf 761939)) (node (lf 136905641320661) (lf 698136016694919176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100617059360903) (lf 16107724912) (lf 8781587005880947834894) (lf 100617059360903)) (node (lf 581699) (lf 10603528222) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 963886874261880872) (lf 15101321425) (lf 15101321425)) (node (lf 66528305946681) (lf 936833944174329870) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 16845684774) (lf 4765048839)) (node (lf 385069) (lf 954857689941966892) (lf 1044942872669519940) (lf 385069)) (node (lf 59928820162635) (lf 12885540928) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205353373736) (lf 7379562419573154644020) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1543675923) (lf 3424597) (lf 1130533264412213352) (lf 1543675923)) (node (lf 101717107957927) (lf 954868679756505152) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 9297969746852769595420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 7896161336625625464904) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 3441023) (lf 639588118806249484) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 1144030862041055299) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1080958476085461032) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 1044920334828765192) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 31338833174537) (lf 864776894858919964) (lf 134150351650836) (lf 31338833174537)) (node (lf 117111478853765) (lf 11677319208) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 783720898397323308) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 738675560972320788) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529086) (lf 882790749182656534) (lf 1204357)) (node (lf 8633859947400709554314) (lf 900806791725080606) (lf 114360215797796) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 11543363628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1144008871808434220) (lf 7852564549) (lf 7852564549))) (node (node (lf 13422895236) (lf 3195187) (lf 107762542116932) (lf 13422895236)) (node (lf 12148170899) (lf 954870335063883822) (lf 8781713142954398154832) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 15033172044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 9371909858729212428340) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519248530) (lf 3473761) (lf 6051171642093026263048) (lf 954862087519248530)) (node (lf 66524279136309) (lf 116553870311491) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 9371954881531346681884) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 1144037459110920268) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 319523) (lf 13087653934) (lf 107761535320076) (lf 319523)) (node (lf 4362592311) (lf 1135039060579942512) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 1008906378532012072) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672231) (lf 882790748511567884) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 891802896575283236) (lf 2483101701)) (node (lf 1062944631225090188) (lf 95668450738216) (lf 127554489745446) (lf 1062944631225090188)) (node (lf 48933166948361) (lf 123156980039726) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 7822284274044454305838) (lf 7986815079) (lf 7986815079))) (node (node (lf 85771370446980) (lf 3522881) (lf 1044943975603830854) (lf 85771370446980)) (node (lf 101716973740181) (lf 98961147322420) (lf 135256305746036) (lf 101716973740181)) (node (lf 6510223437) (lf 139652204838996) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091565) (lf 9371909859828724056118) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985488007) (lf 3309933) (lf 91268592222216) (lf 100615985488007)) (node (lf 136351858475188) (lf 139651063988300) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882133) (lf 9371729702649489375262) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329415221) (lf 9371909876321398472788) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229436549) (lf 14228414548) (lf 6789077437138304417806) (lf 125906229436549)) (node (lf 17114325175) (lf 100066027552796) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 116553870311464) (lf 15101321375) (lf 15101321375)) (node (lf 9150697582724241866934) (lf 698139315632504846) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 936839992360697894) (lf 13221666949)) (node (lf 131403384971431) (lf 139648916504616) (lf 1098979471933505592) (lf 131403384971431)) (node (lf 128107132035209) (lf 109963377180726) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 1116988373153202222) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988618) (lf 3391821) (lf 13959913552) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 107214598160438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 774704900767809564) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 1135012667535769664) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 3187075) (lf 9127526408) (lf 1286173)) (node (lf 1564843) (lf 963886874261880899) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 9298122870339612098590) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 1130485978969063432) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 819750800901554310) (lf 16644595832) (lf 130851414065166) (lf 819750800901554310)) (node (lf 1630403) (lf 100066161770526) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1144030862041055272) (lf 876645) (lf 876645)) (node (lf 13872496542763149099064) (lf 1130531059349127182) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 1130512370469748792) (lf 13355786375)) (node (lf 7583834159) (lf 1116987276527599660) (lf 129755526299716) (lf 7583834159)) (node (lf 44535388872717) (lf 131954281152576) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 8855301945472603127860) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013723795) (lf 3408215) (lf 16846225512) (lf 12013723795)) (node (lf 101717107859607) (lf 1080969474624847936) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 9371765730346996776988) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 9372026963314640552008) (lf 1974385) (lf 1974385))) (node (node (lf 12819095703) (lf 1335363) (lf 6125057699778824273932) (lf 12819095703)) (node (lf 4094074909) (lf 1117010366271782998) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 819750793317302312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 1130534357481406472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2751766537) (lf 107212853313564) (lf 107762206408726) (lf 2751766537)) (node (lf 1026930679425286276) (lf 13422362664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 7084360466799689891884) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 1130504671472320532) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204359) (lf 140204310388959) (lf 137998776336406) (lf 1204359)) (node (lf 7315234853) (lf 107212987547678) (lf 129753378816036) (lf 7315234853)) (node (lf 57729259987013) (lf 131952938975276) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 8855446056262632734764) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3424567) (lf 1062957274601717828) (lf 13624254603)) (node (lf 16308920467) (lf 1080959579020197934) (lf 135253889826896) (lf 16308920467)) (node (lf 44535523156041) (lf 17046683724) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478797) (lf 864791189114060854) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 3162467) (lf 8559928836122088685576) (lf 1237015)) (node (lf 35737953542185) (lf 123151745384515) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 774706000279437342) (lf 135804116164807) (lf 135804116164807)) (node (lf 132506990739664) (lf 1080980466318344270) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1368227) (lf 12214362166) (lf 108861046964236) (lf 1368227)) (node (lf 4228309039) (lf 1135043458626453624) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1008911876090232872) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440055) (lf 85221547114508) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 1062939682415673380) (lf 4630618117)) (node (lf 1433647) (lf 109962102112296) (lf 882806687940509752) (lf 1433647)) (node (lf 57729796874249) (lf 139649654702126) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 9371810776238875213870) (lf 7449927751) (lf 7449927751))) (node (node (lf 94568470126724) (lf 3227973) (lf 1071965573368102982) (lf 94568470126724)) (node (lf 134702322573461) (lf 963869287243235380) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353737) (lf 138552827412566) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399415980) (lf 900825483825446976) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 819742003734659206) (lf 3309935) (lf 828737104132898824) (lf 819742003734659206)) (node (lf 499739) (lf 117653516173379) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 9150404802561591132190) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329300533) (lf 9150593984532266614870) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1026919682161262724) (lf 14362001475) (lf 6789149494732342476814) (lf 1026919682161262724)) (node (lf 9371810785588483047582) (lf 10469621788) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621446814) (lf 136347495530536) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 66528440393833) (lf 738675560569667598) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543577607) (lf 3277079) (lf 1130531060959739942) (lf 1543577607)) (node (lf 855780147877691534) (lf 819749701120606252) (lf 130854232637496) (lf 855780147877691534)) (node (lf 1044945627757707400) (lf 117659958689846) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 8265105211006091182126) (lf 1908841) (lf 1908841))) (node (node (lf 122893) (lf 3539277) (lf 138004547862616) (lf 122893)) (node (lf 65424767508519) (lf 1008906383028650038) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 963856087935942684) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090799) (lf 9298113881832055013440) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85837127663780156267462668) (lf 3416479) (lf 134149546344456) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 1080980466318344259) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 9372080983420424912926) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 1130504670667014152) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8486322024707295297670) (lf 17046683683) (lf 8707601874500905631764) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 116558836432926) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1117015860944044072) (lf 942183) (lf 942183)) (node (lf 136905641238713) (lf 1130534357884059662) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 138001058037816) (lf 11208417415)) (node (lf 7583670313) (lf 1144008874291871788) (lf 1044943972181147718) (lf 7583670313)) (node (lf 100344237589254090412032012) (lf 13422395464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 8855337974269622157364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46732801187861) (lf 3211609) (lf 16846258284) (lf 46732801187861)) (node (lf 135801968418967) (lf 109964249628744) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 7822284264148849655836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 131948912164940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140077751713934) (lf 10940039198) (lf 7231871351402665394188) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 1135024762163740739) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1008901980485435432) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 10402988040) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 57727112224777) (lf 1080971123422527516) (lf 6789149506826970382372) (lf 57727112224777)) (node (lf 47834058006599) (lf 14362001448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 9371765739143089799212) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 85222083985428) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703836) (lf 1130534358286712852) (lf 286725)) (node (lf 1400875) (lf 774708756708950046) (lf 828752497295687716) (lf 1400875)) (node (lf 118210990497927) (lf 17046683688) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 8855301941074556616748) (lf 7315726437) (lf 7315726437))) (node (node (lf 4899282953) (lf 3211559) (lf 1130537659237564472) (lf 4899282953)) (node (lf 7583834153) (lf 864786796906020910) (lf 1044949469739286608) (lf 7583834153)) (node (lf 44535523106831) (lf 131954818023496) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117024664621449416) (lf 1080962874132250676) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 117110136283283) (lf 3473755) (lf 16846323828) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1135017065582231619) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587159) (lf 963856087936237596) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584194641) (lf 1135023662652096588) (lf 7584194641) (lf 7584194641))) (node (node (lf 12886196380) (lf 1597480) (lf 7674674273965792755724) (lf 12886196380)) (node (lf 12685058221) (lf 1135030259721961539) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 900818886352863272) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 1130484879725854732) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 1098963531296833558) (lf 1597579)) (node (lf 130303739125925) (lf 1116979577060089886) (lf 101166210285606) (lf 130303739125925)) (node (lf 57730333745223) (lf 100067235512366) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 7084369475098456277038) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 3391803) (lf 1130538759554515012) (lf 3020136461)) (node (lf 64325255864357) (lf 1135014320159031342) (lf 16375513176) (lf 64325255864357)) (node (lf 62128917192783) (lf 16643981390) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792233005) (lf 9371810780636921724982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256632915856606773254) (lf 3342691) (lf 738665111585325064) (lf 10256632915856606773254)) (node (lf 11511308769138242388008) (lf 136347495530563) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 999917328870719638) (lf 6715398556030482104350) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880275) (lf 1144031961552699470) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044227608610) (lf 13422362691) (lf 1062926485121859596) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 1144052852273938499) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 954873077803057192) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 1130533258238197772) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 16845668388) (lf 10000343173)) (node (lf 4228243471) (lf 10939383848) (lf 936849883469054008) (lf 4228243471)) (node (lf 110514274869385) (lf 116560312827956) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 95662746730542) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3211591) (lf 13288562758) (lf 5301985295)) (node (lf 134702591025317) (lf 1116991674574110772) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 139653010145376) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574799) (lf 105558351380544) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 3342709) (lf 8560172030501967134728) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 136347495546947) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691900403601495457864) (lf 963857187447881758) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434528969722038816768052) (lf 85221681618958) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88859811084653856798556166) (lf 16107044899) (lf 7674728318260832927758) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 136349911810076) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 131948912164904) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440164409) (lf 882790748645785614) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 1130537658029604902) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 107213927055404) (lf 8560181070686570725444) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 7084369478396991160372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 663565) (lf 3293523) (lf 1269848) (lf 663565)) (node (lf 93694038668630720082395158) (lf 900825483422752832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 9297933718055750565916) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 954873077803106376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 3359103) (lf 7231763265011608305676) (lf 1302559)) (node (lf 9224227824150015983770) (lf 1135023665269669972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 94563234840616) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 936833943771676680) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825541159) (lf 878288799225069596) (lf 882786896731209748) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 138549069316126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1144052852273938472) (lf 1892581) (lf 1892581)) (node (lf 136905708339384) (lf 16845488142) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9335178535360133824700) (lf 747682760361295894) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 878300893987373086) (lf 882795692824231972) (lf 15772000427)) (node (lf 963880284776317062) (lf 105564659515436) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 94563235102764) (lf 7852630117) (lf 7852630117))) (node (node (lf 109960357789828) (lf 3457325) (lf 891820488761327684) (lf 109960357789828)) (node (lf 3691421747) (lf 107214061273134) (lf 8781695128555888640080) (lf 3691421747)) (node (lf 61029271330887) (lf 639052) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726091) (lf 9298113875234985246772) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283269) (lf 3375457) (lf 7674476113383164837896) (lf 117110136283269)) (node (lf 1515577) (lf 5235114051) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 1144000075715411996) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192074449) (lf 1135024762163740748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15033958556) (lf 11677319203) (lf 882782498684698636) (lf 15033958556)) (node (lf 16980091053) (lf 1117024662070427760) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 900819985864507432) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 1130494775330652172) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1089541) (lf 3260675) (lf 747687708499165220) (lf 1089541)) (node (lf 130303739076749) (lf 1144001175226966046) (lf 114360350015526) (lf 130303739076749)) (node (lf 57729796874309) (lf 11677581358) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 7379562416274619760686) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 3408193) (lf 16845930564) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 864790088998453300) (lf 134156257230956) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 131955623329876) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639725) (lf 963870381587398710) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488019) (lf 3309929) (lf 7674593206973476683784) (lf 100615985488019)) (node (lf 136902151184565) (lf 138551552344140) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 8855220868584682405918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 8265105231896812109908) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 1597516) (lf 134149814779916) (lf 99517413499013)) (node (lf 17114341567) (lf 94568469331996) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 1135017065582231592) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363734) (lf 1130538755796418572) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 1130511269750145062) (lf 11074117765)) (node (lf 61026049777679) (lf 136352529055784) (lf 9076734934150581715000) (lf 61026049777679)) (node (lf 128107132035269) (lf 138550545711156) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 954858784151945262) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3342663) (lf 1071971070926241872) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 100066497495094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 138555109113976) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 1144019866924712000) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302683) (lf 3424633) (lf 936823495189987336) (lf 1302683)) (node (lf 1548443) (lf 138551552344142) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1144001175227056158) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 1130481580922486792) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 127005875364007) (lf 16643981347) (lf 114358739402766) (lf 127005875364007)) (node (lf 614467) (lf 94568603549726) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 1080980466318344232) (lf 15101305041) (lf 15101305041)) (node (lf 66527500640313) (lf 85221681332238) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 882806692436803640) (lf 9597689991)) (node (lf 7583686701) (lf 963864889196724268) (lf 1098986069003272260) (lf 7583686701)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 864790089602433076) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570224147) (lf 3473749) (lf 1130534363923857512) (lf 5570224147)) (node (lf 135802102669491) (lf 954870336271843392) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 7084369465202851627036) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262788374702) (lf 8855392028460266979400) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10551960982613777399822) (lf 3473791) (lf 8707502790911056789516) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 1008923970718318659) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 1116987273641295912) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 1130531058946473992) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 57728185999399) (lf 878307490923020316) (lf 90170020102166) (lf 57728185999399)) (node (lf 125907571875973) (lf 12080021544) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 7895990184446622285868) (lf 1876131) (lf 1876131)) (node (lf 1007731) (lf 747682760227078164) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 1130511268676403222) (lf 1335429)) (node (lf 1417261) (lf 900827138461597726) (lf 1044925280483475492) (lf 1417261)) (node (lf 1646665) (lf 116559775957036) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 954857684640317484) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3391797) (lf 138001863344196) (lf 1006739467)) (node (lf 16308936883) (lf 963865983540813870) (lf 129756331606096) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 16107044940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 8855446060660679245876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 3490145) (lf 6124958618387998687240) (lf 954862087049461892)) (node (lf 35737953558569) (lf 116561319460940) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151174) (lf 9150666010240467468316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 1135039055815114828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 352291) (lf 12080930868) (lf 891789697939456012) (lf 352291)) (node (lf 4362592303) (lf 1144046255204073539) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 1116992771199516712) (lf 16980353181) (lf 16980353181)) (node (lf 140204444672215) (lf 1130511268005314572) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 90170356072484) (lf 4630585349)) (node (lf 1062952877763674252) (lf 107214061027368) (lf 129753513033766) (lf 1062952877763674252)) (node (lf 57729259970569) (lf 131953073193006) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 8265006131814288850990) (lf 7047274567) (lf 7047274567))) (node (node (lf 94567463469188) (lf 3547567) (lf 1130531063107223622) (lf 94567463469188)) (node (lf 134702591025331) (lf 107214463942708) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965261) (lf 123159664394326) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 9150666024534118629430) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532423) (lf 3211631) (lf 7231952413996934955016) (lf 118208171532423)) (node (lf 136352328261814) (lf 116553870327875) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 810734799580200990) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867093) (lf 9372062998708729348180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 810742502000967812) (lf 14227767363) (lf 82472901722126) (lf 810742502000967812)) (node (lf 12819226783) (lf 105563585773596) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 117653516156968) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 698140415144149006) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 91269867700262) (lf 13221798021)) (node (lf 131403384971407) (lf 139651063988264) (lf 1107986671322464312) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 12214435894) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 1135002771931119662) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988614) (lf 3440973) (lf 16846028880) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 954863182198366262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 810733698323644444) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 1144019866924728384) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10478164980977407000588) (lf 3219847) (lf 127552476479496) (lf 10478164980977407000588)) (node (lf 1564827) (lf 1008922871206674499) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 9371909846634584522782) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 738675560167014408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035927981531652258) (lf 16912769148) (lf 134149948997646) (lf 1035927981531652258)) (node (lf 1663171) (lf 105563719991326) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1080981565829988392) (lf 942181) (lf 942181)) (node (lf 136905775554793) (lf 1062934733740933134) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 936849887965347896) (lf 10134610055)) (node (lf 925743) (lf 1116999921515298860) (lf 134153572876356) (lf 925743)) (node (lf 59928820162573) (lf 136352327729216) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 9150449850652492824628) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161436819) (lf 3424599) (lf 1130534364192292972) (lf 14161436819)) (node (lf 135802102669479) (lf 1080969471201927232) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 7379562406379015110684) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 116553870327884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095695) (lf 10940022812) (lf 6789140486433576091660) (lf 12819095695)) (node (lf 8389107765) (lf 1117010363385823299) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 864786790262095912) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 1130537656016338952) (lf 2023543) (lf 2023543))) (node (node (lf 7046766629) (lf 85767142006812) (lf 114359276273686) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 622632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 7379508371979579588652) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 882790749048438804) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335431) (lf 1148555360443678942) (lf 1044920335768289302) (lf 1335431)) (node (lf 7315234829) (lf 954870333990141982) (lf 130852890460196) (lf 7315234829)) (node (lf 40136939708425) (lf 136350985551916) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7084360467899201519662) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3178809) (lf 1130533261996294212) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1080971124630487086) (lf 15570108504) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 14227767374) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478765) (lf 864791189248278582) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830836371475) (lf 3195235) (lf 78074452492296) (lf 47830836371475)) (node (lf 66524816023605) (lf 123158389325900) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 6420241643651337650206) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1135023662652096590) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 13087719478) (lf 936825694213242892) (lf 1400995)) (node (lf 4228309023) (lf 1144050655733727352) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 1080969471201902632) (lf 6510338127) (lf 6510338127)) (node (lf 136905775308983) (lf 137998105247756) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1130533259848810532) (lf 2483200005)) (node (lf 3154468903) (lf 109964249595944) (lf 8560172056890246201400) (lf 3154468903)) (node (lf 57730333745161) (lf 100067638165556) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 900815588220796974) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3260741) (lf 1130534361642156102) (lf 1171471)) (node (lf 103916265447589) (lf 963869282075697204) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034097864) (lf 139652339056726) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930598572) (lf 7822320312737077985344) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 963857191810515078) (lf 3482023) (lf 8560117987306438590472) (lf 963857191810515078)) (node (lf 1007677) (lf 117660831105102) (lf 1007677) (lf 1007677)) (node (lf 66526963769429) (lf 9297978755151535980574) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329169461) (lf 9298167937122211463254) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526040113556504708) (lf 14362894422) (lf 8560036925811680657422) (lf 8412526040113556504708)) (node (lf 1581121) (lf 116558702215196) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 138546787221544) (lf 1843297) (lf 1843297)) (node (lf 66528440393817) (lf 747682759824424974) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 2617319431) (lf 3293463) (lf 1062940781927301158) (lf 2617319431)) (node (lf 1071961176664260774) (lf 864785697394393132) (lf 9076897063737167347768) (lf 1071961176664260774)) (node (lf 1044949476249747592) (lf 123157516910646) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642313) (lf 8855401021365870575662) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435940877) (lf 3359055) (lf 138004682096728) (lf 5435940877)) (node (lf 65424767508503) (lf 1080971125167358006) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 1008892084880736284) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203907735783) (lf 8855446067257749012544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537312397) (lf 3441021) (lf 135249057988616) (lf 10537312397)) (node (lf 2056371) (lf 1080980471888609364) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 783720896249823272) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 882790748243132424) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2751782949) (lf 17046986878) (lf 6789149498030877360148) (lf 2751782949)) (node (lf 55531042086981) (lf 117658348077086) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 1144037459110920232) (lf 843843) (lf 843843)) (node (lf 136905708437736) (lf 1130537656418992142) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 1044936279022436408) (lf 13355901063)) (node (lf 532525) (lf 1144008871808360492) (lf 13288276038) (lf 532525)) (node (lf 100344827885064449117683724) (lf 13422411848) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117024664621465828) (lf 9150485879449511854132) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182836931262867980292) (lf 3277145) (lf 1130537662861443182) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 109956397858883) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 8855301932278463594524) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7584211049) (lf 136347495546956) (lf 7584211049) (lf 7584211049))) (node (node (lf 12953313437) (lf 10603749406) (lf 7305658327697637818380) (lf 12953313437)) (node (lf 12953559221) (lf 1135024766928781398) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 1080959575597105192) (lf 6510321693) (lf 6510321693)) (node (lf 66528440148023) (lf 16845438984) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3825541129) (lf 1134992876326379548) (lf 747687704002871332) (lf 3825541129)) (node (lf 98531217821735768226848834) (lf 15033172008) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 7379562415175108132908) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 137998642118676) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 155655) (lf 1139548161054703804) (lf 1130537656821645332) (lf 155655)) (node (lf 3154485291) (lf 878296495940796446) (lf 8560118002699601379364) (lf 3154485291)) (node (lf 127007083520135) (lf 95669054717996) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 900814488574951468) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152082650513412) (lf 3260711) (lf 1130538758749208632) (lf 9740205152082650513412)) (node (lf 925737) (lf 864786790463569966) (lf 1107999865461997648) (lf 925737)) (node (lf 61028331806735) (lf 136352864600136) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1135006070466002996) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 3490139) (lf 16510050422) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 1135017070347386952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 1008892084881031196) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 1144030862041055308) (lf 7584161873) (lf 7584161873))) (node (node (lf 15033680028) (lf 11544059948) (lf 101164465455116) (lf 15033680028)) (node (lf 12685058205) (lf 1144037461594194016) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 954862082686615592) (lf 6241755165) (lf 6241755165)) (node (lf 113039213253971786519593014) (lf 698140415009931276) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1130537656955863062) (lf 1335443)) (node (lf 130303739125901) (lf 1116999920575774750) (lf 107763280150566) (lf 130303739125901)) (node (lf 48933166964745) (lf 105564793733166) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 819750794927980590) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167620109) (lf 3506491) (lf 13153894427) (lf 5167620109)) (node (lf 64325255864341) (lf 1144009973803499566) (lf 16509747288) (lf 64325255864341)) (node (lf 6510223439) (lf 16912449614) (lf 6510223439) (lf 6510223439)) (node (lf 110016382146554406048989228) (lf 7896107283534492270646) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777031044682629126) (lf 3178857) (lf 8560027915313891016712) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 136352529055820) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 7379481342685233922078) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 1080987063388209230) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 9395961868) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 1144052856904466556) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 963880277192015912) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323383) (lf 1071941932861472780) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 828753601303609382) (lf 11074084997)) (node (lf 7449600047) (lf 116561319460904) (lf 8560226100085774745656) (lf 7449600047)) (node (lf 128107132035271) (lf 123157382692916) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 954858784151928878) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3227975) (lf 16845946950) (lf 43433863667727)) (node (lf 134702591025301) (lf 1144013272338382900) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 136355548954736) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 954868679756578880) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 237595) (lf 3252619) (lf 107761266884616) (lf 237595)) (node (lf 1564861) (lf 136352529055822) (lf 1564861) (lf 1564861)) (node (lf 12691900407449987481672) (lf 1080950779504345118) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 112434676557187076642734132) (lf 698134917183275016) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88859811120682653817520134) (lf 16107462768) (lf 107761669537806) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 138548935098396) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457315920) (lf 136347495546920) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077785) (lf 891797947900542990) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 1107976778201088038) (lf 2617434119)) (node (lf 3154485289) (lf 94568939372588) (lf 108864805060676) (lf 3154485289)) (node (lf 128656485138570) (lf 109964048269376) (lf 128656485138570) (lf 128656485138570)) (node (lf 108807751456828358694338600) (lf 7379517383576880857140) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 663561) (lf 3375445) (lf 1007704) (lf 663561)) (node (lf 93696104730989123407855654) (lf 105558217089088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 7895990175650529263644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 1080973869248528456) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10551816850382935736334) (lf 3383707) (lf 7305550241306580729868) (lf 10551816850382935736334)) (node (lf 1548349) (lf 1135023662652096579) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 954857684640038952) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 85221278679048) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2751782921) (lf 878296495806578716) (lf 114359142055956) (lf 2751782921)) (node (lf 97926681115943859833552900) (lf 139648580960286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 7084333445201925619756) (lf 1925349) (lf 1925349)) (node (lf 136905574121656) (lf 698140415546802196) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 828747553654112278) (lf 1106053)) (node (lf 11745452171) (lf 819744752982736926) (lf 107763145932836) (lf 11745452171)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 963864884029259820) (lf 7315693637) (lf 7315693637))) (node (node (lf 109960357789828) (lf 3359023) (lf 1130512371275055172) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 95662746656814) (lf 9076843033735778336848) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 14227767372) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 8265105214304626065460) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733704834072708) (lf 3408225) (lf 630578720528236552) (lf 810733704834072708)) (node (lf 35737953558581) (lf 13086867532) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 1080949679992717340) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856721) (lf 1144031961552699468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1335331) (lf 11678277678) (lf 8560172032700990390284) (lf 1335331)) (node (lf 16980091037) (lf 1135039058432458864) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 100060793061416) (lf 15101304989) (lf 15101304989)) (node (lf 136905775538391) (lf 828747552983023628) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 872488965) (lf 3285391) (lf 828752501791981604) (lf 872488965)) (node (lf 846771849111306380) (lf 1144021518340046878) (lf 1044926379995103270) (lf 846771849111306380)) (node (lf 44535120437257) (lf 116559910174766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 864786791067549742) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3440961) (lf 108862053744710) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 900818892459933748) (lf 135255768875116) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 136353669906516) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091621) (lf 954863182198456374) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171532435) (lf 3342697) (lf 747672310840082440) (lf 118208171532435)) (node (lf 105565532897460) (lf 139648916504652) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 9150368773764572102686) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867123) (lf 9150548947436481200212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125906229502117) (lf 639043) (lf 135249326424076) (lf 125906229502117)) (node (lf 12819292335) (lf 95667980976156) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1144024264971190312) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363702) (lf 10403020812) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 891803996086911014) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 138549404860456) (lf 114361557975096) (lf 91277957943849737030778894)) (node (lf 114912455598217) (lf 139650057355316) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 963865983540903982) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 3424585) (lf 1130534362313244752) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 100060658950198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 139654620758136) (lf 16309199059) (lf 16309199059)) (node (lf 61030076637231) (lf 954868679756595264) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1269907) (lf 3449251) (lf 114358336749576) (lf 1269907)) (node (lf 2056381) (lf 139646433083459) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 8265105202209998159902) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 1130484879457419272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005338427527) (lf 16644333688) (lf 9530179598) (lf 127005338427527)) (node (lf 680003) (lf 95668115193886) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 1117009263874179112) (lf 123709958095056) (lf 123709958095056)) (node (lf 13872496543863466033208) (lf 137998239465486) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 1130511270958104632) (lf 10134560903)) (node (lf 385065) (lf 1080958479508570156) (lf 13154058308) (lf 385065)) (node (lf 59928551710733) (lf 117660629778496) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404873) (lf 864790089736650804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3539285) (lf 1130537662458789992) (lf 10134659219)) (node (lf 105015777091751) (lf 963875879145463872) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 819740899323330588) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788341934) (lf 8855401035659521736776) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 86441664369572064459407374) (lf 3506559) (lf 78074720927756) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 1080981565829988419) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1135001672419213352) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 1130533257969762312) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 57727112241161) (lf 900827138327379996) (lf 6789149499130388987926) (lf 57727112241161)) (node (lf 1026937276696404162) (lf 12214255656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925351) (lf 8855220876281263800364) (lf 1925351) (lf 1925351)) (node (lf 1007723) (lf 1130494775867523092) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 891797948437413910) (lf 1597573)) (node (lf 7315234859) (lf 107212987531294) (lf 11006574628) (lf 7315234859)) (node (lf 44535120453701) (lf 117659287601196) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 8855392013067104190508) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3424565) (lf 1044942876092203076) (lf 9597722763)) (node (lf 12282388627) (lf 1008901984982138926) (lf 130855843250256) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 16643981388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 9372080995515052818484) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7674485120582419595272) (lf 7822230220957683957892)) (node (lf 66524816023607) (lf 117653516156995) (lf 66524816023607) (lf 66524816023607)) (node (lf 103366625961301253300994070) (lf 9298239962830412316700) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990160) (lf 1144046255204073548) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 417827) (lf 12080144436) (lf 8560181039900245147660) (lf 417827)) (node (lf 4362592287) (lf 1144046259834699888) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232471708) (lf 900825483422728232) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140204444672183) (lf 891797947766325260) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1044925283906158628) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 100066497314856) (lf 134151559610406) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 136351119769646) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 9150449847353957941294) (lf 7047274535) (lf 7047274535))) (node (node (lf 94568470126730) (lf 3178821) (lf 1062958374113345606) (lf 94568470126730)) (node (lf 99517816152213) (lf 954862087988478004) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 131955757547606) (lf 6510223433) (lf 6510223433)) (node (lf 1135039063399416036) (lf 9372062982216054931510) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 118209782210711) (lf 3244399) (lf 7305739390291907379208) (lf 118209782210711)) (node (lf 136352328261812) (lf 116561319460942) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526963769431) (lf 9371756724247253647390) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 9372081013107238862932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1026919682631049378) (lf 14228676692) (lf 6125057700878335901710) (lf 1026919682631049378)) (node (lf 17114325167) (lf 109961632350236) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 123151745384488) (lf 14967038111) (lf 14967038111)) (node (lf 9372058511608756486326) (lf 675618017685717006) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3162391) (lf 137999850078246) (lf 1105927)) (node (lf 131404458746023) (lf 783720904101576748) (lf 12348751928) (lf 131404458746023)) (node (lf 936859236700815496) (lf 12214452278) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 1144009971320078382) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3457357) (lf 127553751547992) (lf 783713206178758790)) (node (lf 1499191) (lf 963870386754863158) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 900805692213231644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 8855392024062220468288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10478164998020038606868) (lf 3375485) (lf 129751499767816) (lf 10478164998020038606868)) (node (lf 2056383) (lf 1008922877850550356) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 9372026940224896368670) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 747682759421771784) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035923583015338118) (lf 16912449603) (lf 6789077440436839301140) (lf 1035923583015338118)) (node (lf 1728707) (lf 10603823134) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 1117010363385823272) (lf 827459) (lf 827459)) (node (lf 136905775554745) (lf 1130533258372415502) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 1130517868027969592) (lf 11208351879)) (node (lf 4362444841) (lf 1135001675037114412) (lf 936857580050448454) (lf 4362444841)) (node (lf 59928551661581) (lf 138551351017536) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 9298023803242437673012) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 1130537662727225452) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1116998268757762112) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 864776895462899740) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946257) (lf 117653516173388) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14966579343) (lf 10469531676) (lf 8707601870102859120652) (lf 14966579343)) (node (lf 4094009373) (lf 1117010368419266646) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 900815587817930792) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511283) (lf 1107970729612066824) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 31338833158153) (lf 107212853329948) (lf 10067050518) (lf 31338833158153)) (node (lf 1026937276495052932) (lf 639016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 810742496161595436) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 1130511268542185492) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597575) (lf 1148555360443678910) (lf 1130531059885998102) (lf 1597575)) (node (lf 59926403915789) (lf 963857187447791646) (lf 134151425392676) (lf 59926403915789)) (node (lf 48933703852103) (lf 138550008840236) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 810743595673223214) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3211577) (lf 1071964473856475204) (lf 13624270987)) (node (lf 1482805) (lf 1116999921649516590) (lf 15838576728) (lf 1482805)) (node (lf 62127843434573) (lf 14362001486) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 7822284278442500816950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836371463) (lf 3228003) (lf 82472499068936) (lf 47830836371463)) (node (lf 66524279119913) (lf 131948912148547) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068487) (lf 774706002561171486) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 1144030862041055310) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 12886237248) (lf 8707800028486463782924) (lf 1466531)) (node (lf 8523341879) (lf 1144050653250650179) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1116998268757737512) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 1044920335097200652) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1071946881670430756) (lf 4630683653)) (node (lf 4228243495) (lf 5100601379) (lf 107764488110136) (lf 4228243495)) (node (lf 99135754527527676485877828) (lf 105565196386356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798663) (lf 8855337970971087274030) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080497675) (lf 3293509) (lf 1130537660177088582) (lf 2080497675)) (node (lf 103916265447573) (lf 1008905283517022260) (lf 103916265447573) (lf 103916265447573)) (node (lf 16107839688) (lf 131956428636256) (lf 16107839688) (lf 16107839688)) (node (lf 1135039063399366828) (lf 8855337980866691924032) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 963870386419851410) (lf 3195253) (lf 101164197019656) (lf 963870386419851410)) (node (lf 516123) (lf 123158389325902) (lf 516123) (lf 516123)) (node (lf 66526426865737) (lf 86866653708318) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582389332) (lf 9372026971011221946454) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1368103) (lf 15033720928) (lf 91268994875406) (lf 1368103)) (node (lf 4362575929) (lf 117658213859356) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 139646433067048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393785) (lf 1130494775464869902) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 1130533259983028262) (lf 4764803079)) (node (lf 1071952929991475342) (lf 900814488306286627) (lf 134152767569976) (lf 1071952929991475342)) (node (lf 1044949476249731208) (lf 131953610063926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642281) (lf 9371909855430677545006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 122889) (lf 3408207) (lf 138005084799064) (lf 122889)) (node (lf 30239992635415) (lf 1116992774085738550) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 1080949679992406044) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 9298276011418640646208) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14832345229) (lf 3473789) (lf 5534662810227242549260) (lf 14832345229)) (node (lf 1400987) (lf 1117009266760155220) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 810742494416699432) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 1130511267736879112) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31338833174565) (lf 17046683715) (lf 7674674278363839266836) (lf 31338833174565)) (node (lf 46734412128261) (lf 123155906297886) (lf 46734412128261) (lf 46734412128261)) (node (lf 942187) (lf 1135039055815114792) (lf 942187) (lf 942187)) (node (lf 1121531563521933496) (lf 1130538755930636302) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1130531062167699512) (lf 13356032135)) (node (lf 7583834157) (lf 1144021519279570988) (lf 129755660517446) (lf 7583834157)) (node (lf 100344827939109294114947084) (lf 116561655005256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 1080962874132234292) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10182981059645083369476) (lf 3359067) (lf 1130538762373087342) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 109964249645128) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 9150449837458353291292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211025) (lf 138546787237964) (lf 7584211025) (lf 7584211025))) (node (node (lf 15100797085) (lf 13087522846) (lf 747674509863337996) (lf 15100797085)) (node (lf 12953559213) (lf 1144031961552699459) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1116988373152940072) (lf 6241820749) (lf 6241820749)) (node (lf 69826975260759) (lf 698136016963354636) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7046897705) (lf 1135014318951071772) (lf 8560036937906308562980) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 16107044904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 864785691555921964) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 1044920335634071572) (lf 14020088513050675216444) (lf 14020088513050675216444)))))))
set_option maxRecDepth 524288 in
private def p35825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c9fa53fb90421bc29fcc013001e04ea9fbd3af010d4fd631b8067038d4fce38f87d70f65102e1e9840aa7e304a442dc887081f24e442d42d580f2103a168c2d506920b429f7c1490fd6167c1d28815257a05aa98bc07f262d4fb6226861d0cf5050e2ae85570766208209fc143003604fa9f5c79709e14fa618d877398960c8461f476d81de043a35fc7730bd21db235dc6bf0bce1aea446c93d11193b6e39b87391db54f9e9f38ca3094232529f3c4b5095232329f2c6350ccd13be2778572a7c71c7c3b553e18e3e189c3b542f185e20bb41b253df875e0c02374c5e50bce1ba29eed24724961bd49244ef9895212e425a8ef8925f22a449741a7832200e410f81a6a7b7042c16753d9812e02d23dad2e306ca1c9c14e47b18f6217c43da53d787524caa9eac0d10416025c11b53d38d3e4a524b5c2e912d6226e4a7889aa7a31df43bc8c64a79f08c411c820b01654f363d787ad05fe14929e5c09701654f260a8814b01654f1e267872aa78b231449fc955127d4f0e04b80cea7830674105802aa77f0b6c0e353bd84761baa9ddc01d0c014a8e32183ff87960ffa92ed25d24ab1f243e39254a4bb49743e692a2a7730f2c0358400a76f21f44a0c93912814ed61488364a7671efc3de9250a763066c3288600a75f1bbc42153ad8ca201c40eb487990f225544224891928e22429d5c665275307149d3c6ef124d4e96461895310854d9600d9364a747082412d53a189ce2574475c94f11d51c9630087f50e4a15ca9cfc6450cf925660c89307035520de4ac8837121e170a4a6c95d0f9e20e641c894c8ff715ec3fd43e387920f8a1fec3cb07f94e764a988c2a7370b6c6c653998322069a3fec7e90ff94e5e037808a8e431fd439053958792182421683e2a72708241b247218e4215ca9c8c2a30c1600f40d4538f8c1210c4333489d8646220c4a9889ca71b1d94404538b88c615e423d40bb8b720ee441140b7816e004405d53898fe616d43d48820a70f05241d080c702d94e161d687f30f1a20823b0c7610e9e18029c1c7eb0ef220429c0c3790d4a20029bfc915122e22c2405c7f3075a16c4410864d07061634405868b023112062d8937a88fb11f42a68480a6fb1fc42c8875710194dee3f983ad1045146628c930f10dd04663f8880910161c7c31086008227044c0098118812706640238629058a06ea048c093001e0242415c021003616dc0674829801a20ac41453798d22119a209c07d08254dde3f9878d1042158439553758b8a205c9b9c9651219104e1e985210ca6104a1f7c61d07dd4dc60cd82f303b14dbe37e86310cd14db630581a6a6d72fac36a8c0489e30ecc40f44ed89da13c42b953698702061a9b3c171027a4d9601080cea51f0a641b252878ebe1f8a926d287248a491c3e0924ca50f4a1c94287c5251d4a1e3e687c3250d4d8e9a8889e91fb254c493482f905e23f42a2536181de0502412c7f310494d7e49c88a0a6bb0f440cc805500554c069ac8666928708241174007800e0004980485392aa214a419c83312854d6e7ed8fd90ae54d669a88928a6af18ac02a83f2a6ab242c45f535382e204ec01080cca60303fc9808544a6a3255443c534f82e2034a9a6c30f17d94d2e22393498c924d129a3c4e118fd25b602882c9022922060b8896c906b20d444040a182a20282988c93911f921ae988886a881b0f4c206534587a6103a9a1c64f2683195c12e533987a64ce2998d33110d54cfe3608260a67b124c99dc83b10e12106420886a8ff71fa43fd496d819e008409d48e192da238299cc657081d4cde32a81d883b7066c0ed533581de04ea999cbd502fe2ed246ec8dd2663259c486532f8212040c015532d8e4e1eca995c20904c14ca61e98412a64f06040c18ba8a64b4c4c2e2532387a6195c20953218336195c0ed531f84121acc11a531d92ce237242ac93910a924c64a38930a6034c04429531b8fe2202a98cc95511714c5e32b81d891e324344b388f0a62b2184487483b90762382420c841121a1712989d2c5121d4c464b3895691ef245c47b530f907223d2986c383078d4c2e5f3930998f205f45e45307917e242c43f530586fe4b82981c54511724c064aa88faa5ff225c4a78862903f1fcc40f52fd9172255449452fb829a054406752f98e6e0dd43ff52f7912e253c4ae468584120972341c6830bca1a1297ac5f10bee1b9a979c5e50bce1b9a978c83d12c14bbe051869725c14bb632687aea5a70ddc96952eb92ca255a974c7eb0b521b1440852dd86e64b72973c30b25cb0d6413252e3833a067c1b252e1841208d296fc88312a622da964c7e925914b763f485890e6e1ffa96dd2cb07814b66456886192b6218244ac95b11294b5e1ea83d70ae54b5615892cea5a716243508800a5a30a44967c209070a0d92966c1470b12055a965d2c511594b262c487fe9237189c1fa48b390ee1bbe4a988828ddb1bb42f786ee81ab030c95f40d381a6006406a483f907e22ca413c8271236178a4b6c93d12d9223e4b3888ea58f133427d52c592b6256295fc7eb257d4b0e45592c192ce21aa95fc5ab02921b141d2881702da4af64b78873922e21ca426c84d12cb259c4b252bb92ca259c45548678b3a16846a4483d907a219a95cc4a5256f16742e252b5828e15f41b681568b9305242d0839702d5171e2e485490b8d) (ReplayFast.packedGroup 6 0x4ea2999c63b2845227602e889ca5f301aca3352d380ea4d4a440c0751101259e212948c92b71be4a3d495587a2502a4a7c06b28ad25261e59400927b01aca374939877a4fa20c8c19126d9248e3f4938092431fc49c6480b9016120248fc5a52705245e24e938a922b4c9c9994157828e055a0b3c14902cd05b60a4816c90071fa440141a5832206920d5c191035506a60c881a882b3051c0ac415b828e056a0aac14702a90f861e483e087cf0f241f3416f829205ba0b5c14902d505a60a481688393064c0e44401879610020e2c1930389070e0c981c290271fac40948198fd6206240ac7eb102920463f5881092171fa496949098fd24be23ffc7e90ffd20063f48800902f1fac40b48b58862502243ac8b510e921a645a886890a322d442848a5922e2292483c9171229236648b88d88997242c2654831921620c2465c90b11952176485885c91af24f446b484f927a213a467c94f119d225e4a788969127256c449482d92b620b2469c95b11a5229e4b388a69133259c44c490592722522147c955051d178e49185e2920724842f14901923e178a2aac9090aa923fe481855491cb24142aa48a791fe1552452c9070aa9224e4808554899723942654345914e0d12416c8a506890a3e449828e801b20b4006483190620032a39c06528e552be0379460a85301aca145447884e511a16ac3d305a94f1e3fa93c6834f18440d352a380d64a8a9bcc3d526f14e1e2d59386a72307e49c843ef87a20fba07bc14f01ed1cae3fa872a84270674109481d8fe62072410c7f31041208e3f9882283af066c0eb41d583360752233c3d508cd058e0a58162837b06640de41bb833206ea0dbc199036d06e60cc81b883a7066c0e943f187a20fc21fbc3d107ed1a563fb869490131fc440448078fe2201a402c7f1100910461e98410853b067c14e44d787ae135a0dac199036905ee0a6817a901b1fc440652c986f64b221f9c3d107e54cde03d9336a8fb194ca3e542780f6509a9c4c3b3271102ee3f980baa64301fc990535787a24d5aa4cc6f30dcd525e218949884730bdc9f941c78c6e064ca4b81c6846708cc1a58238a95b1e743f154ab888a4d129fac0670326517442d93f4a953194c9a254a780e64d12a04c03f28114eae0f493aaa94b01cc9d6c64f26894b4634586b691fb012422a48838c6a220c47e93e484af188c9df4253875e4b420ecc07103364eb4328825304ae0762a51c29f022922a60389438911722a4445543183fe147a461c3b50315220e0c983cb1106230c0e39431080107660ec94a185d60d92a4fc271186d4ea60f4819326de090c9d4549d8112004406853ab8326090c37e93aaa74f4e9c332549b8c9a1a2c3005499807e4e3c97e9408a92f4e9c333533783360bfc99b536780de4d9a414c829118952560cd82f50caa0752a1cc19b2871524e48788e992b623a2a04c3c90c125022a48c035010d52261e5948889e7195417a93f289df13cc27743e587920f92a47c193038d508e0c99473049a508aa46c6070f8e4f92a43c19b290d522e0188086a913142420054118326504298bc19b05ea4c5a47ac5150aaa23d44a78902a90f0bcc98b548580f24ca2a41c6090c621bf433254398caa50e2a40c68d0ae551fe1138364a64701fc991492fa5fa4f92425c92f1095147e38186648a37147c28d49259116178c4548924a8fb0f4c03e85210821247636b85e3126a255448e53758b3e4dd24a3c3bd030922e630984e50e8922760f582db113a22e249bc947126d51ee10e860f08ee517a9f8c05f01d60b8c28993f12851228e024808a9143259c4518344908f228449c8846a8f3138c2a25477870a0b4aa3ac71f0f59519e2849466a8e718ec24783fea8e317dc3755467879607ac321946728df0b64a14546d808a022aa35c19b262d1406022808889fb13f42ac8500a8d31e7429443f587a20fd2a33d41d080151962b485630a45518e23b821d18215186021808892a7010c0454129807e138407583e5025222dc42bc95310ad4efe1e8804f07e50ace15f82b306c922e60c993be8a8f22e4270895511f6151aa2fc6870d4d51760758128a8b705c406754598be617d4015545787960b8ca009429283b5074465545582e24f0aa29c845010d146e28d8572a8a3025c068544f84760342a26c15d009602caa25c177019d51263c68600a88f017ca1042fd8e460d9217cc2f905fa0d92a22c955123a178a45fc19b03b120ce41988bea8871924221861d0d01510646586d7121624eaa1fc021017150f60c9805d277f19049df543b8d161ae2a1cc2f503b150de1e4803507c950d634586eaa8671c2432286eaa863140c16b8140a81f503c35b542f90c221b2a16c21106c9045e0b08116a85700d429554298326190c0e354278c964dc2a12c23b01ad508e465941d038950861e5863f0a0e1002a0fc0eb024950764858888a82f232ca0b8660a837181433354198bee1bc2a0bc90b1259505633383ff28274e74493541184860712a07c5f70ed114ae1e4861309be0f92294c5290ac214aa99cc07f267150362668526a8171c7c3138600a81313841f2491b87a2246aa03c05b0252000c0435405809605749e553fd85c64ff2a01c5091901500631f8513080121269f2805f125a021c184c90b10910c1e183835106114ffe30d87db0d014e460c89390a7fb)) (q (ReplayFast.packedGroup 6 0x2940ac5271885e10b48aa443ba4d2451c21d9270ac53164c3ab9627871e2022b12d55b0ae557e62ca95f88aa718a40de44698aa611a427456238f2a098e2da882084bf098c1a9825e924715e4adc8922ac431b84b0e561f8b6258761db8822ac37235c43856198b1a4c6a0eac65503a9585e2bd8908ac2b135407b561387064c6ab08c1a30555583e2b78364ac1b0e942d68816ac1716d49bd55c581f25712b04c37702b61cf443489632bf5581e2c28800ac0b1c9caba533f817a4cfab01c625036d58063cb8820abff15dc29e85beabfb18a4312880cab23167cac855fb8d4a161440155f9871e4c6aafbc58512454bde39e92f6abeb1b849f555f381f213a2af8c46308fd57be3ac8808a8771884a1d53df83964f7aaf6c6b10d561802ae6c5a52b9957ae1cc8814ab9f16a4ae755e986ea1cf43ff4951920e2542aecc38d2bb1579e10483b704c157962d583a52b9d578e3638816abc30a4416743f58c460fd2aefc5ad2b2557762c68808abb7236423c52f786ea4bdc3ff486f913621baaecc58d2b75575e31383f2abab19440ea55d38dc20edc12e807704c157464b2881691df21a447755cf8d8a205aae6c7791029572e11795c98c4a06eaae3c4cd0a49571639682ceab87070417355c188c61252adfc0f905a156f603b802aab771acc98d55b992c2241c2df55b7a6761252a6ac64d29a956d629b85c6ab670e9440a95b1a57a05b2ad7c653081556b62d484632b4956ae36a8816ab53259440a52f7a5ee0abaad3d2c51211569640b88e10929568e16983590461568626684f6ab3f0d4c118559d8b021cd43ff559b8b52564aaccc73525914bae97587feab2f23ac27355958f0a2052ac9c39f2b231dec40a42a1851a2282110c2a104415626ac4847a82b70dc42bf80ab01f6056aac7d58902b55636322867eab1711fcac4c8d710c923de47b896e91b323644b055878c5206daac2c4670ae5560e4af88d708fd5606117820d0d6d06d602881b4aaff046c3ba8304aafb01742138643274b021c9d28400a607138401f930307c955ee30f9579808e06e2a5cc44b29714d8ea9f82a526c555de32181c4aaeb03c414e5573aab20d92ab8c3b90b722082ab7c0792759531627294c4aadb20ec472556b88522fca42ac07710a951c62f89470aad301340dc55538c56554aaa3c0512a8d528e30b94a2aacf1c8c14e41178096045aab2c1d704a622fa9b8c07b26e1558e0288629059206eaab0cca3093a32faaafc8f30a2900e63058038aabb18ac02a83f6aab7026c9bc55598d26084aaabc5f70bce1dbaaaac60b0c621bf4a8f8038aaa701541fa555188824efaaa7c2c3021d552e304954aa8b701d4a2d554d8c3a11349df491b80a6246aaa5c3e507c615fc264954988fe235c47244438c3a110aa08c63d2821551e30f9545858606eaa9fc2a52a7d550e03e9348aa83185c1f144478c92111aa9fc615035154f61488304a6c74d8c191553b89c2543a223c44705a9110e22183f2aa73195c0eb4229857a08a2a9bc07128c154d62398bf4aa67215c43b4039807208649cc553180ce0b64a47552f8c5206eaa96c041083606a49ac93e4aa570a441d78304aa53155c29355278bca4d12a92c5e50371548e1c292e0aa43187c0dc551fa6a224a4332551d918220d40d4551b80d6190ca08551989c20f92a8bc04729a50c969b18324845308a40da53aba7561002a8ac509083e1002a89c047011554460238232aa1f185c9cc930707c95436325861f2a1722fc0eb81bb04a606e2a84c62b0375541e31581b8aa0b5224284882f905e2322414c0eb012a00dc1e588292911540e039844b011954060238088a9ff01b404554fd861a0c1c16c8d90a94701041f281a909b2528a383c6370e0d53ee31b81ef038953d602e81ef2915502e321806b0486120ca05544f8c8601ac377944f038924be304892f28ad215612c8854a96b52d4a2b53958c6a24a44939319273a4e5425083fea91301a4a4454e9a9ea46e2347c2270d1e53a2a7cc3a7078d53de2e18893121d53d60709212a9e70a4416554f184221802a77d2fd0cd153b607b802a89eb13d41fb54158c6a1824a0a54eb8d2653a604c8212a9cf4bf4330493d83ca24f2a72ccc70a6e32daa00c64d2801538e2de8188a9c3191430c87090cf9537e26c803f07c953762389394a9b70ecc1b254d982a6535e2de8186a9ab4bd43db54d380de0222a0bc6050e02505aa68c6050e021982a67c64f2651533616384f68a8f151c45a54cb8a5e2fea383c6090e0e199449386ef28f5532630487cd038d041608280f6a98f181c3e48666a8af00eca2b54c58c260f92a61c24103895306024861d07e552fe32387d90d01216614980f690a7214c42c54bd80e202329d4d3a9240e07a48fd466b90ea1552334c66b0ba219a248dc4f5123552ee039840ca97301cc9c554b78b7205ea973c3af25cd52d697e946ea96751bc304803f12524c641f254b18a6e3202a46c63507fd51ee03182410c6e0712a37c6090cc9519ea0e9428a8af11cc9ca54318fce1c7c3f2542380ca190c120940ba7564a8aa04c6070f9219aaa00d2f50f594fa6962890aa79b0b5c3db53ab919a222c0e253a983fe07948ff48558ca2075a006c85500194e3632b8410a717192420853838caa4f32424c42910914e0631b93aaa6db1814a1853538c6e) (q (ReplayFast.packedGroup 6 0x334e5348f570072003c1af834d213607a47b5861f2a421f6432382350e1e19f2534c03900de01cc0368cd314d23e5c06d8fc699a73e1c06d8fb494d300e40368cd30a1200e403785670ada01cc2928a6899a759947cd4a6986aa00e4036835f00e2096c4a3cc3104de2fea145c28b1a5603146a2428b818230c201cc28b1ee259f401c85478c46012422783f28073151c1a6835f1ee235f4023822f1af2251c022802d029629a47c18ff51ff6086401c843119a621fc05393552a8129a62b6855f008a13e40238be91f2608647cd84e117f1251e02280470106052c2af856d128e3e247f5903509f213846b380a519b1151e7b88d7d008a011c6bc8a69029605340ff81f52cf640dc8178feb287241046c19035030e1f042de85469b0759ec0fa8431206935f60448f709af329a47cf92fb01b63f42534d67d1ee20a2c1af834d0ace0d5430c870f08a619fc322864b0c8e3d5412e8825008e29a41178a8d1bde35f46c18d791aba1b147d38219207d37be1af835504ba09e46f88deb1bde1b1481f81dd20c159ee84b81f520613e4eb3d8f92a8671a2ca19567f829e05441e88049005559f686992fb2cfa03847bf567d81ca434ab37c35f06aa59bab3dc219206159e697d935aacef052c0a68188aceb18641ad856d0d16538430087db0fb21caab39c749101159c6362935aacdf0974534566d829605340c350af86520b3a849d0af084e107484950afa11a10cc857402f806600bc7c4455380a2154ab34c415275a59a421e8435212559a67b0841b1eb9599e06f8fcaaccb036c7e6534186be0d540a8814d01ae4d0416a5663a5f63eeaa66c06b270100e60fa8038a8c7017c20054598d164ec2a12c3d107a6116a84fc14f0296157c2b68111299a043a848c6330f82199a82ec1ad045d40ee02f81f7010d3e8e0f580869f331d5c4044f55829e0544a2c4e138bde1af252cc5072af928164ac83e2851743e4502834d06be08d41458e131f5e3dc40248a5928c6251c8498f5501ca42427aac4530892425c7aa908c94b33ebc10e905d009208744a3909314b24eb48468f55212e1c3425f4f558c221c0c0fa8635084a3d527b8ce131f5e036c97d8f4a9eab547c0d34a5994b23042709c0e31f5d38360a8814d1bd3096406b493392664d541f14947928e01540248f54928f3d74023903085170d7c1aa828b25f6098249dc8cb127521ee2d0962e85170a2c06d8151029a035c7f0428b85160d341af8235140a384c7b88f991f123d1c0f9887a91230174a08487b869a0d7c11a8151029a3e8c6ae428b869a0d7c11a8a051c263dc47cc8de91f120a2c0fa81dd1f3e40ec7c5428b8c221be4016814b029a4e6443d889114d23dfc1248947051537a65028049069a0d7c11a8e131ee23e640a8814d1c1a37a40d3887b1262256c06d80cd1f8937a60248151029a40c423b8de9049203347dd4e0d8092427c81884771bd2090c706902ca13f01240fa81dd182211dc84b903b20953dc67cc909f00923dc42b885670abe15b40a8814d01be035c9ad509f9f4e427c82ec4771821384e1a6835f046a053c0a8935d1c26427ca318fa6a077192c0eb4e1382a2053c9ae8a05008e0d341af82352cc605440a6821d207611dc6f48e0d01ae2a32706cde90ace0d540eb8655104a384c36a8e0ca077038c7ae4fa38492035c7bf4f999f3259947d14f998432087481d4a8d951a09241209060951b15c42b3855f0ada3ef4121935a94d305440a680d6946307749094a0594620d341af82352cce053c0a88a05043608747c48199005608747c5835f06aa4bec12d8f7f14d209043528a8c94d33e2c1af834d06aa157c12d8f7f04824c6c5524a05869a0d7c11a96671462417497d8a0494c70e5c1e04a5994b211d42388f9294b33e6423b9090940b0d7c0a7835502a2053412d8a5914d200ac5338a05284a298a534c14d14d229945039425818e3f1423b8f7ea16f40dc228909ba13607740f98f56a13740b40f38f54a06f40dc0fa81e9205940de81b81dd20b141761a6835f046a05440a783d1005605345028a6706aa4becb2b8a59018e3f827ead2fb04b528c61a6835f046a599c0a781511f4641747ea802b033240ec10c81dd14613f561a6835f046a599c82e8fa302a205341e883d3213642dc01d864300d6509481d82190c2e07749cc8fd510ed50962f581b89fab1bbca6181c5284a3f52b33c14f02a2066c01590f92cd2599ab35d51f032159a610d8a651f5e0f4423b90a8accf17ac0a59667043a299405389e6accf06e47c44a59829e054452c8a570055599610d8f88acc7011c7a38151029a037c0678f7e924316441c48920905f141c4179420836f0b140db566181560562b2fc3d707a61492b2ec6230c4213dab2dc5b70f3a04dc29348af871e1654b13931b0e92592244dc89b115d59663fb86910ae5595e0ce819b04b55956086875f09f9594e0978135005559462cf87eb028e15f4449564f899a13e22a9c2c90aa559361078260ac9715e4af856498d5e1aa430056478ea21d8c30056458b3e56449b985c2ac8717c42f2876eac83117c22b8649265158fe2be962aab230e7cac8563d8afa58ac98a85c2ac77129c2ce96398afa58acb1bd3150b8958d606184a702da4cc42e3485190a22462b19c66f08061152b18c5690ac6149ab17c16d2c5b4cc42e1562b86ee) (ReplayFast.packedGroup 6 0x208436e94489f8b0ee4a5b47ef806a182431a8087109221144219319273a0f9429994628fdb1fb43f788269f830cf419d88e482c300cc3058848822f012c0b0943f022d3ef607895669f770174a7d4fb58c1250ac3e394e69f6711244a94fa7a6324d44a5144f580a613d27cbc1ed29913e3e03793609f175224a0e95309f133e2410081e723793e2688a81e922353e0e88a81dd222535fe6bf82711b3d05160a7815102893dee3458f6b8c9e1b9a7b2c621281d3d7631987bb0ccd3d1615481a89c9f4e9c0e24e4d85b2071a706c04f08b537a630484312701016602c8f7b1bd200ba05cc617017137a672793c8951b185c0208a8c8173010405c4d6780d64cca546d4c5055254722b8c64300d61bbc9de81c4891b010430b9398891301dc9e14059805e01649e443f5803e4eea05cc3e3260e4e6202cc00f00b20d7c1aa80b90c960fd47b5826103ad0fd602c80b90c9643e430c868b0e12123205cc0b921f2016430c8d67001e59bc06f8fbc817302e40078039009e01641fa90f9037e017484984890ae259bc5468de910861bbca0881c50c8642ea6f4c02d010d15c638786190d1615c2244c00f0072013c05c909321f2016430c808307ea122422b87092b19359e34587090ae31914246c6b70d16005400b834d0abe39343734489837e003cb3780df1f8e3f2ca058fd881730164007934b01ce434a02cc08321f200bc02c841504ae02e42148435211a4f24007966926823d120a2c199009a00aa02cc059017300bc0a693c9001e037c9e18fd080b300bc87c814b02a201640738489005a00d40198145017237a47c1448981ce01640178489091a15c46b3848d07a63d74706804f1e8915c60178059091212341e985711eba013c7b24571805e01640738489091a43e40a781511eca4d746f49213219a414c30585709ecb4bec7a2c0df1f8937a63119550891300bc244848d801e4f22244c48d01ce01642448d679ace4becb334d67a1f20d7c1aa8fd51acd1226246860925f6037c7de84890ae301749c0448d80b200bc246807f06be0d5497d82611b0512361e98f5d009a012c03f8e0d091a0fd40a580b7042a037c7dd953b1f99123606f8fb2891315c42b3855f0ada59e20a2c82920610166017814500b200b49e44059829605440598489009a003c1fa821500b24d440c880df2cc50166a298151029a017c02e8059209e37a47e34489829602da0a2c02f0ae2159c2af856d01be039c7b2814526b63dac9e441458c6a0fd40a586fd028a4f2405b802d009e013410a90310c1659aa0a2c63500be028c1fa8145029a00d4a418929124e4c649ce83ff0802123424493c92a96003c9e18f449ecb0fd40a590bb27923d9405b802d009a423410a903329064d640c84f83845a484a7b5c00f25f5393608c856706aa20826f7c60907c5359e345864f0e161baa45cd32510010fd687c83f5005e20a6026882887eb0fd47bd81f3208520ce41988b89053189411681b887eb0fd403794af00710fd66f788291ace02440a5814f008a043c08883f50abe15b4229845109ee3dac3af94e106be0d5412e814d01a63932414c8291bdd3936a7481f103ba411a414ce4f07ea20a47c18451089639340388f87a79200e2726ce4d03ca3e1a7c1c3f51c9e20a4a5e81e50c3207c47c5902c9c9b079480648299c9a52f441490469c9b41e47f8900f0ace157c2b68451089613e483685251f0641c2414d00f00ce064c83c8ff10ace15b4046806d00e63f0429290710a12190c726854704ae41d47c7841f1051393683c8ff10abe15b427c906d09c210647754def9bde0fd483e8d6703ca41626f7c3f51ace07fc0f490469acf01c47c443f586be0d542af856d1bde3e24007806d00e201cc037825b201a3ed480b81e903ba090480e900b1ace551c049902107ea3f9c81284ff091e404c2728e4c9f13518401c4def9bde393e0078043007137be7cb8f891bde0224036807100e6427c7c381dd29d137be7cb8f891bde023cb3f819b216d37be311811b06be159c1aa856d00da01c4039825b216e40dc6b394bf0a5a53a40ee8a8d20a63ef482790671bde144c7274f978c4a3e2e7c581b89f27193437543f58abe15b422884fb07e93e2e116802e9f13151c08d85670abe15b4048808908a611240388525213e13e47c381e9212e3ffc8598f8321ad3e1e2b6855f09f2159c08d852520aa413c8258fed1f0714242708caa9eef1f144174f6b829e052c164810e9ecf1494a014f65809e4f227b0c35f069a052c0a880b3016e01341184f5d829e05440cd807f00553d5e2d6816c9eab18140f786649ea3198497e94569e97159c1aa88229e8f16241bd88009be34b0c1e04def890e121485d4d8380fe54e26bed4390a4d35e643489631001359e00e801f0c8a59d266cc1e501ff0b646b9400d801a03fa669c6190cfd29a63ca8522805f29a4017803181b6037c7a3402f94d200e40078cd31e8e3dfc03c807700ea3e5c7c58f8703ce00bc7c78f9b084e4be2017c02f1f361424abe402f829e052c018802f2a9e3e0a669ca690072015c1a6814b06aa053407280e31eca3d2c03c807700ea3d847ab8f510c8606141e38f670a12359c466888b19b209bc66981c905c63dda6b3cf570c860d7c1aa814d08021054212841901a63dac7ae825d0c3a34ae386958c99b305340e2823b01a5)))) (q (q (ReplayFast.packedGroup 6 0x5bae1d096caa9eb0e8cae64db786f6054ca7a92f11b6d5ba615b8364adcf031465056e5a44a44cc0fb9200adc70e140d6810705955276036949cab2b02bcaca56bfad7e31c2b70d69f26e254e47e256df808608ba82ed05d01115b760d686b704615b26104825b0d0a02f436096c91ead0756aea81d5103d5b6e03794d32db3004c0a056d7839a0972b6ac26104b61944b69c071117d4176a30905cada34ccc36d86df25f256363fa958cab2b0e140ae80ad2b2a0b2ab67c01901655b3602282d0ad971b1ca8a96c9a57a5832793c3b71e4d5b1e3cb9570ad8b137c91f56c3a7f2534ab60c3b5259d4cce3589332ad7f0a0c5fe56bd815e08bab5dc137060950762c9941cad73161423a8800ad6f075499081d300f614a2b5ad12903c64552b52c2912d1a094c3fa96a4aa9f03e4aa74c83810a320ab59c01727955ac61ac82d2ad5f0dbc3ff56ad8f522092b55c759209d5aa61628230a683052c9a08364ad4f1acc7fa43438686204ab52c29104a60ebc3fb934a9f8f036489f4f278dca1b8cac64f1181761b647e34ef99df23c442508f26ad4750bc7e856a1a5ae0462b4fc3b70dca097432a943eab570db47e8551d8d821dd4a1f4dc38b5256aa6c9cddb1b26566c6e145678dc2159cb4f95e70d2e5472b4fc3b504121b84ae9943f28721a12b4ec39729355a6e95e816aaaff40ccabf816aad33067caca569784120edc3708fcd2a9619543424db79bb24d6c6db568b87325a2a99fd60d267e3d5ab4ac80125e23f62b49d2c510c216247ec880101461a5ca91569186a20b2ab47c7f7041a0d92b46c385035e1d7416655158b5a5452b45c95712c65a2681093a6ad0f1c2c11843fb89460fec2495685840a08c21a1c34304960b9ab41c3a102d95a060a78293259d59fe2c4837b2cea055aaf4c0cb2bd159f63d4830491b357dc46c9634acf703041d0938cacf301dc0685675a5e24b22b37c1ad279559ae9e7800f27a920ce38e87bb10654d061c28223268159a60d78230accf0e1435881af046d58960af9624accb01ec0eb557daafa21b2b31c769059d598608081070055592e2ab8162a7b70e1c9ed56358b0a1a94a015627870a0d6415b822eac33042c0c65607851232faafdc35906960d7ca7855f186b20d2c16655e9819200aaaf1c2950e5520ce4199070ab8b0b341678051037156f600b80889a0f16142c48d06ab6708241c2868504c2548c118819b012e01dc7b081ad2a164b3c2f99595852600aaac6c385259e4b8c14a86009af30de42c48d7926b155f64309358aaef042cb27555590520b4aaa7c72d05a5503e3d3940eaa970974a9c8260aa83013c22f54f1a5c653c41b2553b80ee50e2a9cc077117d54b633c8718aa3b1fcc06983b7041252c4ae993c2aa330a541b25515818205b2a87c3e90ece18b2a83c5e90bca1ecaa7dc36525c608343005453870a514aa7acdb71fa233722b3c3850fe60edc37082090d0a574c11882b128724b3c2b38824a9cf115402494d2a98b4f54a62807908b95326a698fc4a98b01b49ea54c3809e0fdaa60c021028135ee14182711af552f60368fc4a96f117c22a8073265152d603881d2a96308241c2805925aa08baa51c09d0425526e06185ab02d951eeab88f930175514e118944985620d92a1fc5b907722092a0ec10b02c550563728600a81f1e84300540381524ef625095f0a7770e4c96d53a7907e0f029cad2c901f21cb427e538d8b4e05b29bac8611fa14d861d88364a6bb04842d3816aa6b71a7cb0353598b1258aa485c90b0b124bc4b15534b8c021e440e68302a68f0adc11b47918f221e6c300534182ba0b2a999c385035e4c961048230a5f31b6c36f8600a587105c9ca525d8fd64dd23f7c41b0fdd3ed621e8fb49f17190c7c5525388664d1a7aac6371ea911a62a68468a37b1674b1a4fa380ba3e8a81dc427207524be30b952c88431084497511b885a52d2383c42d0e0d3e5e2188f96a22b106ca0a50358ebe40d2889c3a32bc5405e2c990169ebb181c7ae4f458c2a3d1286bc49d2c95434e2d695b2a16f10f4a7a50b383ea5552857c0692a29427e020950ea13700fca8c50978a8252c2849c0632985132e1e784ca851f065c147503786ee40da819c5ad206540be1cf902e9feb0e247fa4fd986f63f627d9c0731f6542360209540a0fb01acabb41b78c5206da83cc5812bd141d6219942aa0e300fca62506d86f257ea114c04d0451419e0f4947a929301a44a45061891e1be431d82490d0e1b5a82cd25d0f761f0c3e092529f7b0aec7de44f58c4e13d282ac0552a0d414e1c19618a09f1654b13504b88a25302823c07f2719410e1d6937b29362082820c3a5258225942d6903302d61dd408d8526a07f15e425885c4a06f161cb304257a6ae095c11741098212058a81ac291021642ba819c3a5102940c61bd858910c24b140ab95c5259140be2d29594a04b16c41d98820a04316b4960896502d60b7440a4fd18b0e3f4280ec59f0b85405e085875f09f5404e2ae8162a01f166c2be85c28a331b8405d40959f3a3e6c2b940378a3205aa006c095006e0032806c5a10fd617149ba890d0d824b049eb80bd02d93ffe2e18ffba6e620527fac759100d3fc612e8261012e56f27f5c36f2b393f662c481589fab16f40c54fd1814e05627e6c3b70dc2207a7e5c79328913f1e1dc85b90176) (ReplayFast.packedGroup 6 0x574b8657358032003c05a52618f624982810c39f2042217ab99c5ad074a05aab98c3890eca16444064f57874a3d5ab97d71d008e0b2aadfc72d2b7d5cb62259242ae571b0405e825e856f0adc60ccc1917f95ca609993de8367041c0d982d0ae4f19543d957258ef6030c8695723833a066c12e572183964f7c03a825eae3f0e1ca0e810b2e190b9643782e4ab6358341d285ad2b611226130848904b9595e0679656ae3b0b2cb8581b8aceb1e1440c534b85221d743a6934aa85b1fdca164ef9875259d2170c9651df21fac1ce8149258225947ab82e1017a22841028260825b04cc096802aae370e74a4d42e1873e16b481982e102d554663fa9518ae33012c02682d0983309e460c571784c2096c32888beae2b0e24af75559813a55626cdd2e30b2a052cafc8d9b0d1602ea397c72f104d52f6a5e808aae271404a308162acfb0ee409b967cae2323dc28a4b1d89aa15ca58ccb19163a00aab87c75f27b55bee3af85932df55c36b859569059555fe2d683a525822594abf561bac364ef2b00c3b32c015c2e1658629059d5c261d88302ae0f0a449ed536185224d82b7ed6e72a295bee08592c6adcf21cc1a256e1859a1894ae256cf86f25672b64c3c70756061a44cc07502750d0e1cd896511320d0c45056bb80da0222b59c6790fcd5aa696592c8ad430df4b5a569385225aeab3ac37d078d59a62db813702f5569632987aeab3f19543d75595acea4d62890c8692df907e6895912103f244c2ac6c55709f152c62b5855d09f151fe42f934187464b04a8a505d8b724b5a5c5c6b32bf11df696c83c0806f1df426485a7006d159ea3080432d9d0ade2b38b8b031a062cb3682b720ba0cd41d88fe0a0bb159c5c58e35ad5606326bdc5a92b49230e104905d059301b4038825a857322fc12d42b79af608245c585670fe20e14461966d031a062c96792e304a6165415b82bb05720b240b186b30d5a366c71a85f30dce552a71ac7f10b2a0b2435682092d7a5a04af495952c8e073c12d48c39af62e2c46142c9870a0b249a08359057208c2164c38504660b240b142b78b2a1fc41c2880d1c6a0d6415b969305a10ade1c282b725a938d61c28365044a0b326bdcb8b1af5366e3f89571017616e432696a09af735ec6cd826f1c694b561168162a0871acc730d59f078d2e2e2b3958d17163982641c7f1070a514c118855f058a20325c5c20907520c9c3f883851242562cb5497052cda1a5c35992cf25c63f84a588295056a061c404855719062e2c5fe4c8387525b8482196b304b52e2e0c383a9064e0cb4a3f939f190619445c54c83acda082412d80cb28c213047bd845919064b52a3fd66d04120ea4193832d04ba4f5ca35966900ee5184260845919065b22730ce6117f93f863f883850b2a413cafc82c7056a51fc0b142b1870a0ac4b7d4e619cc256341938567070a1accac595f9100e5aa43a882c5033a082c1068233279e010c00b800f0c02074c7f0864501a25b9c7c44fe18d6655947f08716ae0b0fdcaae804f045d5aa61c296a9100d56361c2958d2e070ea41e356bd870a06b4b5e57018be617e437356698412192cb34954aada30e140d696deacd30e149cf94e12cd15ad61d683c6ab1b56345fe55b38a02011400d8110ab1b0e14ac683ab078d56362b381872bf21acc730558b870a1d8c35a8806aacb1acc3894155814e0552730c26f050e39827f0c66f0979159e2b38c330752230a794c37b1fa13c4e0fe820103ce488a77cc6c12c1937761bd92cc9a0f134c3c7874d2bc5337622980908acf5afc6198209070a159cb5a8cdd1a0e052c6ee85e50bde19440e7864b27ae41745fe8ef90e261a5c9e1822f1fc252c277cc6b72e0256ca6eec327065a066c1048385117e552c00f80712da213046ee958d035e08c4a708ef917fa484c0f98d129bbb1fdcb6e4d13a2aa07d48944d07830e33760be8c330ace5ad4ab28327065a066c1048cc3171619440e7864b27ae417466e87130e321a5c24c8d071bba3ca46898f1308c60dec053958b1fa13776193832d1bb95b267be9155259e07d4158912899bb17cc10496c92bd23374b4097019efa08048794b8b829a08249b89539117e552c0bd801f171656342b296dd8d16514ab49c15d045d5636ac693b09bbb2f0462e8cc119420dec1cf877b0b525a4c4b4881499bb33746ee5565829a08243f9969f04a65594a9c807b1f895b262f785e5070a5b722b3cc3304121a1412d8567030e052c65f93330dbe1b6cb8283f5019e008c01296d0997f32fc5fe4b8b801e00641c281af2df12e1e1d296c88acf30cc0a6868519865ad4196832702fa5c045c58567170d2e2e5c58cbf850e32fab80c14d0d0a5c0c4e189bf2da14b56b808f7d25a95c162fe85ff2da15c0e40792f525e631749cf8cdd25da330465f877b0cbe4aaa6c9d13303d2455266ecd9319ba25a41bd9692a0bb0e1482e4db785220c025c5cdb719b92e1e5c58b872da152f603794bcae0344cc0ee9128ad2b0dec2c49694adff1c3422b56fd92c6200a619cbfd04de30cab7dc22506c95be6059822eadef255c4b2902ead6b0e141e35013ad6a44ca409c96510253f861619012806300c47f056f5a11643cc1018f7cade70d942b780a0ade325a481756e7adce30ca7e3cfc7230d5bbe32387aeaddb135c2b9569b8b4e0e9481781212d35)) (q (ReplayFast.packedGroup 6 0x1712ae8d5d1121960ce2e188f10a2d60c62cf95eab05f008400980b4a25b07740f9912cb0470664c11566f870a08c4b378234b05b1654406582baaba1162c14c39924b9609eb8c93ca813b02741b2541d86b20a44aa553c7870e5072082c4d102090a5614a93c6a6c305349b058258d665cc2c10ca3904e228d293dc36d02b149aec10926b083a49eac11c19d04616086214843524c5607e2bc85771d8d391e2bc85771c8d346e1418d1ab03b189435e581bae324f62c0cc69700b1494610d8219233d44ee89d81fd03fe454289dd13b04024942c0bc4b3096e31eac0ac61b0c3e0b32c09c5772c896046636852f18dd603e658852f1975340e2be85790aee340ac06c5792c8944ae1c4964710193ffe2cf8ffe9e273c4cc0681e903fe44aac06cf132262079489e56ed85260d7414a96eca25f0e1cb4c82cf059a0664b305125b01a44bc0ee9124b01b07cc0f391fc90931f24424580b87e600543004a5784fa09c452b580985220ecc180410585260412c03c6252af1384e2f28e12b00b15ec2be85791a154f1e3a993c6821b043404458038022003c06654fb870a53ea93bd277250a10a48a655a3870a568aa61c623298558b623b8e0699cb0db41b5836f19c9536e0399512a8934cc40b552078b4258b40b551ffb00614dc29e8caa857b0af4a2451fb8fe60a44a6d51278b36170a891c17101ed07e689391fb2246078c0fd81f8a3f7449c10181ed03f1448e89181ef23f5449e89391ff03be07dc0fc51ffa446078489e5127a40e47fc0f591268a832fcc2a08c00b00732e42978caeb0030d641a582d2ad63187c30d93cf046608c402596b0afff16f40c64db780ea01dc6db4d1b84fa346a78cc57b0af23c62bfdd7e92ff55ff606f80e122995feebfd8d6184de09ac6b057fb9bce09e46ba57f997c614f45ed57f79fd60dbc96d57f58b420e5cbf9c5c5266205b2bf8cdf102d95fbe1d0887a940f285c50395f714553c162bd85790aee3c12bf6cc6d0a7a31d2bf5cc1d0a6e305ab17c5a1072e58ba84bd097197214d46435663859e1c7cb8596629abb09c41418bea90a709c41418d5c81fb049c42980fcafd309c413e8c06ae83166c28a54c180325302a17d74d285e4d723a5c74b2e815f9e2fe85eb0edd5dbe2c8976eafab0534bea817aa877413ca1d95f8afcb16443b08808af33028cbcc57e38e724bfabf0c28d2f595f7e1b282eb04b54ebe7dd93af216d5f76314876a90f3021c43c9398afb718a43b857d585f60d9244cd7d5113155ce01082972ae5366e1dc814b0fe60e3c6cd57cd87725b1cb11814085f70becbe64fc79f8e470abb6c0112ed95f66391876eafaf004400780ceafab008400d80ccafa74d9414e57d18d6a1d5440357cfabd23e4a174c39d06220a3417457cd81e65f2e393829caf930c4c92f57ab8b520314bd555c38b224c6a4b5c6210ee121be090896a82df0a3418885ad07461e1409095c310de05babe3c2c901115f16092885b039104262c9838b015e0422be1c37f25cd5f060b19563045d59d61cf9674aa2b0e8ca8a57bfa6765e22babc5b72819580e1d797569c3737640d18e1aab0f561cb018806af7b1e7409e57bb87064b9abdcc28d25fd5ede1c18f98af6b014411757b386de2002bd8c7750fb95ebe3c787992bd9254eb9a89528e4b194c39257ad840e0dc441657ab8daa5e22bd4c37510055e2e2f89418a5cf0e9cbc545bb8b7615ca968c0bd25cd226e97992d085cf0a341c9974b11360b9ab51d6a3293559ce1c69672acaf008c00e9656af4f0e341b257a58c4a1ada97fc37325fe5d32bd1c023003a0332bd0c09f08cd5e7eab3979d8042006c068579b8f2a50329f0d3e109f55e6634b823285430e6c150574986f65d22394c72909aa0a72baac3a906fe5d52156c28d05595e5ebc880e501ce4442bcad1cd2f27037c8a75791a342038c8a7533fa582259499f5767aece1a12bb5c3692f0159d62d29674a59b4b3496480f92ed54e9eba692f120f125c61bd896912e20a9c9d3578f846a0834378578d87560ccc1e3578b86560f1a7ccc5911f315e2623184a109294bfe07d92feaf0f03440bd5785808602cabc1c637291d0d0e1a18956af030e64bbfc31d07815df61719032aef722ac4b295cca5cf046c3ba86c125cd5de6360825caeef1c7c3d757758eaa2012b56c3b32d595dce3248600aee30d24182576f8eae2012bb6c00f01a159a61d89668aed71cb496342a786f60a9a267c4d1099e0a72bb4c3652ab30954aac496b873e1e144b5902eaecf1b043ba8810aeb31894bac57658396096abb1c20925c25d86118975f809a5d7630f81baaeb71d2c9e35759808e06eababd2c112ca55fc1ac933eaeab0824977896910da4cfaba9c61f04655d46434896325b95d3e3ad874b28295d361b9858301f6055a97bc58901f64bdaba5c39307814bbe1bd858910c24b14977533f874a4cfaba4cf2925e24d6a9aec39d26b95d1e4ab8908a5df3f649778800ae8b1b04aa5550980aa5422155c863112e0aaa153c861258a4b3415392c885d304842d382e910de05aa97fd2ff055d5d0e009801b01115d063ad8600a24316241bd91211fb15cfe11a82312e7b0134a97474787ae0f4427b4743809a012c16545d58e8e17543a154158dc65052b6cd7352db202d2b9dc9652bd55ce6167805105995cde326825eae1b) (q (ReplayFast.packedGroup 6 0x1634142827b1be638047018dff0a760f6c936923b054a483205ccc85064a186430f86770faa02e41398ec11b2e57e47fa976f206a201c67a8e6b1d7a37f475c80fb034602ac35191db022e45da139c0b9190a187430c86770faa1b0c6d6976f206a36946b182731b451b0e1428c8484e71a8c95640b9990a0c9430e86190ce6187c33b86030fb21f543238c810d8609cc05c8d85140a0c5473340b984e6191c3ea87d90cee187c33986190c3a0c946428c810d862b8c6c6830f247e4964905869f0d4202e2571cc850c8e1f543ec86770c3e19cc30c861d064a320414286c28e6752e49214273990a191c3ea87d90cee187c33986190c3a0c9464086c30f2e09cc1428dae84e71f543ec86770c3e186430e8c850c8e19cc1928c810d861e7413982851b4d09ce32387d50fb219dc30f86730c3218741928c8519021b0c3ba8273050a3612139c73304e609fc1428d771ac60e2cbb1473387321694af5828512e2335a361ce6b1a021e5c2f386030d863b0c75d92f30d8a487415292b08d873b0c5728ae3247e497c92c920b0e661a7c34c908d116e209c36186e724b534066cb8e6b1d320c4492c869f1d713206633829f0c061dd45028d0118a61e743cb82911902322cb4682cd073216946078387102a1a845db8969258a3d1a680c31517e5281691f925924161a7c35080411409321633986771a023212708d27d28fa51ac8fb82d9246134063398bff0ce60c946808c73062a317c680879d03e23812705c31517fd34066c487d50fb2187433b8673064a495c75f8d011dda3766b62925e9b131f6433b861d1c2134063398bff0c3a3764b2a87d50fb2187c168810b0c3219dc33983251b1248d492b8647247e0dbc16880f91c2e3404705974b25b23772705ce0b1d521e747774e17883210cc921913f011f01cc0474e0b9c16332c3cb8c5e9c17140c2f4880f0f6e0a44b4682cd30fe490c13b84191c1537663398c490cee19cc6428673064a31cc3ec86770c3a376418d8e11a4ae191c6ce923e9c0b187430f9217241e618421994b9225137663398bfe9b3b1064219913f294e490a6c4d5f91fea5dbc81a8807100a16346c48edd1d9239cc7028ebf1b3a3b5c1ed81a30a7648326c4cd891b52340473d8eed1c163b8c18d80fb034602ac8ec811722e936267088cdf1b1237346b58db91bb214ec07d80ab07b6479408b918c9c23384418d8e951d12620cc324e119c22385cc408e1b0a763a2270bd2092406137c13b8e169c2348ec90298830346385c1ed8e10b1073a241ed8e7e9c37386c74a58818346386c29d8e16b0ff0d1c1a4947d208e0c0291ac673199139862c584f6864b1f543ec861f0ce6186419292351cc161ee07c84fcb0ef16842e2937320653986730985f30ee09ec60f5877b0be332291ac7d50fb219dc30f861d064a48d4048986b30e6137c8ad921f03ee497a91ad235064a1874339861f0cee1f643ea987730f561cec399146b0f761acc3d8cacb0fb61f489481df227d61f6b729147208e10648a5587b89fa03e4c3d8c85196e14d465f818303022f0c5f0858906f6055c42f92c126ba317c3cb8ccb074a526c651587b899a13dc2c58cbf098a619c6428085229d61e62c584f70ac2173ac33c4b709663b8a956d867255961de33b8090b0eb325460d80ab178548de02081df30ea48dc43f84df26aa0f9ac3ac1ab03be0a9491b5229b0c248a40ef9242b06b167cc1a49598082137c1528958b0e7483c0fb923ea46b186430f87d9246a1a8434f8e61182161c69099269253261bc02084df12b325641f3586fa4264a64152924ea46b0c9430c861f0fb261ba90dd2592436077c91a586fa4b207c490d586da08e1e74a3558698c3e1f64c34586ba4ae485c0fb9152b0d3485c0f89256b0c70dfcb5a43258faa1f6430f86730c32187419298629cc30dfc7305307a60e0f9a192cbff17ea1a7c1de87b9255a496490d9273054a0104192953eb0cf4a7c26f9272b0cb14ec93745d5a76e1752c31c7d50c32617c6015861a4221064907585f8706201ac2ec58b258d5206b2e86b70fee5202c2dc59f06de0e642e2890d121e24644b292c5107e57ac3ff83c10eea1cb418687e2b0b30dbc80e8fff121e2464962883f30af5abc3df83c0929b2534b5758378eb260dac2ac3b7103d614e1de97feb0a319c422a584f874a5732c26c3692efd612e06395b6b093166c29b85c2b08f0dcc0ab57d187463ffa96ac14b0562157496a41558b0e05523f7c05f0fdd05860fd8160a07700cc81d470783d21c1a81ac38d2fa1370e1d18dc29e8b0e1c81a435f807a3d121a6c35f00b21a5c1a68234910701ac441500d874a40327f8d7231fe153f608d94fc82530f2409448b98af622e2c22c3872cc25a6416955d198ce14ec6365277873e38923bec36d0ef945462cf95d10b85450e5fc853b17e510b69359277228610b48a8584386f21ffac20d68b2bed1df63be81589aab167c2d0859b1aa960fe31383f6afdf0304bf752f1a5e257dab41c0c12d0560f606f80db01c24432c1dc4f52be1442e07380e522154efe32b8600a23313ec27c8767277d443e887911901c645aac1cc53b0956323a920d3370a4544de2bc85771b6544d689a841b226d48f691e841d24814b561c282c325a95ff6bfe91c8a21f036c06f910e8ad315a42ad84fab06f0e2440658359ff6) (ReplayFast.packedGroup 6 0x11ea3f6d1a7084a466a277c0712a250fc646f80b70e1a1c2c25d84990d821bcc1f884ef140a02dc100805f0fda1fbc5718d628fdb037c31a820100be0f2c8d2917f0c0a3d54460892704d64e7470487ed0ae12b964348f2895c709ac571918122f6086c9ab917295c7230430291aa940b1c3405b91a889df10a457143f1816e1c3425d8a0515ca193c9d6840b0032003c2d7937909de3e847cf91a308660fc48c744ef886a10f42d7918d1f3a3e6c1f8c3f107e613bc313985c95cb465c21e9194940b237c05b870d0e1612ec3798a0494bf236c4349036940b037c50291992ade45b2502c0df140a55bc8b74a0581be45f48cb916703d2017430288c1047609ac13880d3030237f246fc0b709764ce48cd84bb0e161c3405b86f3140a46a4214863500be0f2c04184990d82037c46f86050cca249c9ce948d28c61fb413e821b04d6297c88791610fde4d5c8b24a5f8976096406981811c59237e42a916c8fdb168c332892714be381c67087ed08c6161cbc4814711be2184469889302aa11ec26494b295c7109c8d14a05840246a24adc32d2e052566258869f11712506304841b27c924ee26f86130e8924ce283863f0f1123ee31b8666918318dc72748bd873215ecc2c48bb8d8e497243ec4b901821cca43cc3790d4222e243bc7f31e4d1cce2d0857b2fe51b0e1bf92ee8d4f030c25397f481731a0c05c86470cfd176e1c4858d2bdd175618b974a8ad30eb44104545806a183c1f24447843607cc43c4439858a5cf20efc1df1f1510bea8285090bb615143a2893f11f5108e2ea88bd22950fbe20a83e70faa191c33f842f002e003c00a844700a6012421c986d03ae22fc21187910e1e1c3410886950ad20fba21cc273085e111c02980490faa1f6402a82d1009e003c1f38647082a19fc2ef84390e1e08cc36188770d4e456c8ab82a50436357a353c733084e1a9a21cc2d1082a108c1fc84110f3a2fb45f7986f1c2210e48ad82a52251108e43e88bb24fa108c94448bb884e10e493c487da2a6453c20f914a90ef44a490b84272421177eb7281eb03be44a2223c42f001e191c20a8447268a105e20b927924ce10ac93e4447885e111c02183e70c8e105433f870f008e08cc3ea87d9008a0b4427e800f04e61b0c2ef81f110ee0a8c15291ea90ef361c6af821b25591b0e3239344888f191c20a842f001e175443e9345117910be1f384150bb221dc21786c310fa22f422380df117522f6933843324f922ee8e78433238d21f61f386470cfe1c34139914b088e456488e824928fa447cad793390f3a44cc12f8cd8885f10bc8a391530856453a217c42f087210cc934442fa4de10bc944487787ce10541f9474181be473a399c0e323351b0e20a83f30ba91a9e07191a68bab17548a9841d24dd175620c8427228d105e2ea926f082e4a222eac3f9083e17522efd861242d176620a809084e71f6413985d9209644fa2ecc2730fb2038c8c3954d01ce493a139c7d90faa497c92b87b9247e37643618273227e41d445e931101c6037c07391872386493c04b844724861764a2d91f08bb314242a245718c864ee2139c7d904e6461c3a080e5249d09ce3ec8741249e1b0c3ea923f24ae376402185d924b2497c414920b008214ac46088350c261a9c13985df035109ce92f88292416010429588c1106a22dc3778647034654dc912857124b6502ca08924300ce52e429082728ae31a2c3848cd30ae25cb2353d09f0bbf0774a9b92248bb31f643a0924f0d861f5492f923f0c26495c6ec87b90e0a11c41f088bb117a24c44a088770d4e177c3a2829f0bb25d7490545d98faa1f6492b8dd924be48fc30986c30e82493c23883e1117624c438288770d4e176445b939d0c8e427c0ee9225266e5b4c8f8879d215e1cca43bc215043655ec90547418d861f643ea925f247e184c1f3864708a619fc387870d24b2496c4028741230d201623b803b1266256a3a0c0431f6653fc92191c328e624ec83046c38fb248fc92b8647082a36722ead269083249e2139d1f923e209cc8f643e78cee024408b4273808254fa08bc61d04e649bc13991530fb219dc05c827324ae045c30f87d5006a10743dc9217254a4d8c16b8e1084e7045c05c8c850c3a186430f86770c061f643ea87b904e60f9c361915b225244fc02084df054a1754a9f46c38faa1f6430186770c3e187464280b9022e1864139914707cf109c219920f24ea48fc3dc8033054a06a49b1887710fa0b5c37789410e82176c933947d28d6489ca9891f2864b4edc0d4427384e6455c219927284e71ee41398427086648fc9339275241e51f401991f326c60b5c16c946b244d09ce350869f2252456c8a384df091a010498341178172187430f86770fb2191c192811730e661ac219841930fa44a43ce81df2dca452c03f88be822f61a4192861d0c3e045c0f8920e822f045c64286c30d421a7c19280b90c3a187c33b86030fb21f54323842b083261c4402879d2da648a491b920128fa01cc7d98447275a09cc8bc91b923da019c90e803b05b2093431e83e725be0722402c4190c0652e4702895925051b0e05c861d0c32187c3ec864724e6486c20c8071117e49fc3ce94b8864b362405c41178d86045c1928c76835701040d54273a41e487c26f9216822f02e464283250c3a186430f87d90faa3fd4bb79035100a))))) (q (q (q (ReplayFast.packedGroup 6 0x43ca365d0f30f764412217cd2b19ba187c1fc85d90fee1fd42b283570aba1fcc1ae856b033210bc3ba8523108e3b0c27b86cb212a437c6c38ffd2a8e41ec3df81fd1bc6375c52687850c02365432583029b0f18fc02f87f309ca41c445b939d1292100480d8edd1ba61de46e746cb9a5610bc66e88470aca0fe42b587750a4617642839447118a232498c93111b0e1b2c3de907528f241bcaa38ff68d973374217856507f234ac2b587750a46211c30f8ec30a0e361ca2388c52632176485190850d96551c27090069b0f1f140fe8dd68d9715146c386ca9473137c79748478c3e1fdc3fa81990cf219c430080172eba15941fc856b0eea148c6ce85070a26406c76e8a39065a211c83d4edd83ce07f482b942720f536765b882871491211e1a78357078e3672217cd2b19ba187c2ec87f70fea0d3c1ab81991dba19e4338860107ea005cbae842f214a1f641e38d9d20dd10be14f87b9069e0d5c01a88470faa1f641e3842f266e28e46ce81e7209110be2178d9d83fa28e2217d08520f6404430984df085d28e652582891471211e14f87b900be367445f82d70652421c0fe8323108e021a6cec36106ae41a40f38a4b1b3a09d412e8a349dbb33742ec8edd07f21fd42b287f30ad6429432393831dd2413276ec56b0aba187c76184f719ba0fe42ec87f706c21fd41a7856506ae1fcc0cc91090c8e1ebc3d693830c0219f4b2f870d05ee09741e38ee31dba4194774c1e71c093b8e82b81e730413b7626f8a4704de2a4a365c56b0aba13dc2b283f90a4643dc84e90db0d964aba76bc1eb28793b0e3fa87f12ac652c43b44ec1a1fa558c8024ebda006558c87b4ebba15a43a4a1591049a57337475d861f1a5617643fb83610fea0d5c0cc8ebd147a1804325825d1c5241aa75ecebd0c963afe0f3906a9d7b187c2ec87f70fea06644d386009d77187c69591009d533aa436486d51de53aa677486c71dcd38a61218d7699bb33747be46cb89be1ef42838f2e8bb310542ec93570d95361e3fb87f10e1e1ada365cd870d9610547144e2b8e4a4382708c7b90f861eec8378e11214538a69ab90ac924b0b6c6ca46cb87a61fdc1b0856f0fea0d8c2b283570aba1fcc1ae819907923aa430484351d7639ec39286010c5e193c75e805700fa01e403984091ea60c2c1328f4d1eb23de47b982e3049a064c7148e271c560724365877f12493af67548435082a10c4a898f689d773aa42188435082a549c0398f689d533ae47548f6d082a536a75cc1990c3e37fa754c43321b13a6602d8d8c9d2b3eaca2a8fdc981f322463d86a5181d39ee3fb87f507a64efa34dc57b30b5001634d8005288939ce3fb87f1283619a4379936f0d6e43d2735c7f50fe6195417f87b69ccf1fd43f986550f59393e82b83d3086a1fdc2b783630aca15740cc8e4f20d21c94312862920be419438190750f8e53ba727c4350c1200d43fa87f10c661f04848949712523fbc98c82c31c3614ac26c97db20c9390e3fa87f32b4938463fa87f11c2138fe3e3938e9c5b428c3e390949c37182421a94369c2f18243fa87f1058a18a43b897dd09b21ee41f292fd11f5384616297dc9c134e743158fdb1f52554404b90dd217a513ca4480752045381e82d805d21da504444480e31f42232c31e862b2aa2436485a9489203e416c1b0835704ba43b46b38fd300ea038ca288fa09c0b1fd43f987ad0f5e140c16b8e009c071de48844e01a8ce15c26ffc7f70fea0f4cbb94dfd8fee15bc1b185650aba429484783d30e4937ce3e690b09bb3390c3628e3e9b3b1fccb804d9788ee0f8a6c6c4352921198e30286f50cc53626856841d1ef9361e6c38f692162107484a4d879b0e3d7c213908e9b0f10642198f629ac7422c3e191089abf1f043e6908699eb1fdc3f98cf499c333843784d01a0e601ac8244cf58c9e1bc2670d36704b533663fb87f503320f44315860099af183426f847107c132163fb87f3190a41248378637290651bc84186f31ed532161e987f70ade1fd41b185650aba066464287250c0218bc3278cd7214242943e1936e99af1824a4186670f8643fa669d0f529064272642c6250c52321431b905f20ca1c0ca044c85a6da531c87b4c819902502c66987cd1909334e840854720ed321686d85472191320682487cd20ad2b8e9ce86ef20ce418ca399050940b415c8338fce9167182430390a28fdb190c0ee9093116612321f8c383101100f638680b723520fc405b803d222106960f4806b118100f605b870b09761bcca5281a5007a01b445187ed15c646648c091910c6a07a43048a0495c702dc3f686052336460c31a81e9140b199449381e900da513c008808a8fdb01b44518a04807b069425d94a5016e1c2c3f6803c940b281420d8425231928168c4843123291fb6a5287ec807b02dc25d84990de628140fa860b15c618dc46f866522da24a410d935100792b8e30581f5230245f410d86352a3e00f2502c4bb0de628148c0916d22ee237c9ab8609232128163798605140a45f48b388df80c6237a502c60509761bcc31a8a0522c645840f480470cca249c9ce939722d652248af4a058c0a1bcc032918311bf07a412088c0834b12eca5280b70e161bcc27787ed233645e431a80b7093207d4305866512524d4401e821b235500f67038ce11c1206949cc848d08c6161c1b9803d2b1e) (ReplayFast.packedGroup 6 0x1e060728fa08eef1894414803f00763e146558a4d03fe3e42307c4830c76176446283ff00ae54022e9c003215a043438a43fd874615ec7ff410d890618ec2ec87f70fea1fcc0cc861f0c1e18041fa8aff16a22c3c23884730eee1bcc33c88b3168e1e040eb823b021a0ff428187791cce4aba086cb4708e2005c0dd85d90fea1fc446288c7263224dc36b85d3021a43dcab1876929be1fba086c4710fe22d342ec90710e6a1fbca1b8b37021a3dba3c0c36106ae417c12e824315211dde37f8b428c1f187c24187f70fe2192c30786b70e7e1a661b0835704ba1a6239fc4710dee3bea34cd05f0dfe090c728460f8c96187c2ec87f706c21fd41ab81990de619bc307847108e622cc82f825d048638f2307cefb1dc22c3c337860080cb0194242948c884342b41e585d90fee1fd43f887f303321cfc01f84210c1e1e0430f894108e2368c6de8a43147e36fc1f18601116e18bc33886450c8e19bc6dd8db90dee1a6487f8777104d1e06210873f007e03e400185d90aba1fc42b587810c5213fc4248635148e43442728dd11b661a7ca594a47a9ba4bf45244849a19643bc23884e51b651e06210860f0e7e00fc00183cb0bb21fdc3fa87f10fe606644248a47219611c46de8a43147e36fc1f18db90d32180445b86f70c5e1bbc87688272762193482d90f10f0250a2523c8490842250423887011b7121262108697085f000c38d44218006435439f80f900060fe42ec87f70fea0664a5888490c5224cc3dc84211b0a13846d28a47085d36163fb87f50fe2436c86c86b70cda19e451e8600884315bc2b2855d0ad618d4a4b8421012b436c414809490931cfc07c94b100060fe42ec88490cb611546d284e109ca437a424c73f01f252c400183f90bb254d451c84e51b4a291c22a884919571fdc3fa87f1033220a43128fa10c0219bc35b473f8aba15ac804956309ee1cfa524c6350e0251ba51cd0f710523eaa39fc73f1283000c86a493f8076365a39fd0092ac62fd423884730e7e2124459c8291f61212630f85d90fee1fd40cc90f710921804325864520be502c87a4849948e137c86d473f88e611c4ab185d90e7e22cc6d283dd07be02444248f911f563e847a487c900be4b0c4a04849aac620a484090eb21ee21247b748b388e21cfc028800307f211644599743022122ce239956300a2022402b806d02ba3e447d58fa11f021f242429114908f51847d2473faac6000c1fc85d90fe22934161862521ee24fc39f84588fdf11c42398613a00620a47c2442fb0a21802001d0e90006211c31a87ef2ac624cc3dc842f292e4022217c7ef0c521fd43f890e92ac652c43b882c5108e18d400183f90bb21fdc2b2856b03323fdc837842f0a4a4054034850929123e2c52488c9209a1804207865528ba0b74852442f8fde18a487495630332176421780031fee545c1fc845b1ebe017ca458843273a184ca2390a48fdf211c31a800321d210bc1fc85d90fea15743f887f30ad6066427b88b30fde38b48518667124e24ac9ce935f2912405451c84e31fee545c22d8f5f127e511ca31829f05864294281906f0c260c8c2f293cc947315ac2ae84f70bb2361c6d247efa1d215ac2ae84f7108e18d4001842f07f217643f78a391956369422d80470e7e44144b387c7124e525c9ce948929a63fa2655c4df09c23dd439f90069473211c00190e90fde18d42ec8a3909be42147ba87cd2a2e4e3c8138927273a522251cc84721d215ac2ae84f7000610bc1fc85d91b4a116ca8b83f90aca15ac2928dcb0a1240443e687e71b9d000e217800321e524ce3148ec28e5f0b14a5887708007000c1008f7c8ba308047b740038006024c84585d9085e43a402380032ac618a476181ff0f72426480084e129a6407c28495050ba24c0a003c507000e3dda001d0e9085e15742b584f700064264877872f2a2e407a397c4df07f215942b5811b0a1214946554003a1d215ac2ae84f7008e176431a88b30006428c397948929a6409a397c5d9118a4c6484d90070e7e07fc84240038006150e0f4906a825707a40ff9048800743a43e386350ad6157427b842f0bb2000c0959489119224142a184df09c642947fb871d12660b5c16e96d320de179452645438a1215941fc856b0a461f74797412b8aca0fe4874856b0aba13dc00185230f8e011c217812b29a640a428387dd0fe23d04797873d09be138c74882c31fed04ae874856b0aba13dc00187c7085e1f8c0ff856507f215ac291908720de141c51c40038c6a43a42ec88a9266e000ca44854280071954b6982d70ad60fe42b290e9266e149445487750f8e12642ec87f10fe623144649319081e4c4439780691b0a137c2958003025536160ff906e8e5f4cdc454854383fe4042095c5091e66150c798812b0af661da367c8f10b81184e9ce86ef0fee1fd43f98a3d1b5e180432a864d209a428495186d520f9064e84c86131b3a416c035864303260f2c2ae87f10fe615ac07c84e520e213fc45b86ef273a36142b892a30c9a140c87687b105ae072436a86cf1e6a1cbc79b4d9d8fea1fcc32a82f50f5d36163fa87f30f5a1ebc28182f50ae2416a49fcdad1b4a1cf46c2473f808e0b0cba18114800b182438e87bb0cc224a498c893f1c360f941f0873f000a3dba6c3d51708b534ae18181eb273533760f7906a949b0144aa24847885e)) (q (ReplayFast.packedGroup 6 0x90c61540058326001203fc1991cf618a4a3586571b664ca403f81b10f8e52b478141b183fe41ea03fc5650ad6521c6be4005800a1a5c1e9803b093217643fb87f503323db47b98f5f0e02193c23886010c523dd40d8807f29a224a498c8cd71ed106d611d8cf480ff3db431b86331eb23de403f94392dea1c6c6dc41b18f8e3da2002c03b03263d7c23883c91eda18c430286f70d821a5c1e984990bb20d841ab87f106ba15ac2e888050e2a392c7a48db91e2a06c412e804d2dea01e4a4394391fe210bc07b8f791eea0b0c002873d1cfd064e0238192836336e4360836106ae09846c18e4b04921a620c9c073011100ee01d83e080af41cc1ab835d0c8e192c8608d2b20a100ee01d8eb921e500ee85690d50076000c86381931ef900ee1f081b121aa00ec302805722021fdc3f9864f0de21b9c11d86f3036a33742ec8e4f00ba230202bc3d3010606c432d90d5007617643fb87f503325bd4210862f0c6e18cc30086290e06147c98c85450cd224b4184805720ae438474c93372035151627790e88a3f196c04196f50bb221144948c850cd2416499b84ef1d32406a277c7c70f9a4212210c65b01065bd401d86050bb2108498c89290a3d108632d80832dea0f4c01d86050bb21fdc3fa81990e061994496830900ae437432786010c523aea02bc5d90076181449f803520ea22d42778e991f46037c6c6842100ae3a548134421833218a4ab1842089df41bc83d9085116a558c7f9442f8fea1fc431495630e5d06de02386c10bb20d842b2835709de53fc04690511f920994037824d1c7a05ec0618d26836343541f0819321aa0f841e9863100761bd436086050bb20d841ab819903623d7c1008665124e24ac49686ef10ae4c4418481b7209a360c32b946b00fe39ec16b93290c52140c85190951c5a51e47fb80e3280e01447ca901501de3fc20dbc2431f7506d62b2856b0cae51ac03f948705ea149c99441b1a1aa0f84318803b0dea181434b85d9100a10bc0da8f4908723dd40db93191252520c33081b10f721eec6ce8f78836f0f2431885d91ed2137c295800500023de49c093171eb106d62ec8605100a0f4c31886f50d2e0d742b581990402520c4949319036a013421c80df036e3f7403c8097280a3a54a7641b78bb23ed48388ffd280a3f3a0dac5d906c20d3c11a81b71f5641c47c282c3036910be21785d90cb65bd4a41892926324354318803b0dea1b042ae856b0a8a52cc7a7956309ee1a5c3898dcc885f176432d96f5290624a498c842f1ed222d426f8f4f2ac63dd22e8c23b0486360c7ac442f8bb2520c494931907c224b418480350bb2066475d908b21d218a4ab188b51f46108673d8fee87c3000c863403b8006431c75c803b21d620a47d080e303263db201dc3d30fee1fd40cc803b0c9e180431290fa83cb14ac97e8e3e8077066401d81b11cf6189499c84490ba106c60f482011eb2064e22494da807706c40c9803b21ea20a4c038fa901c63dca01dc5d9290624a498c810d03ca00d401d8f6f1f663e920f2c10d0bb207940dc862921ee14ac86d41e5808e01347b780e31f4906c600185d906c20d5c0cc909d2142189473d8dfd209a0974708824326a635dc02e84491ebd064e1e985d90fee15bc1b185650aba06640c98cd3290620a43128fa91cf61c9401d9063190a43fc70b8f5d21f9064e49493190bb2064c87a88291f5200ec86e88b50a563b020c9c9292632176431886fd032636a422485d321b63dbc45a8fb51d79064e37e863107a61fdc1b0856f0fea0d8c1a785650aba06640c986530e4a57b4314823521ee3ecc7b78fb521b5064e49386ef03260f4c1b087f5069e15941ab856b0332360c32b946b00fe39ecaf681b1265208d47f881310a4d064e1b0835704ba176483582431f7635dc2248f7c821b1fdc3f8981c8007250421087f70fea066408680030c3e19141fa8601002e54840c98361069e08d40708fe510aa3afca308f7c83271fdc3f887090d6d000e856800308e211cc0c990eb10523e820c9d0ad000611cc45983e0800743cc001810d03ca01963fb836106ae1fcc37386ed0ca2096a001c10d215a000c2ec8193085e20a47d0806503ca3e02217c10d08420f840708fd310aa416c0f383e31ed90f86086842103ca038431a85d91fae1a64328820103fe3d347e188a901264dc47ef8fdd1f721eeca0b894883cb108442a81e504020f8c7ac41e583d21082032c60907f212140328ee1118a116498c8def07c200fc26c90091f620574ad94193885e42b437985d9032643cc31a86091ea1064e312810d0842183c83581e720d610840f48f6d0f7210842ec81e903ca41fc0498a4d21de1b2c800819321e11a667e981e91f7d183e3fa885528b22c3c2428fe4821b043488043e380da5402086d0ad090604341f1873f0ba643ac37d8efb000642b41fc810d09060f8c2ec873f0ba643ac37d8ee708b211cc7d295370d31174e3fb87f12f490f8e00190ad07f2043424184210bb21fdc3fa855d0fe215ac0cc85d31052189435e878107c657b457f8b0f08b211cc0ff8f91149a024c27f87ef1f56139459b43e3a15a20a43128781084217642f983e308e607fc10081e91f223d247c68a4d0126011c32a87ef1f5606ec7d6829f10650f8e85684831052000c3c0860908420fe42ec8ee108b21ddc1f193190c1d) (q (ReplayFast.packedGroup 6 0x16c496b43e589be1384b3f43e387a242a485685cb25ad0f860219540864b184422342ef85de5282161c5e50bde1ae2101c2db0486070a0f6c61500820c9449d41eb80e251b20d8c6812dfe4e7a0c9c4cd2b1a571a03fd4c309ea058a02bc3790d4215ec40040558f8a0c8a01dc7c926c5001e0f89246800b01041f240038b1a0fc2000c00321aa00049ab800100765424162908b00021134002807f21d1001600080050882064c02b805521d20004a84803b2ac633642ec80072ab904ae3cc8522800f0a7c26c875f1802080c0f68f4f1ec63d6400386551ef1015e000812b00aa0004a84803b058a0a7c66c862b07a217643fb856f06c615942ae81990362015c75c8e7b0e4a3db482d889d21e1015e7b190b5089a015a0d8c0012aba015487480012a1200ecab18cd9053e176426c8005089a40047b6800721e2193432a905b03d6381a02ad0e90002542401d82c519b217640c98f5b00aa41fc75c86470c96113402b90871a02554c26c882e83270004095c44f01210156000950900760b1431585d903323d6c02a90731cf61104824955303de1d7c6d5405580760004a8482c51eb643a42ec805f00aa421c41784d92ab9015602f803b000254241628cd90bb20152086c69f21f50256845807f8f9a43ca01dc001007618ac526855d0ad613ecaae403b800200ecaae40658d8a440201dc00119b2542414f85d909b20014227844d088200ec7ad907f20f6421483987c70c0e017c04a908700ab193432a908326a6412201dc00119b200ec32a864d000a113422785d92dea01547038f6c80ab0004002844f089a5bd466c803b0caa1934220862f0c56176402a80651ce6531c27790de80cb249c377806520a2224485e406586c20d5c12e800119b218bc2ec8927273a017c1ff8ae300ca418c0718e0880cb1fcc9b540559eea3d8c7b98f590f9201ac9a9403b80020014220844d089e5424943803b1ac65bd4600403b8aca15ac29190ef21b242d487887cb0a0e32e2002d3570001000e03f800119b2001408686550256001403f865b03260004a8487f30006043401d87b10ebe1f9a01dc0050002336408686550f36194c03280550075000e0008cd9021a19543268653000a01fc03280030bb206c4161904920e6502c84142c38f9a37cc64090dc8363000466c810d0f323002086c005032601fc32d800119b254242ec85650ad64a1c08681b11ac6375c6d584030a4506c608681930002542403f865b000a4a1c66c85650ad606c46af812b0cae148c65c41b786f64b6c7a3410d800a01fc0008cd907c20f8c0db83e1000a01fc000862b033204320dbd0e90a060b0c0db410d821a39ec09543e38ca204aa1f0c07f000a43a46af81930002542432d9287093215942ae8dbb0b9e371c24e8dda800b064c03280010c5615742b5809300090b0e0328001088a52ea0dbc6c10a06064c03f865b00ca000c0008cd92a1219640db82c310520f8486087c10a1640649b386c106c20d5c1308fc9296a092417992871ca50f8628185090a0e40a47d680db26ce3f7a161d0b90a0e4aba0ffc329250d06de28180650906121c8608fc90a164d9c80c4193aaba0002086d0bd21fe141c86e40958e3a50849e2874480ff0194001800100fe114487588290f0101fe048806581ce000c7b7882901ca3d22001c0e71efa02540008cd90bb2064c001865107c60194379807f1f9242d4828860511bd01fe001800107c601943798cd90c9a194404a862f0bb201fc2428fbf1fbe3f4c34c806b0c0a199449386ef273a5084502407f80023364001864d0ca201541f194d306ae0d8412d835d061601fc0708fbf1f720b8c7ef407f9c4e09bc6c740038d2e0d8404a849906ae000c38a807f07c609840868e5104de371203fc193217a025424c86970e2a000c000862b0aba15ac0db8445216a42c403f8dc503fe41cc0498a4d217e3fe427d84e31e3501fe00081b7088a0154243807e836f536c0db40958002039c66c862f0bb23ae4322864b0e0a412c04a410d890a120c7ed40959ec63dcc7ac86870906090ca2092a2807715941ab87f306ba15aca6983010a4a1ec2002ca4d09f5000e38086f721d9000600080e70075000600180011d72431a000c00300023d8c01d8003211e42d4023800520a21c1c03fd6bb1f9100160389500800300ec0cc8005058600047b78f5f105218942e9842f1e9239ec379863108423d62000c0730002025421788470002025421790db03321fd43fb83d321ea193c300862921ee137c08683e10c1200ec3f9847328ae4c64494949903321fd43fb83d30c9e180431490f700e61764330863700fe417a217c3d300761fdc3fa8199105218942e98e7b0c021bcc317864f1f52418c210c1e9223502561e987f70fea066484e90a10c4a193c30040018076000484e882901ca3e52000c63100761bec2ec8609021a1984494931928ae025445a80011472558c30940958ade15942ae856b012900062ec863100761bec304810d0cc224a498c945700e606642958001108e20a43128e7b1bd23e32086c3d30fea06643dc893308421f1c3e090f72206174c08686532bd910861e987f70ade0d8c2b2855d0332436c86f86250f7638aa1f0c55d0ad652c4ab184f6858700141e9803b0fee0d843fa8357033243ac84c88290c4a3e8473d860108e6416c32790ed04ba) (ReplayFast.packedGroup 6 0x57e41c7859502c608b40a5883307863f82419d691078d115e402801f106614041e983d10982115a419c80501162a2413a8b02905f05b4a4d882781822a42402d5f9003e005c0458089134e0f4c1e884570e1e50923f7c0012a151f363f9905c8f970e3435988068f930e34add47c7ae9a23bc275479b8cf25092214c429247a44f23c0c29d2ed11dde2c887478d66584a3a2c6e104c11cfe35993248e5f4b2c531470587321c12392c38f02c51c5619394f88e0f1f6c27e469986fa1a62167c389059d10a689a8429086a48e2382c3692ef65e02380c7f10296165496b46f7a5b2055a365ca9304e22bb223bd26908ee468234cc291064e0b3a33fc3a7060119a624e89228cc327bc57d80ab14c10f8e4bc83e313b11736bc4931d10bd12163ba852888e7243c9629078888f12cc2e243ff814e0ffa211c32d078d0ffe00b80250b2a02cc8d3410da6e616fa018c6fb08e6043433083ff08a600c4086801f08463dc43f8848488471fc400b93c909090ffe25f810d8bf217cc01883e50dce163404585cf0b66108c2e68b0315fe2c2c57d8a150d8a127c08643e58b1a01962d885ce8063005c03283ff004a022c3308447006216c42e780b30bf217ac35b858b00520f441f28b4d13fe2cb45b484a9014e462c8ce84e1022245c21f2c6690cfe0f944f9467f89524f4a334c017004a02cc4fb8b0f0d3e029c25a919e80630ffc3f9801f090a4bec2f985eb0cfe005c0128453016600c2223c06507fe022c5c983e513f50ffe0a5858f07fd0f5659995f714fd01962fc85f30dce022c03283d50cd22bfc5858afb0dee1b1424f858f219e111a334c08b00ca17361e983d108ae007cade43d58116019400f802516862c845c983e513f605fc0678a23018612848e6410d8186472a032c5f90bd61adc2e685cb093217e42f986e7003e005c0328485029a052c97d90f9279204345908a2313f6029c34c8f7e821b05341ea406580ca2c3c5a1810d169901962fc85f30dce0f4c00f802500ca2e4c1f290c7220227ec247817f019e3f92032c065174e043459946618e020f441e986fb08aa1734365808b0bf217cc2f58017004a1c1424283ff0fe20d3c1b080010dce1adc11880b50e0e1c5433486608e2b000481e90eb21ea42cc7d24707830205fc4f689fb04fe279a382c01f002e3e1a380c3d107a61bec22a845b003e00940a997850e021fc401c84848e030f441e986fb08aa116c01281532f0a0f8c59680a71f5e3ec424246fb8116269a37bcb0707c627ba223c6f707a64b5c2d99297088e4a0237bc3d3029a433422390ba8d970f4c1e884bb08a91af651180c115391a660618b428cc312645c98661165919a63348b210d4a29c2334c69f0d4229921eac025003e033c1ea83d70cc2285c5878b33018659c2330c69f169a2e9c51584630d8a0e940618d7a8c6307d40ee922e8c570ea49d146138b5e173a211c01f004a512a045c017082a007c04584228c2349ac213843d08664992307c5b50ae5147e20c84252289108e1e883d3084512161ea83d70c1d120e3708a2b270e2a92223cb0b15fe285424284832b610f8e223851f07c60f4c309861121ca1064861461387c60f4c8748419218d18461e983d507a20f5c20b860f8b9a172c2b943e387a60f441f18499082d147e22383d307a2147c20b442b885610648a44607a5e240da28fc447082a12f226ec52b1e51136e0ca8197105911c61d0887c88df0df44ad44518b12576c7a3444788de0f944e1442189b6229a1f2c9a70842111c2388153002e009405984510a3e0f9426e451f8b9a4a22228c01702a6009405984470a3e11441f2886d234e029c87490e525ae0ffc2d98b33161e285c2ecc0c31ead147e00b8153004a269c059842108e2137658a84dd014e12ec8d044ddae922d72239c3d3003e005c1e884bb0112115a210c421138611be4d6844708de243c43092c51fb211dc7a3446f88e2162428f44478bb211c41f1837b0b1200a400f801707a20094223846f08e6243c26e8b3f1632118c7e8852b814e5622237c46f088e176423883e306f616245ab8b150c0e17149ba890e89bb181c2e2446f888e176423883e30b124e9c29586070b8a243c43092c51bba4b2427183d124dd111e2388589028e1fa42ab8599088e1714486890f10c24b146ee8fd925923d1c30784dd114e11bc4d6460f87a2166423885890aae111c2e2890f10c23f6423980a71629111e23883e307a20f5c29593a716ae111c3a3460787a60f5c2cd859d0b3e2cf45348b508a3f147c2e245d98bb2054c00b83d1004a02cc59380a7232517661e8847107c6270c2c48153002e00942ec8473121e02cc2e291930b3a029c58745d987a249bc29e89b687c717642e683e28bb30f4493445d181f237722a2c8d708f1087610e8a6488e3269c2e8849907a60f4422a85450cf211c22e9c399078111c621085d3002e054c01280b306f611c4593959d12c220f40728fd888e30f4423845d3802e054c01280b307a22c54238c0a708e2464a2e8c4df138515164e589ad093e26c2295c2b71581147e2ce89b089df274c29b89bc89bf26b424e89b0890f121c58784b11685121e24e84a5164111ce43092c5272a3772238c47308e25a52228c861258a377427292c888430f441eb858b0842111e27c842f8e5a03e4b3f442187a20f5c73043ff8fe6)))) (q (q (ReplayFast.packedGroup 6 0x17ce04589cb13c225fcb75899287af1dd40ec943f13c21dec0ec8775287e27843bc83d68bd7022c4e540178eea262c0ec83a927ae082426f87cd13160dfc2f985eb003e005c45f817113a606ec9e5822e900b12e43cdc3a311751c061d6930c89bf0ea434240d78a7a5912045c01f002e022406b83e3011626121e8d01307a2080490c408b81161e6c1378a8887c7262c1bf92e703b217cc1d482092a95035e40283e3100a20cc01889c301ae05f438084df121a4b044b2898b03b2007c01280cf27ae27645a88aa9270e28ba4ecc9d91436545454849d98bb2370c50544df89be1712419c0311066270a49fc59f088d20164c58031002e2014359985f127e0dfc9e782c52d91274e193953c937b1cd4c21498b931609e44c2499da75207c40fa81dd2445252633c87e491df4dccaff48c7921214dcadc482782921fac1d296fc8cfb0eb440f46618b3e267223bc41d24f10f4e012801f01a207641e99279252e11dc8e645fd87461b540628d7a8bf3086c87d4599906e200223bc48f104e286a1ead12d24250f460f981dd03ea44c215cc001045d07660ec8031138507660ec8948843b5efca4d41d98bf2137c1e988ef24f20f4493490d50b7a59b433e86f3002e009411d82b902fa02cc8d083d50bfa0e0cb81821d252a1c2446392910cc218240d2845903b248b210ed1a107a211dc10e43d5875217ac00b837f04125c0c11782bd03750ae633e83a911de137c86a85bd2cda26f42cf80d70d82007c0128599019e20141c088332e06171415c939307a925264d184df137a1b044a489ac937b19f406b89e0933b16745a8471586fa1c521ebc3d307ae26744de85b7026e14b24dbd21903d248024d3c59f102125e63609828929315e4c144923873e4972477c67d0e1a022c00f8017134e0224a1245f98cfa035c2fc85f30de1106e8a3841b22951f0e3e188ef27664aaa477c7bb24a91f0e92f92b30f864aa220dc41b22a90ae61c0814b0be6007c1ac97df05711b2e3658a2a91b3514c1e348c787a60f44934927908364a42423d27108751f3601881868e03167c2d08a2e87ab24344878965258a281cb0683d5174d1bee0008361069e08c2365cb7d2cf62a9233ec031098200c44e185f30bd60f4c1e8970100521bec33e84548b3305bc2cf925d0b8a0ce41d2890f13ca4dd450b43ff8c8601ac9d5402980520ee449185992c4605f436597b7137a26dc4d689790a5e0ffa365c0290b3205f41f1459993460a242cc45fd93b226b44d888d91315166606b89ca88af1a5cafc442386fa108a014c9b10b7a25fc061818b004a007c067897f00520eb4b11813d08ae26f44ce81212369154e2609288836312e4c3340d781ae06c41de88468907118c28794f68433170406ec8d71225035e47780d70e0216d41c7904f0b2a13bcafc86b30d2e1c042cc80dd02c6028c4d685790b8626c448788d321ad0376277815d0aa6469c90b82191315035e4d68833036223bc0a587f30d96035c2c992d70b3216d406e849d0b8a120c48689e725821b844634483893a1fcc0a592d70b3206c424185c481bb06c42fe88ee81af06c4477814b0fe6035c96b85b501ba17f65a68b4714362cf41cb89f3309103763f988ef0296035c96b85b50b3206c424e84630b8a0374241c90d13da27bc960848281bb2e6c5b18a2716ee1fa40a484c90a5e53da06bc5570d7a007c012962101ae17ac2fe8769036223bc0af87cd169a2d1c59b8a910e6a0e548d689f323aa03742e247cd8aae1af4b1088ef093a25242e29331118d1b2e41981b111de052c1de87cd0a3202ec2c986c113ee167424e84630b8a2434487931d258a12544e986cb1fd6031455249f7968e2d3459b853d1fd6258448384b30b8d27ce1b7890f12324b1441f8feb2d5e24242ea83c1166e1cb455a8ad3061a5c1a3a2c3b70e8927be0a587cd093a16740d885c5121a4b044f68a2b2fea4e1c05e8aa52bce29e413b8a5093db167424e85c5121e4b141e883d71fd65abc484872d0d4e2874506810b09fd279e24e859d1736289cbfa85c5017a031c4878a9f258a57dcaf38a749293164c24e859d0362171448792c513b23fac4db4941a6fe0f0249fc38d0f961accae197e6926712742e24923829a1f32477d8530361237e1dc9622918f2d1c5139387153d22d61be832d2d69001e0fa8006916720ec48985c09123243442bd2c126b92126ad3890e836306c442b884890fb0e844c94857803e00940678857130a09bc4c94857875a1b847e6874504be50e41a596b490933f540d8c9a30b7217cc2f583d30052007c00b83d1004a4dec28c80d103ae3f14a6997cd011606c422d8a3d15122bfc0628f88908f16f40c58029003e00942dc851907725f34bc348338af615e459646bd8b3a168450d468f818a5e2222bc3b306561e5cbb892e683b70c9cb50416f8afa15e44f940cd900a57e48278595071e052c3f885f90be617ac014801f002e17f435c817d08ae058c347822d1066211c973829d03b60d941d68089019a007c014813b07a61f542948985050e1af45118add172e2a74561816f16e1211e2f9801f10920f1c1d683a703b617cc2f5801f002e022433e81f9108d212600f85f30bd600a400b85fd07860d9414e82eb011219f4066c0cd146a09d452540cd803e00940668f89050e1af2423ca55146a280cb758a4a9067) (ReplayFast.packedGroup 6 0x411488490f30c1642444949351006606a414f892d0612249c37786330076017485b948f20120b5c48d80530eda4cd43ee817d066104a603e88a280c7025488480ff21e61f04319803b0aca15ac21e84371efa435403993ad0a8e0b54208910121f63f942938663290e249c83586ef049a018c0e240ff8fee1fd430e83f52689025607f8bf301fe51f4815803b061a025487982731b3a41ac03387f30fea194c3d68503034e0b5c874866128861a0480490ad0c0604a207fc09521e643a432994a90fee1fd403983f51efa187421990ac812b194c04a94a71ef90256a3e902b007643a40009045006607ec02d843d010e210c37780950f723674721906b05ae5e0a04ad0e928fa40ac0009045006610f40fd805b010e0c24496860b11f6015699c906a80770004822908b00aa3df40fb803b012a03fc879860b036a05848638e4328fa43a4815843d00b63934c36906a82c300040b09044836b000482280ff21e600ec04a80551efa06d499c8161218d06d607f9109036a1f7c879908b0002411402a8f7d03ee41ac76b86bd110a10d49a890ad2722077e48d9008836b03fc879803b012a01547be8001208a0584863946b012a422c00090451efa07dc492906a81ff00ec04a908b0002411402a8f7d03ee0d3c1ae90e901fe44240da9105059a1f84152871d1cfa2b1444e81ed084e41ac85690c70c3a39ea0dac01701fe442402a8f7d211643a4000904503ee00cc3fb87f50c3606d43008dff0c96431c52c906a836b03fc88480551efa422c874803b012a0004822819b20d60b6c44e8acb054610cc804891b215903fe00b803b2116000482287f70fea0d3c1ae8647034e0f9c3ea83ef0c02441416682a5155d025684587b9012a069c88487c521d100ee0ef803b012b0254874403b80aa3df40ef90f301fe066c0da90c71cf60004822908b006607dc16b803b220a189c85684350c4243ec101902b00b60c92101d47d0fca321a0efc0ff033606d48638e7b2116000482280551efa07dc019861b0c3a4414856953f10fe4d5483a90e8836b005c07f819b00aa422c00090450fee0d843fa834f06ba06d4879864b0c02186c30e8619302a44146c490fb04620a9410d8df4836b0fe407f8001208a01547be87f50aca0d5c3f9835d0ad606d418281610f724e0a0dac001208a01547be80ff05fe358c0b040ff85ae422c000904500aa3df40fb835706ba41ac181830128fa431ca148889061240ec8744055a1160004822836106ae0d740f8805500da01c40378fe504b641ac8158301048203fa0d3c7f50fe65bba02ac05520d64ce487485650ad6431c0d381b5248243a486381a7036a0004822908b03e239ac88485071b4d06d686390e90aca15ac7b3902a834f005c0cd87f70fea109420c90f3215a192c30e860080ab43a40009045211607c402a902b036a431c49e81df110a4d440d341b5802e40ac033908b05b20d5c1ae81bf06021fdc3fa81b51c86194c10183ef07ce2b2c3004203a1d20004822908b03e21fdc87987e71f2e28dc4aa90ac836b40ac0df90e90002411484581f10aca15ac88485270a1653f202ac1bf21d20004822908b03e20d5c1ae81b5110e241402a947d22120c0c3e2864105b6080c3f28d948407005c000904503e21fdc3fa938b0c92140c3c4871d220a186c51b860080ab422c87481b51112232c443935f110a4d440df8001208a07c41ab8361218e0154101910104ba069ca39934f1fc9069e0009045083e109420c90d521e642b4aa685471f62069c87d4055837e43a48458001208a15941ab835d0ad64424181852305b63e3c80482a300a9080e0358643037e000482281f10fee0d841ab87f30c9a070c16b82031c02140c67042038c9a107c212841921aa43cc856870d07de4fb20e1c64d0fea1fcc97687b70a06100421283ef21e506d6000904503e206d48638643285241f484982d704764b4c7f241b5800241140f8947d2212190416d8203038606d488046bd86ae0d743ba830327351986000904503e607747be81eb20d517ce85690fb000241141b0834f1f6208dc10f962c8bd7129c95b44ef82c613e427d804f2bad054600b83af04120a44129968102a20d343a1802b1b6e5d92243c81b0f590f8e1ac834b05950f5e5f88c01063a2fb21e9cbf929962ff2147d81118e1051600b862528b100e600b81450071076607c92b482df370c95e9386819f0a3c45040cd86da175200bc01713460a0c4c2408b8afa40749bf801e806312e42e340298a26442200fc36d0ba5005e01889c3003e005c0458487005203341f184c107a50336045898b0062270c5c68a2717422c9c1d296cb0af2403454f40298062270c00f801700522c9c2bc816e803f07641eb801f13c1009619c8158803f00c44e1859f0116262c0ec89cb135a40fc4868965263a444c4c993d7017a26c43629788802f005c2f5817d0062270c2bd857502961ee4045898b03b2007c0128487019e4f5c2f987f325ae16d427785c7121a4b0406686ca8be707644c58025003e005c0be80cf27ae17ca2f5c01702fa05be045898b0062270c0ec801f004a121c06786bd27ae05bc5118275141505be2e2890d258221f441740178f9a005c4d885eb0062270c0b780311386198404584870b8a24344b292e913c11f360ec87cd07af16e49bd401783b21dd433e801707ae)) (q (ReplayFast.packedGroup 6 0x191422a476184c25c8c0f640198032003c05940378a6600da3a5cdf102d51bde2c380a70ef91bbe3f48581112517362e68fd08d9714d425b85c68d7b1e4c37298548d1b41e498995fe8ccf1764331d3310bd5198621e88208cb7166c20f464389aa04bc29346418f4a1e7c034463bab9a4aec00f46378b425a0a31ac59f0aee20dc83c44eb8a5e13242e0949309d50516104825b25c2051411746178b6215a230ac36d0dee007a304c861258a4b32300d73b10bd037606e84788bf316d440e45f3a5824e1a2ccd3652acd15c62d8858d104210f44114547b0964e1a283c737063a2532115c58301f61f1a112c22504560d920f7c8090aae157c41092e3037d0176304805d03de363442588fa89c30e34b39903526361ab4034443d8c9a4c6c345806a886f1e5c812440d80f21032219c68b0c9e01a2218c733067222e2213c6790fb910967cc976f06920d1c9bb881f0dba046220fc5770b8510660b6800d9bba00347ec44118992166c28b434f86ba1fc41a7800105961dc2207c5a128921702200c7b323f61eb21afc04f29860fdc313880c81371a3404d8466802f005cc054357802e44ba192c01730890c2600b94fa85ff005c89542f7802e5a6216dc0172f9d0b5600b97e4854b005cb304273802e1d2a096c0170259086e00b97ae8407005c9a541fb802e50520fbc0172e9d07b600b95e883d7005c43b41e5802e53c20f1c0172bf5077e00b8f10838f005cb5241c5802e503a0e1c0171fe106fe00b8fca836b005ca2c41ab802e57b20d3c01725f1064600b879082c3005cb294129802e22ba08cc0172c91045e00b964681ff005c99740ef802e4f0204ac0172761021e00b876080fb005c405406b802e0462034c0170c0100ae00b802a806718dc02e81f7006601a4a4780870c1621141849351125a06a4189866680d301740fb803327ed018e2da87951039015603994aa809715ec2cf859880930c3cba5404183ea077482d403b9bd6030c68e40299d52376471e40058002411401d804b218e015487980050cc2402402490ad0c2e43a420c909b116e4e74014906b00d615c4a10850300fa010488440298076012c863805521e600148748661201200048228049215a185c20c909b116e4e740318f7d09c215ac2ae84f9284e01a4454902b00523baa031c30d000241140f0944720d644241398d9c8093005c02590c700aa43cc002803b0c3a52fc884863f0cc2402400090450fee1fd42b2856b21d2148c283809500c62c044648601081e192c83581e100d63df4024939720560b8ca2e4005800a025602a90f30096431c04a90e9084e412c7be4095a15a106487440418fea1fcc32387ac800b0154879804b218e00ec3f980410a0601f4002906b1cce36bc7018daa80fb1f64884850721d1001600b805521e601f488086450082140c02590c70076000482287f70fea1fc43f98a3b1b5a36bc9ff8601220a180c30e90ad000a2214a1482d70f0a1edc884407d8d8206fc1b0835704ba38a2020c05521e6012c863803b1b4e0104880863b00c6233444580692a3641aa034c5650ad6509c29240638ae210048358069284e40aa020c0171b4e0154879804b218e00ec00090450fee1fd42b287f10ad6191451d8dad27fe180488286030c3a42b45469009000a23142b8906b284e07ac29681171b390016020931926a2001439e81a880ab012c86385650ad643a421280632212148c28380551b4d018e01d8001208a018c0f181fb20d622a47be406380c6440402590c721d200ec03e8d9d20d6012c8638063220243a42128001208a182ca66407d884a18d400090450c161ee43eb8667220a24a44939351273a0d7ca449473201240ac7f280ef05ee01d4441814120d6140c45494631ef9018e02590c721d2109431a803b000241143fa85650fe615ac031906b0ca201f49c182f511521f5c3db8f7d220a140c0fd94632826259a03ec0170fea1fdc02590c721d2018c83593b10ca2066c212865b0aca15ac88485230a0e1f0477887dd0e96189c77590ad09c240243308da680c7109400090450c16078c035806322124244a09942080c701ac000904503c6109431a860b0c9a38143dc88fb038e249c16b939d0385015600081f52089012e00090450096018c87981e300a9018e025866120120254884803b000241141a7855d0fe20d742b5864927fe441416982a900c642b427f84e51d1a2adc6ff861921f643a438e86150f7a24ec74589450ce620d474486a10355018e00b90090002411488282a906ba0d3c16987f70fea15742b5861d0c0243a427d84e3156d012e8748095221215941ab835d0ad6018c856804b2056149c285904720d60c2c1718ea7086210cc87994b91ef9012e03180952212012caa190f28097000482290ad0c2e010401d87f50fe218cc3e0843103ca525c9c79105201224a416380ef26323e9c002804b09b225ac2f94063812a018c32b864921e603fc03e843d1efa01249cb407d812a018c32b864901fe01f4835816102523df207fd10921e61f04835856506ae0d742b5902b0a4e0c2c28582e31d624fd40ef87dc80c702548848001208a15942b580ff21e6182c0319091124e1bbc0c8902b0a4e4ff4823906a8323025488480ff21e60004822860b00c64244494935100fa04a47be803303220584835819b1cf6188c2fc41618002) (q (ReplayFast.packedGroup 6 0x6de18689dd078a233200fc01f13aa04f44ba85ed002a009c2ff81b7043f1dac087985d0f6d06de186836d033e06640db87a9078a221445183c1116e22b439688610ba20b4a0dbc30d13ba0e644668385057e0b040db985d16b209fc535401f861a25d410f842f08320b044928ba3003e22ac4b295eb0b522d2220cc30d085e04f44ba841930ba03e415f892517460e6400f861511561524ad44419885e005401381110f5a1064455896513ba57ac2d4827d14cd10be09e89750bda005401385ff0ed6043cc2e87b710162d945d185830c2910664ba801f1235087e09e83bd002a009c3d48331043e005c08887ad1059005e2fd85f50bda17fc2c595a1002e184a10fc5fb0bea17b42ff8769058e162c266861309f2005e25d8016836f160c1b68199116e0f043be97f7036e22b44308ddd01f2138c3d69217043e29ca1a1c8611111063e1c2842e827b0d0c4ba89d50c7604f444289cf031e0c744ca8385130e21fc48589c6831f27541a189cf12ea18ec09e836d055220940c7898f0e6e0e5445b418f904a295c442858903320e1454183950efa5e640db413d804e007409e836d031e273c4b989b912f60e5c2d38835105e298cbfb874b053e22ac456811d023e4b044308418906b273c1868317106a2662417c58906da21144b1882f0ffd21161b6883f14c625ea3dbc845101659fa3d6c19f033251da1e2c38507890d0e1de81850c761eb42d89601003a009c1a181411f891eb631d83b90bfe0ef409d87f30bda17d40cf814d061221f233fc4c9045518ee31d813b0cfe0c344218385105910be0cf8199059a10bc165467f8c7604ec2fa85ff0cfe1edc19487ad0276210c1c2891a8f5b04ec421838512ea066447d839906da16243d6467f8c7604ec4ba867f070a275409d892593ba23361cc88cc8cff18ec09d867f12ea26e448d839906da0f044558965205e09f452d491b84fa29ea47dca7704ee293a466c36d033e06642c488b72a9e18523d6c8b72b7e185233fc19b065219fa31dc975119a273c2ff85f50f5a066c31d830d0cff19fc183463b93ba0e6447d863b16f123ee4ee839906da067c0cc858911f622dc30a872d0e6e03e455d82d3070a09f453648fb873218ea466c97506da067c0cc88cd17462b845ce88fb0726033445b88ad0e5a1cdc4308ac71bba03e4169838526b229ea466c3991236007c4558965119a573456b959b1671246e4e78317064228da47dcae1062e2e72466cb73205e2b7a465c9cf0ef62662464c8ab2582259445748c5861e22fe1b793bb0ffd1cbe1b7831d0e5e242245dd313309122e62bd96ae916f5aa41e04885829a221201bc121006d22be7ab972b2c19107e29e841e91534b14b0b48a3872e0e4c507489d8dc20972445c57b0b8522266ee80f930b9221e13e8986910b1fcc1dc92e29017202c4d94883a5765e02392c5950e4921fe4128269131d21f61e28af30502297243bc5a106f22562121c249048646fa2a1c877156101060cd81990a86010481c48778e6e2c8a422c845156e1cd4562484ba3fa07a490a48458e6e1cf45af482d930209e44c34827833a067c1bf982330320d9240dcb81157e1cdc5c1480f87560e0c971480b932a03ec4ba435586560d5211ec37f047919fe0cd801d004e067c09e970902810f1613e828914dd04ee33f813b133e060c1e2898104f208f44c3413b932a203c0c1818113020d544cc813b04f20dfc4c3435583360074013819f074e202c1aa480f933e19fe1418980877712eca9643558336067c33f4343803a008c28c80d085b3005401195d901690aa614489c6849712ec2e7423d802a06740cc80232df104ee1aa82d91036092c4cf839312ea0dcc0a3828d06aa009c00a8843021e066c00e82a913ba0ee41db813b12f6263c1a189b31f3227543f483bb137204849ae886d105a08f48f743bb8b6a5e6a1a1c19b01f650bc8ee91d713720b8c3ca91e08553092c4cf8975051a0d540cd82a9131e0ed44bd834313aa3e644d992ff0e5a57740c443438b5a0e4c1b989710e965df491242a9901e092c11d83bb02e625d41aa8027002a210c08782a913aa25d41aa8027002a210c0878f99136603ec8f1424b92ea0dcc1468355004e0074422839107560ea41d6813b13ba25ec2d6898f03365e8c4139683018221cc8dd91b312de092c171881885531fac1b98147051a066c0cc91e3244a482c8f882a905c60d0c964484585b2206e84592e286ab0d54188898086ab210c4ca42d9802a009c0a58843021e206c4ca8027003a05341aa813b2112066c0cc88450546402c16c902c908b3fb416c8fe6903726641aac355029a066c00e8027033e206a421c015004e067c0cc82cd05961d7c088483782961fc41c792e2906b17d40cd85ff033e0c0418383b30f5920ce2bd9848905f273c4ca873713a91fde0a587f6904b16c4b10481b8602202ebde83028fef0e9c1c092e28fbf1e4c3c681192edd158e35487df1046155c2b1931b06961a523efc34706a64c6c2ad869489e3071427845f98f4a17e23eac3af041209840a5838b06ca0a5c14c8145015a02bc015449f893e57023e6c6e110491f1e32494848f8b60f4885911701c645a23e0c5bd0f82558464a47c1894a12c464647bd84c206d412d479180325c5a28fc6c3121d10b648685ea88571844216842b0a3e45023b6c0690866) (ReplayFast.packedGroup 6 0x540ce4111802a0442278c01509e110ce00a84328c830054320473f802a1db221ec0150879138600a84e08ae300542b845df802a1f520a8c01502a10c9600a832485ff005417f42db802a0b6a16ac01505a90a9600a82a484e70054139412d802a04b210dc0150435080e00a820283f700540fd41f7802a07da0f6c01503d9077e00a81de838f00540e341c5802a07120dfc015037d06ae00a81aa834f00540d34191802a06420b0c01502c104a600a81288233005408c4117802a045a07fc01501fd021e00a808680fb005403e406b802a01aa034c01500d100ae00a802a85fb0bf4404423d88c608f221dcf8303ce07cc8db4015905a085400a44358876211c9488435229d07862ef92252416078489f424b8b16092a384c57b0bd51ade25c88788cc34bacc274643838246fa31dc59301fe4b1a30ad46b2481184e38c868b0e35075e0d682f683330664015820f01de54940eb4179852e585204ec075113203440bc809c87df1f841f787e68c1316cc0c245ff871e60b22fdc2c52a5d17d6009800f028108a6114822305e1001e0039212884b1f7c3ab84248be70ebc1ac82990f790b9e1b482e684070ca4101434f8fea0d3a208c52f082108960008224806f0e7401b45ed829a5b022e8c0012a19150e2c5861289cb16dc321442f86fe5c0a1fdc3b70f99067e1a9819e877f1124a52439b800241121b0c3af2fbd0d6e0a5962486ab053cab942e7861e0b9a15ec38b2f810ac61c3970c85535304b6c4203875e080a122c35b2dd9090e1a8941c8483052c7f0423f80020ac211ec5a307f5071e19481c683c7000415e419f86c2078a088c5b5022106762da813d87060eb409e419b8af22fd209ec66126f504ee5f4828117fd04463208820821f56d49b9984e804f15ec6014023875a588a00fc9410b8500762f9890c802b261c00a802702220dfcc11869700b204ec087801f003a2a845418aa715160dd42c2880112c2241c0c1893f152d007601187f70bda1a5c02c813b033617fc0c1817d2f460d543b5813d003a288440d80c11fb904f611f82451f7d00761378a41033609bc00e8a5280471a5c02c813b0336060c0be97a3131e008c5708acd15b60e8c00e40238736008c0cd8ba316522e0c00ec5790039008e1cd819b135226fc4ee85850039007e087898f033a06641bf822f0336008c0be944d2f46007c1e182a920d609047f2410f86fe608c34b819d033208bc051810e827706740cf87f3075a0d92013c015004e267a087c9752d2a2752020c7f12f4d009e13882831465007625980178486497200ac9870336067400e8199002a0dfc315822f278605f411e4015933e261c0ce8199002e0c341df8015022225d41c59823045e1a5c05189d5004e257c46b89a9050616149de8a44802b005c00a819d0332008c0a98041070a5be2020c9950636260200bc1990082054c00b838d0e7e04f200bc04102a60ef400b818c808308ec2fd85f50bda066c0ce85ff033e0664088897502960e2cc1186b70de6043c12e825b2cae07943848005208a0104879906b082a182c0b888c100ce40aa087c5fb0bda04444ba838b30461adc0878697076a25ec09d836f13a910661db83648277066c5318419115a2cbc5d192c50b0a5eca013c015003a009c0cf819900461ff4bd9872d0af616141668b190276150a20cc8c914c50f16146886e8687161c3be42d983ba07d491942a9904e20b2142c59f2c6d043e0cd819d021d063e1c6873e8223063c3f8882d071a044497188272ced0446154882d071a06641c8828502220f0c1d4904306850a1614283b5078a0b64579827115350f16416838d0d66608a154c82d071a22140c783c5075a0aa21e2c82d071a221414242d9851209d454242a9906e061a142c18f0315087e1b98fd0831f087c41b8285055257640c783af14ad063e15495d905b20a140c783c5104a295a1e2c5f50bfe1ebc4ee88cb130e26a405491ae85530aa41424343938e27744c796cb12f50afe1b48882850b087c0c1899e843f04f4aec882c827b005401180b3027906de385825e831f176c09d413d833a066409e887d071a08ba09ec19d03320e0c117882c822305343f8880e821f0edc44e401f833e06641c282ca802f221c4ea801f027a25d42f68015004e17fc10f89d5002e063c4ba401f8276005c421838512ea27544c386071351005e09e8975002e1dd400f813b065227544cc839302760ca4186836d002a009c14288b702221cb40db401f827a25d42f68015004e17fc00f876b021e61743db89d4803f25d409e830d06da007c4ea897b139e0e5c53197f7116e22b44d9872d0685007e4ba830d13aa09f44c38385119a22144ee4017802e04f44ba89d5003e04ec194830d06da00540138285022206dc39682c1116e441c884839125c506de09d819f03320b4c1a39623036e04ea142c13b0b1216bc1b6801d0b1613343af92c70c12149c07c9335115a185446f974b15c1007e4ba813d13aa007c1cc8397002e25ecab889dc803f0c341b683c1116e22b43968861258a377407c985d0f6e1eb41e29599139d005e09e8975003e04ec3ca87d7036e293c00b8285171d005e09e8015004e005c47d81110f5906de2c4830d06da17b400a8027036e005c1fb81110f5a0afc1cc8615116e0f1427284e324dd0f16588860714d50afe597860714f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12bc4d2488580ca2692228c3c9079a1142441c0c71005210e2ed8ac88ae30edc2b84739826e1ea4bab46098c12173a115c739045519ae1e783cb0b4a1de4b8895cc80cb019433589ab0a5612844d7406580ca1bbe0bf89768cd726840c0806580ca25f2318c5a9143116060a3854287cb06040c189e280cb0524032884307ca126425d86ef00fa2b9c57485ab0c62030c5438803076e0d042b8866b071e27aa1f2c0650b020f944ef484380ca1bbc1f284991086030c0608b0d151e14ac1db89f5071e15c2421c397100626ba295c3c9079a56ac2c3852a90070f2c1e685ab267a05b2377c9df0b0316044d5466b87920f3c1e68587014e229c42f88d12b5611ec25a8af48b0316042d68f5710e220ec4d7858f87960f3425084928b03030c4d74543879e0f342c380a72a91138e085985c84970dbc53140658a86275c12587e90292019443688430a95019627180648acb0a244e444e3872e163a032c0651342060c4bb854306f616043f48149079e0f3437788a710da217c4ab96831bba58ac7ec899109c6262405188030d2e4c12032c9b50b1619ac2a1856500c919ae1d285ad13421fa40a483cf079a19aa2b2c4bb0ac919ae0c18977135e1624335949a8acb159444184a109522c7a441cb0d096a2d022b2c9ab0fd205241e483cf079a161445388d108f21a7c57a81830aca21be2c4858513e115963f48149079e0f342aa88e510d220ec2b28b0d1e5227d22b2c3cb079a030c24944278d3e3d1a125c427029226ec4eb856513a221bc4d0824b136a1d0c2a1c5ab135d092e2d783c9079a150c1258499030627244d5897708a31a7c228486f87920f2c41b926f24fa26d42208542906f0f241e787350b024e847f5458fa93626ba2b2c56513be16bc2c785cf097626bc06a89c88b1f16b43f48149079e0f342ba858f0aaa26ac57289768acb588c1db89910aca26ba213c83713ae210c213406580ca277a213c7e90b4e05241e783cb079a155447f88a510ea4c3c4b7896126ba14544cd877510de272433c84270fca1cb419596af134121be21b89df2bca26ba41bc83713a1212e090851711f221d49ae483793ae20dc421c585135515262a488f7309d20de0a485a70fd20f3c1e583cd1126229445688f312c214543ba877913be185c4d0836f072e615a3a1c5810e851d4e39a858109cd1d0e1e483cf079a1fa439a959711fd15962b285ab02920f3c1e687e9112616242c28743097627c458f828903062b9a3a1c3cd029215942d583cf0fd2224c2c28575018e0f2c2e785b1270e21c441d84970daa2cc2318c5ab018e0f2c1e684990926238c43a93868acb21b49c343e18b6e571a1cdc37d27690c0618080c50182351a180ce51018634b2114c15d2f6a04520eec6311095074611181e281330ec414883870296164c08593c702fe05f41cd83e110865fec082968f015e02b401581dd00ee07440bd8565013107761d882912ff65a3c4168301061608a43a182d903ba02669b080990ece1d4c0344743a3f607143b3809884535fec148882d0f4e08a416cc2b7004e35d46cc87ad1b4108a6148864703ba0b6411489b687c30e1c148810b278e164c1d8814b285a0f840ee93610132211c3b38753058a01a40e68743008620dc185817104be19141e848378c8e0f423a1c3870b26042c9e3829102960ec4a1683e103ba4d8404c87530ece01a40e6886f020a0c2c0f6973687c30e6c0be8bf087374f1c085859307620e1c144828304fa35741cd81710e8620dc179812d04b6097c05780991ad61d9c3a981a68737357413e828311063d141f08387278e042c148814b020a0e6c0f6804d015e0b4c6b2872d0e124c4c45c439b876259a40bd8fc50aca094c6b88d6d2fd622f20eec7f500020e6c16981dd03ea1d9c83590f30c9601a2441c17f056d21fe0f6817a90fb1eb4613486f906e04b2423d3c702160e1cb8f82230595026604c83b105220b4c026822320aa04b441384ff020a179c2b0802b0426032c0bd484582ca054c985482f8e1232921f0c3870522042c9e3882d105e05fc15b83e1020a211405780ad00560ec413882831b0208240f69764908b20bc1c3829102164f1c416828304fa35ba41ac4a7194d0f861d881710e860bcc9e38837025a0a440858387009a0b4c3b387531086052ca168835093201a412f81a70c8a0f840d84843a78e20dc09680af02fa5fea41bc74305e605c49e3817d076220da41ac74305e64f1c0b8882f070e0a44085882d02fa0ec464c8579106a04b441bc0ad0132096cbfd4835870e042c9e3882d009a02bc16997fb0ece1d4c12f86c103f660a41418de48e874f1c14883872e3e1d0c056812c905f0e1c148810b278e20b40be8c76905b5cc43b29554904f0a44ab482d2869308241a4829704624b84026802a903724e41eb42cf85220b3a2fec0c302d24cc4ada454d8f5a15342fe480f8eda202e98a821e8ffb0824b9f47f78412574c3a28fcd27861e4c3c681ab04691f7e2c2893e8a970f341e788928a93152c2a487790a291f56231816d10da21c4469884f107611ec074841d09251f3618b8313187d1ede625830f18e9025e12c80972cf11eb61d184a70daa49723b6c579127d0b8e91882e323ed1da61a892e48e970edc342463b897258e20d4c1f5260207d40d44015802a18ea212c015084904f600a813c833b) (ReplayFast.packedGroup 6 0x241c49587d30b8e0a0c25b8664801725dc004806500fe277c018816d00162db40118af080171fa42bd800b15de137429c400b8af61fa41e783cb079a16d43ca802300162bd4b1080632ae22ba454386c11422167406381492ada125a005c0230af61fa41e783cd001612ac508400b80461e542bd943f0d82002c574416d96f6008c57c403180ca145c5c28b7b0f2a05b45c884b90062243498e843f145250fc3608515169510fe0328b8502ca10fa0b6c7950b6a01945c283cb079a5884031957116962a8c44e86c1145216740638497267605b22a2c0651381002e2ce84a50015145e2a284110b62287c144851716dd18c62ce8b3a8b631e54ab883bd0aff01940c5454580ca2db42da8cbf2c4209c454c45178a3209c454a451587960f342ce849089bb0f3c1e684ab82921684a7b447989aa04bc080885880ff01fc598807f162e0e3c7cc904f2bf20d7c255407f88f20e3c2ca80652bf2413c7cc86970e5a01fc26e85151b3612ac50f8b6d0b42152228ac4dd00ca0f241e783cd17122dac5ca84e70962151447644ab8e9218841e483cb00c610cc931447980ca0f241e783cd2bf258a482781290d2e0d7c26e872d0a2e139c47688d708f212ac5b685151711145e5a9851516d512ae24c84ab093a2cec28a96331611145636e80628823168420844e98b3a124a26ec06509462d542bf8b1a894715dc2bc8b12887f0e5c5a584a711c510460a483cd079e1fa42bd8893121e222a004c97700ca270400481258af226aa004c06513820f2c1e780090eea0492004c06513820f2c1e78009024b5d049878911224d002600489d7082204944ef441180ca27042cd87eb00ca10fc4e0412580ca27042cd83cf0796366c4be81250766212c4cd412580ca270440f86c1135e002c03289c1093a26aa005c3cb079a22cc24840098012266c03289c10b360f3c1e584a30a2e048416e897d02fa160c4d0400988221fa403289c10b360f3c1e682d709ba18c43f48065138217840058009079e17741e68165024a05f442e85c329ee26844a5890f0676160c3c392c50f7e1ffa251c0650946270226ec06509ba2702208c7e900ca27042cd83c9079e0f2c28a878513a2266c32e89b51192265c1c383290b62046c20888f311d213a427380f90e5a57822d8c29100ca270418283b10b6225f232ec065138214544e8859b1e8a265c32e89a10b060c6c4c145b1879e0f342d8465d80ca27043f4859b079e0f340be863192fa16c60a494f68a630f3c1e685c30a62243419e833b114d160e2bd836f0a6116062bd88bb121115261e483cf079a42ac2a1d0a729ed14c61e783cd003e0cfc1a094f689370f241e685790966126a09ec591027913761e583cf0b3660ca251d30f1222170a1afc38f0b2a0d7c392805309ea0fdc31185fe8937086423d443f879e0f3487194f687cb0f3c1e5974111e2196a032c43f03060194251897680cb126c26c83e500ca14c2251c4dd0936160c0a38543087e0f941e483cf079a1fac2aa88a710d2239cba684e909ce03e439689bb132e1a6425144dd89ba277a2a1c4dd07ca150c2d685a716fd150e26e843f03020f9450f85a51459137621f818309b914562a1833f0cd5128e3f581470a2a1e144cd449b89362684251818313be13760c084dd12f914561e783cb1131137603e89d707ca26ec3f481490c2e1dd42d88065079e0f2c1e685a7134a25dc2c485550a9621d4479935d0a2a266cb0088ca8947126c4d084a309b914e60be8a1e894710fc29c89d1136a5edc03281810a9216245828a29074a128a2a4c14712fa1fac1e783cd0b5a224c2854539887e160403281810a7225f41e581470a92150a2c0c3e5137514e629c89a48a871fac1e783cb079a16943bc88f48a570f241e680a70b0e11ea26ec18312ed11461e483cf0ea50f961f2843f893626821f2c1831356200c0c0843f09ba11441f28a0088a3161c442858703020f241e783cd014e11ec46d88d710d23f447e08451145216b45d244dda7121372228c18100fa18c221fc181100626ac032897708a210fc5828a1300fa414c58486970fd616b42c0443f8b0e06041e483cf079a029c23d88d511b6235c46788691fa2087c7e0843f0046150c42186970b5a414c514443f830225f42d6843f173201f45cf443f87920f2c32e843f0a56275c49089968a870f342c383c9014e11ec46d8869043e008c2a1884390862e92401c889135518c6829869710de1fac318858107cb0f941d2880290df0f241e68a01172a161caec847914be29f22a1c7eb028e18c42a144dd80ca221c03e886f09ba2e4444289f889bb01f4437882509ba28a447183a1154513761e483cd110613744f14883910a27d444189e8910b0f241e684dc91070e74451486f90de27f42c38b2a8a7f03344cd452b8a7e26d2285c86d116d128e47184a3169512be2859032893726ac14489c90a5612bc2d89621113a22144be89af09362642298c9a5136a14c44dd4803914627d224dc49b110518c62d68630895f14ac03284af100522de45b897c90072c245098afd0732030c2508802895f14ac25788cd073225f445189ae91c728a44518b4a919b28b45a783971145232e29c89d091930f241e790790e7a4e8245bc5d9135d228e0618802913b0e541cb8a089133152caaf46ef8bce119a295c8890a561bba444c065110f)) (q (ReplayFast.packedGroup 6 0x15142be8147079e0f340ec847529ed0766066807f001215142be859d0bae2d2c574837b106e0d1c56885d5062e0e4c45688b10efa4b1448385c72d722c32066c5450a2e0afc06680090a8a15f42e18531121e0c3418b843f10c2266c0ec82ce857f01fc2a284510afd033603f89a10e5a00242a2857d079e0f2429585c3121e23a427383cd028e53dc19e8919107e0d0426e806507960334bbf82bf017655c486293890c9a104a1a3c4dd00ca1ea409b816d16690afe56a87651555037626e806511be109403f85450bba17843ba82bf01ba2bac1f28aee857f151456a83e515b10376004836d057e17843ba8425068e1514ba5830f0a960f9455c8b6701ba14545ad40dd857e10942a285e10eea00241b683472e960c3c2a583e516ce15142f087750a960f942eb842501ba2c4a1f2c52f07c903762a284b101ba159434b852f1fea2ae22a5c5d7057e15145bd8abd1fea145434b8b6f01ba2c5a15fc4250a8a152c00487e9057d1786ab880648bbb5b1c03242bf8a8a15f40a383cf079a0afca7b45d78a961512212c06511be175c2a289bb13ae166cbb784250bba1a5c06e89c88bbb0d1c032807f1f325b1c4908367159e2b9c0248ab28baf1774004837b0fd215142be8147079e0f344dd859b114e217c48689571fb2175c2e245dd91be01921a3c0090a8a15f40a383cf079a22ac2f088ad10c20d1c03288b1120e237c2ee45e193ae1fa428b88a68bbb151400482bf201e26ea2a5c59b0c610196032897c80ff01fc4eb80090a8a15f40a387e9135e16742a585b1921e1c22295c5450a2f16744d7407f8a2e151400485b100fe171c4d5890f11a614aa2d8c5170aff00242a2857d028e0f3c1e68555a1ce53da03fc5450b3a01fa28bc5b113be145c032813d0b7225f223ac7e913ad019623a87e900ca275a23ac00900ca177400485450afa16841e683cf028e152c48788a512c2019423a8f47165624cc5a54475801215142be85a1079a0f3c0a3855510d205642a5890f0b8a11d44d5406580ca0ef40b2857e80cb1784032859109ba06744d044dd8b62277a032c545001215f426e81650012054c03281890a2f16c42a285170a7117862a285f90bc20afa1a3c7570b2200242a2857d1f325dbc1a3836702ae03e427e84fb0c46158441088230d1606fa2f0c5e102ca2744004815300ca5edc0c445f9801215142be84dc8bc300242a2857d0a92137687384dc8a9315242a245dd86f6275a2ebd6b9135516c600485450afa0f3c1e6859f2ca2243c4d78933135515962a2859b0ac9163e1c182d48b071abcc2f4565801215142be83cf07961b3cba04413a652104c03c8fc48a2b1fc4b8a8ff507121d642ac85570d5e1aa40f781bf06a21cac40e86dd0231142e3cc878f00d1141e1938ef886270a3418997e287f71b642b1416d899a16e429340878f520fea004c0090a89002e2db816102f500264bb80090016021c0b689d7057e14e44da853b134a142c4be817d1342141c2b2450b936a15dc2cf87eb02ca05242a5850a8a0f0f241e5812906be100c933416d93be0024005808702da275a15fc515136905b6032816d0a0e366c28b818a82db16540ce80651b36062a043c087001658a44eb40dd87920f342bc84b101ba40fa043c00b13ae2744004800b0b06126c04389970b1e25f40be89a107320afc4be859f102a56443ba899b02da5d5a2c7c59f0fd60f3c1e68149135615e4453890d126626ba2c1c9d10a9314dc4dd408793ae274429b89bb13be021c4e48593033a0a244d045439f8a0f8403c809f03da034229cc9b50a7a274228bc9df136a008c28ac52f1375002e005851513be25f40be89a104e20a244c88519139114562d087e90af605241e683cf114e243438489ae8a0f141c5ba853d16a5141e29b852f16c112ae20283e08017128c2cf857b0fd20f3c1e685c5121a229c0a4897d02fa26841418982801325dc0058545001215ec1e783cd0fd6167ca7b833f22a21b042e1890d263a13744be817d134209c413e899113120ed499589af135602f42c741258b264b1a004c0091376002c2a28977024a05f44be84ab074a46f458644ab8fd615e426e4125824a275a251c4b3135504964bb800b0a8a019409289a10946126c2558579164a2accbb588ab12ca60c4ac88775159e062c2db8137281912ae00585450b3e14c421f89d08947167c3f583c9079e0f34251835f0a8504962cf962909460d7c2a4400b80ca002c4e040318b2a4b1a005c00b13a204940184087abf2413c3548087092f1b742fc441182c25d5a018c00912ee002c01889d7082225dc2ca8497033a05f451684dd068246f45a74497892e268224dc595099a1d9408584fa892f25dc4ef84970a6216842ce8d9b1431125e1908982887f0c744cb4411801226ea018c03113750cee2ce86688063277c2a284110a8a00c421f897d0af60cec4848961120e05f43848ae886770cec0be8aad15d64f1c57480a30b3a126c57344518b3a2ba219dc45111d62574ace833b0e8616740be8ae8887f2bdc0be8a24806300c44e8406387721ea4b4940318a8a00c4031830d062e266c3d483b302da54f44cb416d826e25f2031c5830b3a018c45889070b8e01fe2598b0c80c70dbc2da85d507820e4441087a915a100c62bd85e10bba175c39b8507063a242445f878b051225744b089051072) (q (ReplayFast.packedGroup 6 0x25bc483893f0bd636c2314c30f0e7a22fa03fc07f05dd16ee0d586fa8a2f113c27b449f8966167424f88dd2bfd13fe7368e1d0a3e39ba21fc4ff1d4a10fc73c44ff8b3e13fc74d8e9f1cca3a8c259868c89ff167c21f95911cda1994738443f9db65f2211cc6990efa10b42a2843f0e8e16442af87cb0d660e0c3f883ab078e08e4104818f19060d9431497d8847309042a2843f047213fc28b871517f609bc72f8e21101e392228bcce704de336a27fc43f047216f43be842d0a8a1d1c2c884a907060eac1e387cb0d66090436a8bbf09fe16ec64182c5197a082c11985172f0a00640e991248b7712cc2dd85c10b3e3d0c7998eb306263a4a27fc4ff1e1d08e6216854507060eac1e387cb0d66090428c95710176193411c86d927e63f140e286292cd51df6216843f2d4e1d944a3476185e24cb234cc5bd0482061a2ddc90d121e2594430821f0efa3a4a120c42d048215142ca87470849166617785e1034e097229cd04f02521f6c36f871888eb026c2dd428b838a3f320dfc1bf0dba19f2120c545030611d421685450b2a584c8278621030632fc14587250f16052c1c187f10d3214e4113842f07520bf41b282410f7a02f44018d550b320ccc3b082ef121a1f7c12e931d050e1b046da97891b8116663c5842d0a8a5eec2cc4803875207ec24447d3ab22316a145c42d0b2a057414587d3209d03c60a58209045203c402047df92ca4b046a888af1e7d1f4e34c87bf84120af23cac59507e208243ca47538b2a1d4a145c78b01a60a2c2a2818308ea13048e647958b2a0af23b0c7610b8a15e4787478b82fa1512254d1ff196911d623a84a91e711e2606185ab0bb21b14bdf407b80f6096a3b2c38d0d661ff43e545638dc2158cb1085571f9a1e4c3c6876502325dd22e8c5d104bd1e1e81a81be8efb3a44ac88e688ecb06fcc2a47618eda32423abc0af00551cae81a80bb0e5655c23a9c733076e0e3c0a587f12d56413cafc87490eaa0b0c0fd81e527d63ef43a1c29d305e1c92399d03509c259cc0fd879330a912a62548f208e571e340fd46d58afa15e468246d18d6a1ab4034449f8b3a0314364849e8d9f4bd414e45898b1256ac37b88690f7e258cb5746998d3235a41408dd48d330a1c13c8e188cd719ac72e82811bd919ae13a826b1c310be617c87272e4d0036306800c8cd33ca498a87de8b633ca443085b08ccb12cc477415986e60562223c637258224342d08579088d02e63f083ef01721f9a331c0192785197e48385ea801b0034a2f45f98b4217e22bfc57f0bad197642485ea8cab17ac998971a8c7f15ec2e293132bed0c7e32f831f0fa518c633186368bf316746a245e3a8fe3ca2052c0a50152029c67140a59c1e0294682453f8b42210431b421d8d82030c2d5821c885b32ec29f842c8bbb1b5c49b85dc8bc31fd4947458b8f1224142c5400d92621772004c0090019177600489008baf00242f145d5801251122c5c009120515fe0048830885b15fc637842d192217540c18bbf06f6209465e818117ba0e942c545d5992231bc2168cb70d3e060c5df80a70b0a327c9de8ae511b515fe637842d1862060c5df8c910afe0dec1d0858bad46327a29cc539186115fe0c08bdc8acb1a5c02c861906fe10bc10493d709be1aac325953900d21fd4177454b818617322a4c0bd0b16096c13084f70ca21b6c13940e581ca45ba22ac4550ca652da216c42d0a8b31bc29fc28317f50a4e36888110c7e1242080c20907160ed40a693332a325af40d382610ec20404b4082930ad6448a216c42d1969147ebd588e11b85139e2ce8c9e885b251c65d842d09ce327cb1d87090a3e305a200d519080114e613a8cb68a630eac211452bad1e5f54bce829c88eb129c23a45179bae59146c844ff9e16591475644e782fa2efa26ec37512b1133e253854c885b10b40c544a580120de41d2857b0b8a4974486890f2582259496285d92066610c400871d0c72183434e891c89474bbc487442d996a10b421fccb7050e2fea216c43f030e0e04b36842d197615ec5ee85a1197a1fccb5a8fcd193e129c2518c5b10825c6a251cbfb05e2082413c8c16885b32ec2168bdc88a32434384442d8af630c431b92c1085a327a21fc1872cda109421f8f3d056e3a3c1ba8d4f0702114472d820907523c242c2933f12ae1ffc484907910021cb479d8f2d0d2e4b9c2c993050df608c40ae83652a12133c27f445188a2353a23ac4b91e4510fe212843f04120ea423a8bdd267e24343ef87091ded11d61d482091aa63c3499f890d0ed911460b78f20887f32ec5ee8c31268224343848c9e884b305c13c8bfa882706ac1a443e58daa1274ad643cf8b2a1d1a063c463270e031c36a95b6879b1ad40fd407b81e601ea167c57b059d0506ace9313083d01ee03d81408797127436a982887931294362982886db129443c434784120edc3708fcd0d0a1224393865503564b821a1c3a1094a031c39942cfabee4c4c49942bf929219e438d94310e3219340d541d9834e122206ec36f2b264aec2ea40cd84120ebc1298b872a3201fe37d81cd035501962c383a50686408493d4009819a07642a484dd00ca037439c854503b201fc004857d135e167415f85c5123220fc29f89a0857f128c2a240dd8a8a033406e853883b303744e840cd81ba03342a28b450b3a15fa066c0cd0012) (ReplayFast.packedGroup 6 0xd64b5e40a1826a058407780a088cb341c23c8135079604dc1c5814b020e0a9407780a10ade119415983651f7a162c28583e70fcd162ea3287e300aa4d22255c14b0e4a041c82780ef057601021e5c0ad07950fce2de818b000a017623c8593021258649e380ad02c20174015412f8af615e464c405d899a12ac88c40558ce219dc0344015894e12cc780400580ba005419785bd00ba015400a818b099a164c0979757000a05749f084f8800b16f40c5805d002a015409783e12eae194c0848593099a16dc1c581630206106c00296690f5e5ddc2f484f707e611142c5412f8212164c26685b70716052c09b812f026a05cc0b8816107820cc407780ad0a4602842b78365053a559c2f884f7268a110c22287c31f8e1edc75b44fb8b6e212420dc3b510fd015600a805d00aa0cbe36a859d1951015602e80150b7a062c2db814b099a164c08480550f320cbc1e083e1083618a4308815d09f213ec31384432aa209ccb2c87108c5304242c985bd02961304308815d09f213ec22182732cb218a425c84a71e5518a694b929525221bd46654611871608d220dc5b706a60824002817a87830e2c0a5812f026a05cc0b8816105f603bc05696f2865f133410d948080ab1334b2d81090b6e0e2c0a5940d09ca04d40b9817102c203bc02a80ad0142559cb0740ff853a5a3a02ec595002a16f40c5838b0f9257e426086ad00ba03fc1e08887065e12cc94443c1aeae0f8432982d481ff16f42ca87c90982062c09780ff08350176afc86ad0d6a16543e4838b0f723e64270850b06be139420d85290812100c32b8649078206c4346914f245a49a4948843500b9106e09a817110050d762ca87f10716052c0208237053a1ab4269958481ff16f40c58173026a04bc09b814b021203bc07f8040865f3b341448f168537184420d40f78b3e3ffc40a88850cbe25ba02ac32f0fc1005600a85790af632642de818b06ba00542bc857b01ee326200ac29b0212164c2de818b0b6e0e2c0a58015026e04bc09a817302e2058407780ad014215bcbea8365053a559c2f884cd0a4613dc9a280550b1711043e2435d825e04dc0a5829b021204d40778173071605c40b080ad014215bc1b280ffaace413a00ac5bd031616dc00a817b076a0e4414d84cd0b3e149c3ba881512de241c3b6883681ef0a6c26685bd031616dc1c580f726fa149c35a86ad0a1503de14d85bd031616dc00a9669209e1d3c26685252b4a149a00ac5bd03160a6c2db858b002a0f84002c593099a0e2c0a5807901a2027c2b987f5000200149ea84030356520200ac1090b2613342db838b0296032c06481ed01fe058c07b835d0ae6026c3fe80148b1716f40c5829b0b2613342db814b0fe215cc04f84670d5a57e214dc29b09ab15dc2bc8c8e879702bc0b0429b89aa0a6c3dc85bd0316140c1e583b50412162c09b813511025c5a08ac12f0716058408a80ad02c6156c050458b8a060a6c3dc84d5079616f40c583b5109624344b285b702f6222400980af09ff08241c5814b04524b841178163044a1564293879d2f950f2e425890f258a24344b2859f09fe21041cc98310c520f2c40b863905ae0dbc40088b904e21834343871d1502162a444c5bd031605d42cf81ed041213943ba879d0f325d14408484b8eda17ac6464831a67255bc34244d5971616f40c584c1109620c4827829b0b7a062c2db884b02f60d4c2ca87f10716052c3a487552e7e0af435680af0136142c034857309aa0f04441c4090a51212e2de829b031605c40ba838b1096004400780af01a203c4392484b8b2a1fc40a595f909c21ab43cc884b2f3a0f0442cc0790a51212e2db80c9111607b2418c12f026a200e1e080af0f8a1a36057843f808a1c921e0c115005602b4392429b87820a6c21f85bd031659a41d88137100624344b2859f0716052c3ef881d0412032c2f0883110aa1a340ae80af02f2070a418c3372ece0c1a346c209039a08bc970950103561304bc8443fafda0cc421f884b10b113fe34684ff099e2224767429b878216f40c5829b10390f062de818b0782220c45146298c5220c2451c8411061220e2de818b209e555c2ca87f10b6e052c441889d8042222e26a95849107413c2ca85b7029657e435a86ad0ede1c84233809b10eb004408a87248783167c14d881b078222c448385eb11050f061cc828307820da41b78d8a8ddf129c43a429b84120ed42db814b0fe21654827888b0082559c14d802109aa1dbc377857291333b44ac88e9c80930da40244757815a1d5a445c38b029608241d785e1209e57e435a876e911341e47694887999e14f46594885994a14f464e4297852e0102441c76d0b863bf429e8ef48dab3c146688c9b189e32cc25986d490fb3a741298e308d1b3c1471c8e1d1c661a34717487589663232437cc37099e329206bcf051962318c06b8ccc90bb15ec2cf8837127e24341388965184a564c61b443f866239d435f843e90b33b7c78296451d45212e14f87f90c6a1afc21f8ed8909309c461d483184e2308a314cf05108620c464c862918a921067828841108709c46174841906220de64687ad185520c649f890f04e24b14411d0791871207643e8c6a90071db463447df894e12cc762478b8aee15e46a043cb9d0e388c1e58e808efb129c2598efc8dab11cc2e2468da0f24c4c49f4665b062)))) (q (q (ReplayFast.packedGroup 6 0x113473a8edf0e7a3b62226cedb1cee1cd47384319897212cc7644063800a1134186806318ea314418c8bf0889b1f7c2e389111072243498e8005089a04042558c7718d631a46368c270b3a031439a97892a3a1f3a255c1011c6e09bc6cf446587721aac3588110889b00142de84c1271210ae19a924e87eb309c1f9c26f17e10d4e2ca879909c10b6634694d284cb1d5c392424987322434b448918846f0e2c0a583652d1e082437842278ab254a20fcc3f708b505d62cf84dc82e71f343db40f786b24d1a06bc29106150286bae950908b500ce06d91a6805b03840b9402b8a1614a200ad27d24624a740f49422800b0fcc2de818b0066035cb348005094e12cc3be8015110a0d4a002c5bd03160fcc01985b70142001423c802d015e106c06b8237209e1d8c3a8817b072259a4056802b02ba03dc0ba85fb2d6e07e42028073081212f43408f130f5e49344378c0483f314a43ba81f9110a221c2678e4708c907e62e3890d04ca092440941758716062c2db817b06a259a40b040f78b7a062c1f980330b6e02840028479005a02bc20d80d7046e413c3a8835f2cd202b4015815d014605940a980f70a521dd4acf808105b2020cbf6888701d22134c1840f7880a01cc25e91c52362445c92991c881af00cc2de818b000a11e401680ad015e00ac2db80a108360fcc0b2814b02ea01e403680770a5214942b584d301ae0d7c827876303f21ebc323845b097a1ebc323842b08b6052c07b81d11e262fca07bc15301ed07e614887ab061103de3d782d9066a191c0fc845b2285035e2de818b0b6e02840028479005a02b4057802b00f21494269856b0a5205d4019841b07e605941c5815301ee035c26084bd0c5211e405680af005601e41c5814b26c21eac106822709561bc4226871286a73aacc098ef4849309241fa828306a50fd6c0f8e252c8a38da16cc61105b20a0c1388353a26e35fcb228d7285b3607c40e426590923b540628e3a82c30cd416540d1a39a0244bc9403387e60014050802d02be16f40c58479015a02bc01580331e0a16dc20d816502a6034403c852928d21dd423284fa81a30fcc1c58005014200b40af815d0b7a062c23c80ad015e00ac0198f050b6e106c0a9966902f60d4406881af1052058420285290eea11942c541618b7a062c2db841b2cd25adc0bd839106a63c14683802b302e0244040840907ea0584232925d0eea1b04b18869482c316f42c5818a81a316f416982cb0fb61f5c29496b7080a01cc1e884bd302e450c94440339a0e60dc35a86ad0da2142c441402d81420fcc2de818b000a11e42db802d006603441c581630aba1c940a581010836094c0d68161046503461f9802d00661c941c581630aba15642de80a1031600142db85250a4e0fe43ba8237017a01e427480d104164d8211bd66904c903f68e6929724f2359c91640338b7a062c2db80a1000a11e4083841b005a0fcc1c5814b01fa05d401980f701ae130425e82d9046e14942b584d30dea12ae1ac80ef00da116c3378675061108de083838b029601e420180ef2a321b540d5823685b316f425e84c11e0a0fdc27a955d089a110422796672be214a4a9d877505b103de25384b30fbe1df400a8885117a3bfa06bcf050b6e106c86a92892fda221c1cc80d701ee4d843ba82c790b203ba15dc3f72aba187431194c48067052c2de87f106be413c25582bb12da1d443b182c700f201b403b83090a52191c22d81f90a8212f4c0b914d250a10ac9229213006648aa07ec5bd031616dc050800508f2041c20d802d07e659a407e82658ab6099207ec5bd031616dc050817b06a6001423c83f30716413c4b6822e80531bb40149296805b0e2c33281630aba15642de818b000a0fcc05096ab08f216dc281965b0a4a149c3ba8711017a0fe4782829f02ca052c0a985bd09d208ec080841b098200b4a35856f002a48b48f391f500ce03ac07e456f909615bc4868399073e259443e92e91d4113a67828465109200547668ed50bd6118c46e84e888cb11942b747118b6e0e2c0b185590a4e1dd4782847902a605ec1a883910e2215bc2c54711871606b4b7187d705a5199600280a107e616f40c596ab0b6e11e4083841b02ca054c3088f051aba207216cc3d105b2199442446f5845e1b5600096e88b17059427dc4fb261515be2cf8ffb109509368e6817381b646820b0cf65066a0b42050c38b0b7a062c1e580a102c6001423c813502e605c42558161026e0fcc126856f04cb21244438ed504ca38ea2b7cf050b7a167c42580d7121a1f7cbf6858b12ca469c8e79289102e226424780d9097a49f42249152814316f4002818b08f204d40b9817107960e2c0a5810701de02842b7962706c918a6308855b9e0a207406bc85d01ad11961cc858a82c316f41c5800503160f2c23c813502e605c4255846502c6156c050813707e616dc0b28153049a0584308c8492615099606291ce849b11e41e5855b014206b42ac81370b6e0e2c1048101046e185444d826482c33c14425890d12ca167c2de824d0fbe162c40a877502c212f4ae892888b170e8c93b41618716058c2ac81610a450936782884b121a25942cf838b02c615642de8399108657ac40b87750a464c840b084bd302e550c8e6922d25121a6c126853b1c810586683840302c21d74034820d2d7905860d6838b05a6) (ReplayFast.packedGroup 6 0x11740509686857f00140ba80d10cf205f4011832f2df60cb42118f05057e25241c8849904361c4c36084f6865f00140ba817d01a219e4011837f065e0f1c15f89490722126410d87130d8204bc27bd25d17ce14fc61d432f800a05d40be80d301a219e4be180232d6e005c2c98109065e13dc12cc49904b113de33c845d0806113212cc12f04b10cbe266867929a60224039852904361f5c28b871a802f5adc06986790206113424c8f05065e212c48792c5002e30bc4118c22802f0e8c00b444d8e32184c378425986723e241148c2d179e199c61d4229818203145ec40d1800a05f42de822908de034c25e981701a108a6048800506fe08a4c0b85bd097a05f4b8180d32f2908a600281752f8605f42de80910452042425e825901a60ea444088310a52086c3ec871a84b3164c26684bd0f8a057427c95d7258d08a600297c302fa052c011844d04520014be18005004613dcc0b85bd097a024428582592f29142e1d4820906fe18ac1ea888126ca20c400087b50a51113627b80912d6e113227fcc2f184630ec31a8c3889ef2fb45fc8c051806450c31a40e389ee4474071916e89f71d048a944f781be036c888444d889a13be8a981e7246111361378c2f0a7630a200dc3a906fe4f5c315801b25ea4bcca16809480370ea4104971727ae006c367417582ea0014237802302fa113219ccbeb0a7e2f2a0bac14b000a008c1bf85bd02ea08241d4817d25ce1f04260833921aa04241b297c7229e5e5c06f8489239a4bd4be944d385925182255c5bd098a06c404f9291229e08048a14411846a18941174175800a008c2de84110f82130437680d3252e05d48e6449fa45a079c8a7449b83c25d7c78943399e0a1f0400283a90412008c11486c1067216842e2890d267e0cba19ccf0506722f9a114c3a904120dfc9eb848911024d9427f82292c9511e62b5872906c90ce62cf925d12460ce462f8d3912b234f20bac30108f205d42d080c31caa387c26e8e4488f303140608478889b113421544778186395a0bacd331a62348c69681751a5111363e0847704ea113223cc6c71a9911de29f857b0af209d478a444d9a8e133c6ab444589a61ca4221d68f00d110ae61a8c3b179e30b43c48c2a8843142cbe5968e883f02bcc0187c488331e6c602441182fa00121f0c435229e49a433d864908ed007600e92b8879b16d4b1043cb84120e14a9182312cde1c4c00c81ad0ba10f0638c87170cda06aa124c36f04910d760d786752a1d0d6e201812a867b153c20f4137826e171a189c59d08c6127424941558afa051c2ce8fd1014e118c0aa833d0842245a173cc5706263272132c6c12f11021e2da808682e734d469b854d1a4505b66a48d590a9a34ba09bc5eb026e1712092c57d0aee33ea08ace971e6e5d3468c41038be217943cc87710fb903fe02693ca813f16f404f40f1829e2c72002c0052ffd03663f982090831027e26281b12511025e2d097f280bb017407f93fa8063083411a40058b7a062c01888df000901762f885f727f500c62de818b000a01741dc809702961fcc2da8595099a15cc24d810917160e2c2de84c10f8200c439c80630662027c05683cb02ba0d6c04d84110016150c1f084f909de477c3ba979d088a110c11d913927ba491c6398c5f18924ebc173409f8e720ee40a587f30b6a16542668573093604241c58725230a040c04f8543001647041e0820b01b2148c02091391f7a52f422284f68063001402e8b8b012e1f042de84c102961fcc2da8595099a15cc24d81090b8e244441c80f1015a05741ad809b082200c4b5687750e5a018c19887cf2496492437c8cc681e3052c3f985b50b2a13342b9849b07161c9404f966900c60cc4922409f877216d40b8809f024a05b423396ad2c0a5a3a04bc5bd031600141dc805d012e0f342ca85b50fe6052c44e8173041203c47e29669022a0f2c008872500a20d72078c0cb01e209921e6c6ad2aae17fa078c3b9071603c207bc271051230d204bc5bd0316001402e817308f216d404b80af0796106a04bc38b02960ee410495190fe617b42ca8725012e03dc1e6943e82e701740b9828917160b6e1388c3482e701745c58c6d18d2309c6398c75093e31aa092c6912f41025e3cf87a50da20bfc07b968e80bb16f402e818a80c7025c0b9405d871600142da8063077201740a587f3099a164c2b9810905b610ac04f841108ce1ea42f3968f27c65814092442b88ca0ee41c58fc500160f2c105823482e705cc62842db8b6a1fcc0a580bb2ae259641e0889d05b63f1202ec5bd00ba062a09bc5a110ce14f46a140638b7a062c03197ed026e001428c8d5c826f001403181372fda4e2427d8289198d04de0318005271216f444284c1094e10aa04bc173026d018e2de818b00c6113404b84aa826f318418e8c3c812f00140b9830d0b6a0e2c2a084650ab63184b5687a92cd204dc04b455b863a310c622855d189915069c484fb0a8112ae00293890955025eb3e830706b2025c11a44ab889a0cc492b444d889a001425580630ab60404a4f831718c6316462b855d86de16740a0455b800a12ac2de84c109f61df4944454185123ad227dc31709d30a2462f44ab877216d4b5687a92cd204dc42a80d6889b00149c4833524ad018e0028063089a05cc9c48c50889b0014031844d0d7e4e24198925e889b)) (q (ReplayFast.packedGroup 6 0xe9c19786ed078e04ac1df81310e161bec0bc85290f560bb411b413181064e2437680050b7a0cbc1e7978b2cd21c54009871b089a1ac4326876b026104ae04193890dda00142de837f065e0e9c1e3978b025612f438586fb01c6005c07f840501021944175823682571c6c3e286b1036a10cc00b80ff0101020e0178013000a16f4131808302da04ac1df81ad0ace096438582332a2e14a212cc37f2d9202440c383c30b6e539c0bd41ad800a05f4b61852882631bbc098929125361eec94c412b8b7a04ac0c38013000a00bc13181ad0e1603920d6c005075616dc0bd81350016004c2de837f02565b241998083005e098c37d871b28a612f410680ef0de206b43278e0d046504ae0418013000a00bc13195d502fa0f3c12c80e481070014009802f04c657541bf82150b7a1fcc2da83ad2d6a208436e86d902220ccc3cf81ab2b1606bc38d94530466126425e955b06b2082c051835d289a3c14169862705a205f40af83ed0a36020c1139217025648c493e87ed24dd0b462da81870b2e05ec28e82d087db057c28d845a84c70dfc37687f3075a0f1c1318333041a5b721f5c3ad02210efe1df864f089905b6976864d283104c60b68f190a7e04c21f4cc57194a564465440e79e0a039a15dc3c303a109361d385e081cf089c27d40e5af2a039c070911c805b00b4072824c802b00548e742638dda3e4c131403983960aec01c8364828b0ea41bf93d70c5605140e5801687ab15e4806402984120dfc014402f80b200bc1adc6971ec10aee14c81cd0825089e15d822686a70bb4221433997562fd45ff974918050b463f9860e857714f4bfc853f185d089ebfc853f186d089630c97528447100c3238528806350d401841b18a0254041684179a95e5444a694175aaba60ea098ce530cce04c20b9cc03180a2eac3348bf4804f009c19c41319ab214fc731412b8b8e2144074403180621baa081c63702da05ccb0b8d4b099e356a07fc139002d03c65f380a1899e2f6204fcbbb17725eac5e4409d979e030c6164017acd2061c3ab815d026205e2009c0050b7a027c00b8013030d006e0bd86df26e1004e1bf820925ce11bc1d4814d08f216dc009801b1102149c10d8029a60a03fc118401b8b6e0ea4315861502f5004e1bf820908de0ea40a684790b6e008c00d88810a4e14943cc954b25e63dec2108231002606ea00bc09f000a0dfc2de96c9002e40d4002837f065a00a404e87470d661f2c2ac85572e7e1d243ed8523041a01a43278712813b00141bf801700524b9c2de87c1098202743ed88090ab2155c11385232a86112c4409794813b00141bf801700520cb481a87f125ce1f743a480a101a65e74bb6814d0756559c04e968f008214a4034840901dd028600b800506fe00a43ee874900461bb42de84c10f824b9cb5b832d206a5edc04f8187000a0dfc0a683ab09ca559cb47804100d2196420180910f8a5ff411183d5228501766328c4f2f7232ca014c78f0a2d005e04f800506fe16f400b96c8804300840608476804335340628d32802f00a4002809f0b7a0cb40958017030e133433c837f25ce008c0a685b70756002c1ad80a100b9002e01080132f3a002a00bc0290256001433c832d06fe4b9c04f80230b7a040c00b8597029a16dc1d581750df61c4c02e86f10d2203c20bac6ab0d62086c0d584450fba1fd4391857306ca082c233405d8df61c4c378805d0bce1082095c005065a00a41bf92e7013e16f409586730cda1f640c3837f029a16dc1d584450986149a095c32d004605d408184cd097a1c64327812b0b6e061a0bac4bd08990346bb0823481431aac10d82730fb900a6002837f013e16f4b6485bd0982027c2de81870f8200a4002837f25ce0cb404f85b7075605d405081b1293a05ec09a850b295e54043ee875b01a106c622f950907d20fac06893cb2f2905d62db814d0fb219dc33884450a46149c22581712f290286002837f075616dc014832d014252740bd81350a1652bca8087dd0466188406840a18f82117ca84835305765e52014c0050122008c01481b106fe4b9cb5b832d013e16f40ba818707aa0284a8495470e0d0286002832d06fe4b9cb5b81b10122008c04f817507aa54241d5814d0b7a12ac05087d709fa581452682250dd203cc1f640a181421f7421c87c48957024425541f9ad864fe40fc45178f321f5c36888068a17534c29088fc8987550c2914029836216f42618091229e4a2401480852285006eb34801a89ef08241bf95cb26091176095954a883f5404117441997d630143d68bf687ef13341fb43ed992a332c5e183918cd233221a9c04f07da0342197d669030d0b662b68478811b0824164808d008e5b7a15fc171030d05d6c02817508322faa0baccdf1b7237843348dde81e703cc94586fd252503ce37c870325190346ac082328143061c0b89756813f001405097b7209e16541af95f906a61d2427086ad013e0154201845b05b214a204fc00501420dfc973904f0e920d4cafc90352d565edc5c5817d0296027c10483a90f7a010423c829d105603cc293409f812206c42de84c52d6e107cae483d52286027a050c00502ea05f4be180d10cf20afc237832f1102028410d87dd0a52089c3df8405278502861d4820906fe4c1411880af09a64f0c03c80a0865f0ea4104837f2e2e4f5c00782c9080a) (q (ReplayFast.packedGroup 6 0x57c1738c42858f00140ce85950b6a4dec360813d004615e416888850b3a1714486890f263a21840bc800b058d0b4600285b5075a20843ba819d0b2a4dec3608023070616f42e3890d121e244498e886110724a2400584c10e16617cb5a872d061a1f3c6528179058f031407742bf87460f9215dc3891059098e28c87f684b315e449941bd897206f20ddc59b037505e624e81788473158c3a941bf8bde06fa11bc52f0cb508d62ce836c844f0ef440d422586b2211a10ac3a7073507a6326848683cf0e3498f41d3ad4e1d920e8c00b047101b60369460837b168421841bb8aee13aa0d6c68b0e7d05461c2815083270e34359880c82db15ec0b6415f87f6057a0b6c36f003d057e1c48139022e156440386af02321904af14145abee303209cc389022e202209bcbc9206e308209ac69f2f6504ae1ef83dd0afd049e75195f71bf1040e31f95f70d4a1544ac140ff98d231dc31f8c0c80ff301c616807f187103465d78c39084e30d2002c0052fd2034207ec26b184103be6039037175d037e1c48763100d0346613800b1ac1023e628877b18e9020660e9591181501fe2ce863e80f30a0413a8de68087010c0474075854a1c92028c1bd00a201343924043808610fa01cc209007100b602c835b0699006e023804507c65b42009d35704ae08c2005c01b000a002c017837f075210bc0168209002616f4040818701be0ccc03f8013000a002c217802d06fe0ea4017801b041202042de818701be0ccc06884df0dbe069c0d584110df64f0c178807900ea14a2073c20103ce48ca06fc42f075208241bf933302624b540d384891285034621793d70dbe0ea4104837f010205140d5833300ef1beca29401b800a002c017802d085e0ea4104801306fe16dc0be801b02e200a43588077010206ac0d3840309be54ec2944083840207cc90c40818bc254641994077805a0014005817d085e16dc00d817102ca0dfc1d48073042a140c2de84bd302e01da00dc3a927ae006c315402d8a06002c1048005075216f426087c106fe01cc02d802d0102105411d979709124f0c42a8079093e48b41ff92788103001400585bd09821f041bf83a900e6016c41880130d06453c93c9291040255aa016c00506fe002c1d4842f00e6016c3e085bd0982082410a850302ca05f40b8802d005e435417780d0805b0014005837f075210bc039805b02fa00a43e085bd098200bc00982150a060ccc11f921302e2453c0f9802c80ef20c4294953b01a101ce10482c9004d016e2de803189820392016c16502fa016a013c20909a6107a00bc7f12bf2165404140158c961c4a005c005002e1c542de800b030e00c400980d30dde01dc04894b5082a01cc1e78027005a1124229844f002a164cabb40159e0a089c8e780152542123c93e402d8e2e00b4916822d146101de0098005002e1c5400586ef01a616f40c3802f01ca038c260815d02be0f3c01380812d6e01da040c0e301ca5534b2780e680ef3c4c15d83d0802f037c20a85bd0016061c01780050062004c1bf80d300e60f3c00b80770932114c22480270e261ac4bac8081074e0f1c0b6852902720bcca69971303ba04242ba822681030ccca5a899c80ef0f3cb05802d0e3252bc0ae904b0896064c3778076802f16f40058187000a00c406f841500e60f3c069801306fe0394071849901de0e9c00b80ff078e101404094950a5103be01383332d6e126a039c0d30b7a13043e080e5005a4734a30830100e601c414380fc81bf024400585bd097a034c07240779e0a089c09b84ff121a243c96092c50205002e06f8171025600141bf83ab078e05f401780310026049c0058135000a00c40be960b0359002e1bf83ab078e5e34005976d279601dc389975d279d01de35895c902da08bc1ac80ef00ee0c2a093c00502fa02442de9817097a049a06fc12b000a0dfc1d583c702fa00bc018960b002659a4bc680df012204d40d640df800a004c017803101bd04d63f887cb2aca562c3a882b50cde0c2206fc37f2c160eac1e396692f1a16dc0bd813503a6038c0e880df124206b60b9826f187630ac5d786691871037e681841904de10ec61b8c2f01be14f48a9416d8f461eac1a9412b800a05f42de84c10f82049ca4e85670059049e07297912eda4f2a068d14f00b6079c916405baf2247d48a793cb280a0134027805b242649a406895330919020e17e86d08063004c002837f0106034cbb6817d2796049c018864529c25e3a018c0050026020c069976d024e1bb42de837f02fa0afc9e5949d0b6e00c40b6871502561c2c11a93cf041a06ec2f286f082571bb4226864d025505b62de800506fe004c04180d32eda05f49e582bf0062049c376949d0b6e5e740b6812b0e160b1c11a41798b3a5702095c6ed0e361134358864f0a5a0fdc22c412782fa0eac2db814d06fe4e24410879f0f4a098cbc681ab0db24f3c0d783ea8063034c25e956f0a521934018844d08ca1c6a088d22d24f247d4948929b03d2253a068d1e723ea03ac0934083800a0dfc04194330c8a044438a93890de20834068411181061914a19802f002600141bf812b0e1a04440b686f1041a08c411a804d2ebe04c41d580e52d86540c29441318df60dfc46c411186fe0eb4b5a86d90222089430f861b0666568c0ae96b0825700bc1314083800a0dfc2de80832712) (ReplayFast.packedGroup 6 0x154a1a4c57b2f6507161fd81390bca0d2208cc4a70bf9037e3d081c50232037a1a4c6dd09e107be05d95710c9a16e41c187f107560534b6381ef0f0e1caca1a820d2d1e617cbcf97d4842702ec36c85192ae20ee40a687f30e3e1c9c3e583650426528c1a4435589e21b741aa82d502321784a758875042507e614883b30f2e0ca47e681f888130e243ac8ff506520a44b70403987620e2c0a6820900710a2e1fd828b0d5e4c6a1f8c3b900f63f121b1c6e127d65a5a1a9d55904260d26a608fc4868f001434c433f868e036215dc29102160aec9e34305abf216541f88621037e04a2181c1f3242d07be1c287f30eb23fd481a86ad03dd098e104837f075a1fcc370874b1e96207c13182f901b10bfe372848885730e1410482b90bd904b614883b1029a010410583852d1e04b2149c0a308da0bfa01cc0390bc21ac40d581a72dad00e610483b10716052c97082310df602b401c836504b6032c1a4412d86521d64b469739032204b4a9e427399f209663f584630d8a4ba4ae784910a1a0cfc4494247a05e3494a7a8d3a83f31f9418283030cda59920aac59b0b3a3c9207fc1c706c60d4a043c8a9121d0016005800500ff304413c8bf480773044b1c8bb8806b1b0436d881904e65ec2002c4b3006a09f401a85bd000a1304005807f0af200ec2ce8259121e234c043817d18e61a8ca014087816e02a48d0403b806a16f400284c1001601fc63580a902fa02dc8d040358b7a0014260800b00fe306c01a817d0512303201ac0b7175a029c8d04005800a0f3401a827d010e00d6005807f02aa00d463c8c6b03f21db4054963b01fe243c5da88d308ae435a01ac00500fe002c01a815502ca05f401d859d04b22434487896510c240dc9858bb32b222f142378279048d05566068c1302fa055201ac03504fa021e005805f85062fa201ac07f2cd202f400280870016140c2048c7918d607e4606876d0152118c486890f1226259498e88d3109e124c149891701d2107401a805f04f24e92204c07f000a021c005817d0076167412c890f10c2055481b828584f22eaa0aac59d04b2243c4698861121a2eb4610880f1e5205546048c1f1242305201dc57919520a1401d43c3898e229a0fcc59d0b3e3b5203fc1f900fe2f540058d1a80ff07e400285bd08120f340058bcd00fe0f0c5f2407f97c202a4258807e881307e45f3859f00162f342599639175202a42bc83df17ca57e42e28697121e234c86b8bd883f316f40c5840903f216f41e18579096616842e2890f258a002c1769389050216842e2890d2582002c605971b1825104e31f8c02881300141e681f8880b0ddc62b8c43193a2fdc14680fb2c210ffe60e903717890fb61d292c112ca5ccc7ab811b017a4f5c31586c128d6121440c43d1983640dc5e141f983f216842bc800b096617141e8890f1996308446986a301520fda1f2c1a317ed0f460fc800b0af216842e2890d12ca0f44af28c1304f62fda1e8c667194507e67ea80050b7a0ea41e8846f079e07e400585a107ca002c2d08579000a0fb425985c50c7e24346268c6306e20b821f6cc1f1812302c3b6837505c224321e8c00b0b4215e42de83d1030e57e434b83ed184212cc05485c5121e234c1fbd3bd19510fb61f685790cce09e45fb43ed801615e43338c1287a3002c2d083d107cb334461083df896618fa1e8c00b000a16842bc83d1096618fc3338ca687a30e942bc8c1f183a12cc3b69835121a243c3bd92c518162424b018327181107e6bdb8383030e5c0cafc81290a721abc387879903f212f20f2c2c30eaa1d240f295750e850f3e9b492e6878706740c343bf875e4ed21cdc5012e5d0db6490858f06bb0734199409f8dbe027a17fd5f30e49045e000803880eb1fc40a5838f075e0a441b2820f285a16540e681cb05fe045c03a82a50d5e209a1adc3292a550d4e1948150869b4cfcba343458412250c1a6841100021662168c59f021a2042127c2d1049d08861bc86a50fd240dc055885f10ca4484450888d044107e620181f90a51031e60980c717990cbe1358c1e857f0e8c3f597e0800b001415f8c2a833b16540ce430b82fa2f5a15fc00b000a09ac608426586f20502081c79d01f90016259800481fb0cac4a440f1893a30b203fc579020500861368cc8800b0084002800b00fd001600280fd02fa002c15f859d04b22434960931d270e03c42da937b018a099215fc5790a7e09ac68f40fd8016008400294d70b6e03f40628c1302f32eec3038ca681fb0c2407e859d04b24dec48686c102f103f618482bf01f90c261358c1282f34c740bc4301abee304a177cbe52bee2f32176cc1b2bee3322175c69f0d46307a163c3830eb23fd4b538423065a0d44b7042479756203c5f640ef99e640dc6fd409f8cde1c62010c4b3004100ee5dd90371825008616380050af2002c04f95f902fa1a5c010859f0b8a243448792c111a603bc01d80a921ae30b201dc03b1eae3472077c5790b3e171448689651b8614fc5ec402181a616f401091cd09821c2c8e98c3b048e025c1358d20813f002c163857905ce167c2e2890f10c203bc2bc859f0b8a243c430890d263a25940058dc3182658ac04f42e781fa30ea16fcca918764e1c5f342d185be0d12163c005033a16542da83ad10424dec326813d2712008c2de82c7093a12c4ab08bbb194a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c125433f904a0a0c6024337abb20b6a183c227019b0e14066427b8b0a0e6406e8317117e1694bfb86f70e5a1cdc2a2827b17510bf61418c0085b70a0c60142cb8ce61ac438d42b79aba0fd2151c5a30b990a762508ca684f72f442718bda84c712845dd42578d82151a122cc03062a318a116cc0306363132111cbaf02de2eea0f0c28317e9073e02f81ad981a09e45f84161888a334202fc27d00bd00be017840a81ef09dc5d540af8b1a04e203cc01919265afc60c8c33075208240218cc30b0a01e428c8cc5194202bc660817d2f862f04014cf29014e219446b93bd0d2e4c140148790815f328415b8c470b0a24244ab896112ca20f4acd8f2918ba00e45e0407980325afc60c8c3319260adc016820907522f7c0578cc5074a16b4650949b018621c441d97890d824f5c2448078815f0dfc19f4059879a098a021c20907520dfc3a386b30f96157c098973e80830dacc20402b84120e0c14b824d039a072c3ab86d12609006665f8019005601640208183015e32545e18c3500fa332c2c390530d2e06045f09515014e21b44698042815f0164020807d0dda0164020807d0302034c215822905b6474a020c00320a618841c1858d0fe20ea4104842f005a010417e818103060ad43de866300f35f5c27b405980f2306c64a90530d2e02a40c18bc307a2161c02c407980f20a04608407980fa06041408c21179a1e24609402b803200ac03c8c73015b09f460d4079815a01e4056827f10a502b61448c69181a1a8c05480ad176a161c20e9036815b0a24634838f02fe15c45ea8c790f1231aa04dcbcb04f62f32015c02b087d016643288d700874ef4651402b805610ca017c40d060d00ae00c805901ee010c056858d2ce60e3498d86ad00aa12d47cc835f1012188404d802b005d026e0d692910dfa4a5a015c2090b1a59cc1c6931b0d5a01547cc835f02fe13840a588090c421fc42e582bd013615cc057845b295e5d0c01584d6815f193c20386572786097a056c38d00863e641af8256808700bc0a5838d0b1a4c6c40487f100860d7c27a89210e4a12d4116809b09da172c8f39213066e493c1eb82a30ee5010e02181cf04120e342c6880903c216340bf820902960e3498d86ad101202b40579643002e1b9c1d7833100c6493c37f925a815f1c941168209029618841c687f1077e1d440d6848906a20582056c38d0b1a4c6c392809b045a02b405782090296202431087f10b961c84368876f077e0cd4165835105ee09143de82c91102088a0e7c209071a163440481cf0b9e15840f084f8839f0e342c6880902fe08240e781e182ba0af20e7c38d26361ab416a89210e4a13e411684d10eae073c20381e108a60cdc4ce828917e1078622d8645066e097c0f080bd180a2fdc95f8bca84af12fc14e84ad24d20f6c1448c6c80870e342c6931b0412095c0218808852f08241d782968087188425f829d095a105c02183e0853b0a2463340f587b631b202cc01900b200bc0c2814d0b1a59cc270838d1f32176c98d86ad101218843f88209076a01041da82090b6605343de80c902e2119c2b980f5053a135c0c881cd0a52193c3424321976a31b407d8c3e860f193c99c825e80b3016400c42f1999e0c84602405985e200bc0c283b1071a163498d869700b2202431087f10412094c02085e10be61b440b881cd04ba10f419b830685e30bc401742db8d920b6a178c1850b660e342c6931b0d2e016435688090c421fc410483b500820bf436887bd01922204233857301ea106c14e96d112420914b828609044712fc111840308b50b6e3638ca881ef00641c68571005f09d407b8c26803332fc01783b300320b6c64a8c110d4235e417842db805e006435d82db0765112e61084458c0e2f22218c183030210c45e744438152029c5d642db85b6306c303818317850b6e34f8183016e46ac0549749175900661d982db003210de0c08bd685e3060c5dc4019830632545dc801919365d54b758c2a8033059464a801904ea30aa16dc2f105b60eca0d7c1af06650b6e0c18bc31e52217c96082db03022f8216dc2db19965d54a8a8c3485b7059400c82db186910c65d78c371e5210dc011885f184a215c618433984ea2eba178c183050e0ce200cc183085e00b410483a906fe1fcc240861701b21b8c37282f10e4e01a420880190cc65c5a1d9c3b319a2332464c818117ca1e2465343b399920ecc213c281183d0ece64c84b5076609d461c442183022f921d9c37f09021b0430b87f3193210bc1048181005a0bc46538be50766318a20ec86511ae4ef463543b388c65c6c2d580c32b6d00be21084272c0e109c017841c872703ac00442dba70e328a017c02f0512325210ec14b07160362017c7f3051209f460d821d18be0ecc21b8cc7005e2f8416d814d02fe094c5e18c492ea256aa017c27d183616143978c49052200bc96780f6843b08745f0839302fe10c45e1421d872603dcb0f821d1945109e639828717e1107620e8426883f0354653441d887e10740a9841f18e2245406a8c6a883f0a2421f441d887e107c144841d18d110fe639843b85062ffa219c28918d110c670586f6884f31e41448cca8843332420fc28918ed1076ba48bb4883332ec1aaccd12d36318a145d5f90d5e2e2c2ca83fb071e052c3f983b3038a0a2c1aa4213aae2084c3d943658f82) (ReplayFast.packedGroup 6 0x12241b086df0b7500f61048ca919a22f242d580c306f61734b5186c1073a12241a28c64806b00d4615826f17e900d60c095d900fa00f40c1803480bb0decb51403d8302576401e807f264e2f9c5e78bd906f6120401182290d820a8c216403d83065f0c0c095d9007a0174794885f258203fc16f967b004610b203ec1812bb2060c03e8035806a0e9401e822306f6178c074407d830201f4049cbcf04de2f2a03fd5d9084101f6aec803d00ba576403e837b0fd205240b2837f1e52217c41e92c1111e0b7c07f93872cf61204c3186d901820e8462b842d0d82059c1f5824f0d6206bcb42407d86f60594794885f25820b7c24093890d8210b42d3967b0a9630b202ecbaf17922eec131848108c616ac12b403d987209bc6014035979e147c5ec4003802601e400c818300fe0174001803518222ee464c935910be4b0464685d9086d00d602e807d08de060c01a8bad01ea30241d283732d46304a01ac07d0306000c02e846f07520ef4049903710ca235c01a818117ca58d45ec4035a06e21a44b1885f12ca4b041bb8587028e110c05b85ad074a3d5c05e96a3194e310c35296092f52088464e872d040a098436f803d006a1f14825987881272f1c5dd963511a24b042ec8914800701f4237818307065edc82980032f765c0c34b86af0e5a1d243ed830d034e1c6424c80af01262ee46208c8f2f723152049c443012502be5d68c09182a5ee46054093850a161c81b886510c6235c44b847f08c6101202ec07d0306209464d8c2102c2060c4128bc908de0e0cbdb80032f765c0c396830d00b901fe03f801300f2006403e8183104a024c60e8bad1842161c0578c1f1e52217c434896512c606044848bcd1812577c38a8c0a815f060c5d68587104a3084221905303021a5c5e68c132c361762049c01300f2006403e8183088602dc1de8151012602bc48a81810c0e2f92057c07d030602dc2218093074a0a141bb96a302f1024e0c1905303021a5c0498ba90b0e40dc43288d7277a2f62049d0530d52060c1d28093015e1b7c1428377206e217c43292c111ae3d5c05e825f0c965a8c0c2871881270e941c19703000605fc1bb903710be219496088d71eae02f4b5181850126310a0c2c3832e06414c3548697093212ec0db847d18fa0db41ed8c9c812702f4c1e809307ca53a20bfc183050905460098079003201f40c18443104a2f241bb8fd110ca235c0b08183104a2f242c390530d2e0fda074d6a31859031e5f58279180d01f603e8c1104d630aa03ec07d018e03a407ac181179903a6063826b03022f3a063c5ad02ca031c135827917d5031e6038c130942031a03ec0e901ea060c03e8443010a03747ec885f258203fc9c3830881ff30b4b8d8c2481d303a407ac181179a09ac5e740e9830601f404280dd05ce060c2218fd910be4b049c4842d0b4e03a46039387182503a60c184431fb221a44b1906d0e2a060c2218fd910be4b04b4180e880fb01f417340e988621cdc61140dd865e30e2066cc1d0ef2305a048cc370ef230c2047cbc50ef22efa046cccd0ef232ea042cbad175e099c5d5401380f200640e795d9056e2094104801318d231dc63c87e90b0a00b4046808f17aa16cc0bf83b5176a31ac0a380a71e52118c2d484a110be21944538965263a235c26393bd0d2e021462880910d821a1413087130cda54e2048c39f0b521244b3a881907f215143ba8522810b05fc5da80a718d6128423195d918ee1614794886511ae11ec1ec93bd0d2e217c0a3882518f216a43f488a7098e213c1da820917e2024425d8c6707b60214636854901d1024616587170e361b6c0d3867903220a64633975b01e9023e0098c69104a31e41d2808f06ce0e2c5da96a318d5023e412801318f20e942d6814918d200b404695d918ee16143f48c6b08c61284061949b10da21c4449883b098e5e2424986c107f20eec63387d5047a086a046c82518f2576463b8c75011a2f540bf8bb518d6029c79485a92d2a217c434869712ca258c37d959325ba31441298c3e811b576463b882518f231d42c2808d011e434c0618c6a811b08241d7834d019a30fa009c1e104120374016833f0732023407f827b02fe0ed40a89333070a54640d383c107760f2caa5809100261c3c9a1829b05062fca0a8c151044d03feaec82db0b0a03fc18b81850b5208b418682fd2b56217c434896512c657acb5787750e5a1f8217ecbab06362ec2116c399044f1bdc1d8408d81ba0cfc04683370b0a0dbc1c6969b2d161514b5785af0e5a061423182271156092c186831507de5acc5f942278b5a05243f583c3208106161418bf6811b037419f85ad02ca0e6410483af011a16145c3933f0396255cbd98697030a1bec1c585df27864b82046c0ff075e059401682092bb2329c62680c32d3a118c250836910e25a8c41d8bc72f12124c1c586c107f217841dd848907823224009808d25c20d14116870f0851086e051854525c216bc10d852282a3054418a934c82a32fbc18d8c3c81bb00b419b833f060e0bf406e802d066e0cfc1838399062e0ec405386f72d2a0c3411386970df605421d8c28317550c5e01c827b85062f2a06ec39904f605fc1d880dd062e16a437b8bba87630e6462b8bb30b5256ac2c4860084f709ec5e943078b5a0c1c1c680dd05f90e361418bee860f08241d7933f1156)) (q (ReplayFast.packedGroup 6 0x4d7462f430199165a6c62942b78f8217120b7cbe102de2f32074c0d10e2a03a20b5c90d121e4b04abf886102d64e344ed8bc919a2047c08e800883ab170cc2494e5207e325a0e2c2ed192903a60068091045207140ea890d01d1091e15b8bda81d303a4172824706aa15ecc24877c848f2f8c4198be483ab4b044b28637048e2f9a074c50301d1071606883ad0452140c048800d01d2034c0ea81c50c6e4b0448682e5106a15ecc24882e81d324848ff80e8840b081466642e78f820b962cd95b51e32171216fc32d06fa5c3c1a883c6806f00dcb5384090a2a0b6e628969b18f100de63a8037124231b216cc579030100de2bb80370302314406f8c7885a332b413f8c14859731cc60686b718ed0b1e62a969b19350ade62c969b19650a8e60b8607197508a60068346842f1f0429f408f979a2f945ed808f17cd07165e582290c862f4a0b7cbd9046a2f920b6c37b0b4221ec90385c3262a055a067c0cf1e3905a6653816f19a1033e0b78f3681570e5c1b785a1029215ec3f4852f046e05b4903890d121e09dc090811d258a0c8c45c8349113e1cc410b80ce80cb02ac032415780c20e4c0ab4091984605a4048800d038a2f3c45a8c3b058e0a7661c857b04f7199c61641c5979e00146158c310b4230d4196903f121a4b049ae8c25074e0a44abf88b5187507066038235185905a600685bd031200340488c272d5630e42bd8bcf0d4e30b2048c00d179e05242d08347185602442bc85c3121a4b0498e80d300f230b47f1816909060c4a0b3c57b0aee3962074c0d300f2473a068c00d1fa9024628181c5186d00360068c2304f60eac0068091084616f461a8c37097200146158c31038a15e42cd85bf121e4b140be80d10982059a048c091001a09ec611817d01d230b461c8baf06f61c2448788611fa230aa048c00d04f6308c1d58005185630ec259817d175e19a461c8c3b0b3e58e460398250846070404887150f624a9a047c379011d0a6e603963b185909ee00681859aba309a006c29b001a35740c2827b03a216e461f8bb10afa166c9bd86c1188617ac486931d0d1e3102106c7f3029a51ec106852a85373574006827b18122ec414cd63b188509ee0be8c3e832312e40c84267a4de4a7490b892f24f90616006818484c7243c11b4257975a09b45e1422d85ee5c72110c959182108166638c1d12162f12006c00d0442095c005853106fa08b40be81d11aba098c0748537040a32945e285b1192d098e006822102fa14c412b837d001608b4074812f03a2166c2e1890f10c209bc5fa8bab1e52300a12bc0050a620df41dc814d017655c432684010d261c541a9425384d63072127c3d11929093605b91a10b8a61d4221890f177230449f48c98847b2f0cb1e8c1a845b0ee40a680bb2ae23e4c326820d0801089e63b8c6d181a26f463a42238a6e31d2110cd5d07e5060629b8180824f24344878965258a40bc0938e9a835f1de4678410d86023232047c59f028100360068d5d02ca4c2c047859f02fa00145dc8bbf0af212cc2988bc529ea06bc086408f811e2ed463c96ab0b3e2484bf68c6d18d615dc6e184a70219023e0478c79099e31aa047c531011d086e2978bbc811f4c24047800b02fa09ac5d6408f82fa2f145e3808f035e0ff2109d02f18a1015e606805718e5003600684cf025b09bc602400d9aba00142be8c8d032a32a464f84b30746084c0069639306a304c3bc96a7194900360968005085a003429b82050cd2325c2988c68801b1bcc1d180050afa4544be886cd0da61dfc0068c770a620232006c59f0afa170c48788612c7a3ca4006412d8746167c002857d100a325465b821b096658e4c1a8c1b0f0a1de462f812d198d086e1c88c94801b167c2be85c3121e4b148a887eb028e0dec02587ff09b60032109c7c10f36328a102c53718ee14c466641e18a5e32ca0e7c5370ef20b420e2c53718610706617852f186106be29b8bbe832f40dc60b40e98a2a03a20cac59b09cd06462538e84830b310c2678c4e830715ec2be8cea83031de47ff417f8972129c687417989821f040b3c92102c347fc944415f8afa15e468441518f0a60d20a1c5bd1c6903fe1388c3881eb0a340e0935d02420b92074c0df071202ec07486dd042501461c785952bfa0142035c3fb1f9a58842ab806a81d3125c0af40df87f607140a187a701bd02be1db87330aae587441086e30f0d027e18e97f0813b21ac9ae407f899214cc115407d832a065c45040798452027202ec73706ea198201ec78518c100d61bd8379175900a61ba837b17610066aa58e130cda1c4a009c6e11f9a1e4caa54003803201e400980032bb2060401a8825030600a464c8bd719365d545dc4029830200d40c1842f00fa00b410483a92bb200f45d48be517b2161c014403d885e0c340c18209075220940c0837f2bb200f42d683a500fe11bc02e80af014e027c7ec885f25824d741f6842c815f0e9402e85ad1776098c5d884630bb2030c1e28871085a20ec2d782d92f12124c36083f908b901766318c5700ba2eca03fd5d906fe060441283a9030610bc01e807f015e5d5404fc0a70b0e57641bf8181104a0ea40c1842f007a0e942d68209194e0a7406196a30faa0dcc6448c4d0976027ca8c81ab026102be5e29725177501fe6319755176501f6016820907520dfc1a2824d0cc6) (q (ReplayFast.packedGroup 6 0x1d3409781a70b8a0984486890f123208241088965258a20fc10180b1014a22e41b58cd1048a174a007c005002a16f43e0800f065a151401384c50035009e0028015001e0cb42a283290f820a7c06885bd008e130402980cb2d765404022802730025b4409c9288804f0a7c06885bd002a00143e0800f065a0ca40238053019613042a283b505824a24013813880a75b6c2608415076a5b547e2817b0696084404a8557031a5c4c038825f25ea535402a8110808f001400a800f065a15143e0829f01a20ed40a685bd00b6032406584c1008e014c04181e3064a0632041c5bd0982082405a979680a70ca42fa805300de01b694491f50a1249e2029d64106960d64aae8052808f0b143ed928901060f4a007c7c1000a00542de800f098a02e43ac842d003701ec944400f8f82001414f80d10b7a003c06480cb0982065400d96bb05ee011c1ab93cb057204ec01d8443230a07f48864047b07e590200dc005053e034400781950b7a130406587c1002a011c03695010036035c909872d0eb204bc35d85c524a2243c6088c1f18364b1417587fa808f16f426080472e325e5a037d3432909011e002829f01a2003c2de84c10f8200541da87590e9a10b4023806f2512108c09c406f9df25af40c640478412084412895590d76015478980f317fd003e20a87c1000a0a7c06883b50b7a016c00794c901120254164806f00e213041ac821127be097c37394d50c8a0442007c005002a0a7c06883b5029a003c00d8047008a035c1f1875d0eb21d340ca82612daa0d3c0fd94f3042a0e1c0bb416380f644ea041c0831a25039e0738d92827316f4147852f05a104ce1c380c901960a94116410d82fa09042cd805f0595042e1ac834b01b503ae1ac834b2e71038e63b8cd1048a022a06dd8152b89035ea8096cc80a7014c16940b1981640bc61040a5842631e203dc52f0a6a31fa033c5030f6200bc019403d821a329a019d1ff254d00be9e8803d199d005603d80a50a0605940a6829f01a208ec0758387002a0b5c04c91ff21d20efc107802f019605c412a8251054a47dc950923123d218f40338138805f0e1c28185bd013247fc1488101076a00bc05880d705ea05ec377803304be155c944800f020e533c0b19713097a1c3470640b18de608ec2de813305e648c412f86ef299e4a2493e84bd036e1c3420a929f253a18140d2402f870e0a44b9482b10736038a00ac07b01d605f414f80d10202146437980a50a060ed43d8802f278e042c14a973501624f6402784fd0ece069c49083352e3e0894121825d1c260052058c3b5066a0894b8b402f8a061ec411d91ff254e036c0b886ef23ee02c49449323005e1f1c220923105c61054224929d24de019c62a8c5909de0f7446040db8a0647fc8e784fb01c2036c94491a70552254c22480b080670e1c0808519076a473c0bd825f0dbe07a4a3a85e903720b4c0ae803282630a441c39729033d035e28180d7264602c2075c29f01a201ec28c80a50b36140c1da814d0b7a06341be8715078e1ec40f8817303da0a54377824d04124ccc0988073047e1ef40d381ab128603240b88565268602cc027845b01d5093605b85030f62166c01d82e50886243c8d7886127a20ffa0f6c3b50b7a06341be83c7029a47fc0f68209026201cc11f82058606454a0f8c921008647fc0f6c0b703da110c8d341ed97720726b1e8c10836b0ffc64b419f854a5c7209cc1c910b6507a075c503049902c628191ff036901ee058817d00f605c414f80d1019602942cd85030b7a03ac49093c70132041419a81ed0eae01343e084c124260b2c92781f105122ffa075c387027205f48ff80eb23ed04e61da814d040a02ea075c0c901960a948f480eb21d20e1c0b2823b02720b5c9b0825504a24a8491880670c7a5f1209cc3350f62495c95382dd18be0a24628407b816205f4052829f01a20ed42de807b0272026419a822500635c5c164803082730ed42818fc5012a05ec2ab8387029a47fc8fb927d0a264a9c3d894010522593412f942d039a0bd40e58139054a598a04ad323033e097a03dc0a50a0616f414f80d1016205f416f8387076a0534b0c8099066a01ec112970b285a096c04a8260849b425c0dad1f724fa144c9534177825e1f042e2890f10c206d4127803502ed08a66668cc712b2325a0dac12f0f8217144878861258a093c0bb810d26b608d46084177825e334465383c918ed02c6bff80a50a060a7c06883b5029a0df40588177036a4dec102d57104aa1b9420041b586fa0a7c06883b5016205c405e83c70e2a0294281814d0b7a1ec40bc81b5041201dc039823f09820b9c3e0890d253647d4909914f12ca4c7428981f307d20c4c5fa41b582f202942cd8205027614dc11440b1853e034438a80a50a0606d43f98fc505465b6ca6085f50bda02c20dac37d053e03441da83c7014a05340bc824d041218ac9eb80772a324bcc0da424d8f8204bc2cd85bd09820932058c0b101c505e605285030b7a05e216fd1ff06c90a8e1ac829107e101ee1ac807a814b16f40e88005048210b405b80a5124212a48d34095aa320252114c2870479067e12d92f525e6193c0cf40e999220a8c5df40218042307a068c0d10452024400680e9116a16f40c382df06fa4b9c1238237121a4b044b2863717a640bc5f343158a5e323a184d2c1060f) (ReplayFast.packedGroup 6 0x218448692c1036a02549ae804503b6037c1138ce500a60e5c0a080e2808b31545d99037181500de002819509aa47fc5eb8bdd17b62f64264846321c61552000c4d5000a001c14f80d1006e1ee4237800117ce31e465e8c2101ee32cc1cb80ab240e3344090840918c9000614f80d1006e11bc00280071aaa13542de8067051e03bc022814b070e5aacc078065075e0a44194942d2afe080c48689572bc2000406d85c5069205d43f18499307211546074065800a03bc07480f30083305c0208c5a808b001c00284d5006e019c077829f01a211bc2de828f1aaa01941d7829106521024abf801b121a0112032c00501de03a40798bbf182e019462d4067853e03442378005000e35542e1890d121e259496280672d5602e41d292072066046c3ba835b01ae0324124841880cf00140038d550b86243c430890d12ca0a7c068809501125a6c1d292072066046c3ba835b176603a481b80b0806f00140038d55016e1354379829f01a208ec8ff808d00ce00dc2e18919107e01d45f38c2106d60bc45314075816e0a7c068823b000e1bcc00291ff011a019c01b80991aaa13541cc8107021201d48a88fff10f64b449034109800a03a42bc85c31ffe243401789650fa632e2083c00517c62f743c5818080cf001c38a8067068d026600280071aaa02dc03880990b86243c430809501121c5401b8397036a060409b8c9a81ef078465e40f38a5e091a077cbdb0a5e2f72076c46f0315038e01a87e90b42170c48788610292481c43d84db02ae2ed407b8bac80a7014c60f40cbb00a334463c89db17920e5c0b6408f85220c9c047971f3009023e1938291053e03441be85a10b8624344879603258a3344610984320621cb49ed8bc88107001c78280b7053e034411d86f3011a06542e1890f258a023c48692c106fa076cb5a830d1f9a1dd4a83808319724d7463040839e0a170c4888839121a4b0406587d126ba020c5fd408f97c62f945e696cf17b50236782808f1aaa05242e180e3121e1fac1d292c522a23ffc903887b0c720234066837900961ffc26d869d0c1a1c742eb85d5126a1b5c24594f701da1444265959d1971038e6678cd11842099465940cb98c631641328c0a811f023c5f14037800e2f546378037074a31e205bc007053e032c3dc80e301de02dc0798107192a2f846398c1b05da181c0558957178632b49608f45060d041e00380e301de03cc05b859b05960dbc13f8220820316f4003818a81e7332460f827f18ed01561d2805481df0a7c068846f0195038e06596ab01c503a600282c71921038e14f80d1000e032ca71838912b5035e16d8c6e8197001c0bc812f016e166c05a890f258a032c16581c504fe307c09a8c10819705e40978007016e02d448792c501722434960935d01920a7c28380d08193315460595f718c502e61778bd6816f00145ee8c91196e305c43b8cba816b166c00281d4813301c40028d550b86243448792c112ca21840448095005e0b1c9ae903301dd02560028c91032e2efa044cbd7175240dc5e6408383ea080490b957922a501be2cd85f880ab0e74632403185122f82013c279183500564868bcb267e3012000c291077e00041664007802a009c14f80d1000e11bc0a682090ebe0ed42de80310192032c02a81e3031a04241924055819603240c6810906ad00c6237814d038e08241da85bd031a04040184027802a01bc194800700aa248414f80d108de1464013406f800e005414f80d108de16f40418015053e034402a846f000a15142cd8007124204bc28c85bd0dde063400c85c500de049a013c0050a8a166c09786ef004d020e04c818c80e315f42bc8bb880b7167c0aa405580b600143e0812f085a166c2e2890f258a01c402a803c80e3016c002810c80df001c9e39735000a10b42cd812f002a1d7c14f80d1076a5c3cc0d971906ae0a8cb2689790031016e490800680ab04bc2e2890f11a6218401d824f08860bac86b4047816e00ec22191a0808b340c00285c3046e603c6478bbd0c0e305200cc0191841006e00280e88033326c31f8cd0801f306c651963b1785001e003829f01a200540078519076a1bbc00d83291186006200dc00f00aa001c14f80d1076a06c402282c8800f005414f80d1001e11bc28c85bd000e0ca437780190202063200cc005053e03442378545011200640978071008d006614f80d108de050a003c005002a0a7c068800f08de15141da801b0dde0154041801900b601bc04480070cf201ec92281fd229902265f4827d17e1001e003982b02c5016e085805a80330a7c0688083002a16f425e80190cf2016a041c0cb01920e1408098271286075c15c4019853e034400a846f076a0534bff8387209e04cc08395192bc206cc0d3801880e3166c2e2890d12ca09dc052405b86b20d2c10495592dc21c4a02ac005002a0a7c068846f0a8a166c28c814d0e5a1d6409785c5121a243c4b292c500aa011c0e38101014a22e4c0780e3178d015600285450b3604bc2e2890f258a610c029c27d18ed011e5f482831819006e00d80e4808b03ac022401b800a005414f80d1001e11bc2a28499003600542de96b3097901160028015053e034423785450b3614642de8209041e06348278131025e009e2e2890d12ca02c4052827708262fd200dc59b002a0a7c068846f0a320ed4396875d0eb2)))) (q (q (ReplayFast.packedGroup 6 0x214065853f02332f8c2c08be4818b03140008c0904f22fb2062c04f018a0f34120810b0b023074088c2791801042e60f827918050316027800102fa031407ac091189a2f44621857b0c610316027817d018a03ae9c480eb179e30e46168c250af61952075c32f01d6585c12940eb92ae258496089070c6e1c245ec40c5848203c404280cb0a7e0462059d097239d021625388350b023292027c5bd018a013c38081872ae2077c3eb8582809f0314a6b81df0ce6146400696c701761b04ab88023085a0214c31837f0d620c343eb804f01660442042c08501ea0a6a062c0c5000a01c406f819529ae05942dc957101761464075813d0eea47fc94485bf0e162444380985f10720c3439687cf021632e2062d4d70a320034062812fb00a2f1c5e2865d177503765e385811789031628c800d01761b0406281d101ba094c61b40dd8afa003406e87372c2e56544b0865f182503162be85030b3603c40628ccd0132325a062c59b06e6160465380c50b9a3262055c0ab0ed104ae184890c81f312643968005048216541b887f10b7a225409580f90e4a60bc26b8474825706ec157828d18b1049e61a826f17fd006e05d95710b7205343f9947b0d265f54bce801a824b30941368c0a823f0cac9f5879703ee1f82033c14900cd005e17f801682232ebc1378baa816715f408f8c2518720a3497b8111185d013e11882330c5a082c02780b282230dcc14f81a12a1261ec088411f86e6166c1378bf7018a17345fa40f584d609bc5f440a99816318462a8c570a6e15e405482192779031e069806f085a01e406381192d0621b409f80f504d6302a07ac3a102920a3409080f51f6e5eb45f4411b85d2316208cc26b179904461559846821b095c5d740f5862203d2085cbc50cfe32ba03fcbab00fe2fe2084d35d18ae4e1c61240f5874203d2076c5030b7a0a3c092859b18d22ed463c8c3f18da0c8407681470fd6132442f886310c2229c475890f08d21702083d57d270d04162c08cc6820333442c08cce80bb032c6208c9b1932017464b40f7ad8e317a079cc2b186a137461c40f1986230e42c08c3680c7309c03180492d8e3092076cc6d176a056c6064063800a065407880ec805f0cc4031802f24c103c60788c2a81db001461c8c37118e30c2075c0b7001a2f4204fc5a1072e027a015c14b0055005e1c580168157399c05540e3800a324206fc6ef0005036e26a800281af0e0cb8140d1829e0a5a065c12f000503262f281be816f0a7c06840178296005a055c35905f102762cd8118813312ccb1b8f28811f1b040e1408d8b421adc29f84a480d70dc40d1806a803f167c00f4089894e34fa041cdf720f2385203bc473046d007e1cc801e80d70c44156404189660102033c28d2dce4d7202ad2c112ca12bcb9940419016171201fd8050b36342c4638d08806b5d34430890f0a7a0cf4115402da05e4aec024401ba8e21e0200ac785035d0026095847c800f129c06180968003001c14f80d10b7a03b414f80d1000e16f400085070315000600385bd031600041c2829f01a2082400383a91df200b4a8c81e3045e002499981d88013000414f80d1070a082477c83a9005a078c11780770016001c2de87c100121fcc06c82b30982122415a92130dca07aca7084010c06188c039929b2532479c9489269086a00fc31987bb03510026000829f01a23be41d48209005a078c0e8800b070a001c3d8802f00e605e4910915d05ce07cc00a4001816e001c14f80d10b7a00040048921006a006c23796210ac2405c0c44035816e00040048921025e001414f80d1032a1b8400385c300ca243448789190522076c96092c5107e02e401a8037049622e42e4962f061a1cb408d80bd0e8a5c84c0481052be203ac0cc4037828a31a201ac92100a5006e00d8005032a020cbf5401b800a01ac65d4009800200dc49080411e8a002464d844b19a1002605b8001006e24840208f450036019c29a800700aa05241948291053e03441d7812f000a355426c87eb074a55fc0b5885f12ae171403a80351002303c33c81ff0eea4fbc81990d3023e141408e896912de229426d846b00122ee203acc99183e40dc5e34067800e000401b892100823d1402a812f053e034423784d900ce032a02acbd717ca2f343038ba88083000401b8921053e03442378005000e0154020853500ea106407480d7060202246108c65013a57da044c0b70cf21a6cb4d849d18ad01d605c8be72dee2f4a020c00517ba324465e8cbb008231ba02ac001006e24840978005000e355403385c317ce32f44488c64806f00140038d55006e5fac02a8075010714dc64b83df199901d6003834680ab24840004037800a001c6aa80010b7a00dc02a812f0b86243c96280b9011e062a02ac03700020aec04c4037800a001c6aa8001124204bc2e1890d121e4b0496280b9019201549ae81091979000605b8005000e0a7c06884d50002065401b856303f20194c07806b0a5e323c60a82cf193901ae00281951922305c1678c9e80cb00140ca85c3121a243c96092c5017200f4064935d000a324465d833b182d00de0808037070e001405b829f01a200040ca84d523fe170c488883901065c0c1af806b209e3f3418686470e5a13cc16287750ca61f3c0ee8266806f001c05b8001053e00dc002819509aa47fc2e1890f258a) (q (ReplayFast.packedGroup 6 0x30486987750c6e21cc4b78503205e01d42bd82712fde31b48ff807b01fa316203ac00b019d01be31b886d258a133c0379079188501be005816880cf002c61d800b074218dc960890d00ce3cdc3848f1e80cf002c2bb800719510026004806300c2111c03380e280c30244615880f175d002600285a10292008412080db00c61fac1d2818100ce30ac617898d186e12cc3b6852f099204a4afc925d306a025c207890f29ee18bc34b86890efe018405f811d11a623a4149800880cf036c22383152fdd018e0058c9b088e30ea00ec00b17cd003e61d800b803a003c00585190019003e000800b18920a24007800b187d005e2bc8c408017005c007800b003a01bc46f854500ce366c28c80ff0af6166c28c800f01be171448c883f04e2018a037c06700db0a2421d406989660222033c00b003a237c00e85b9001e019c034962118e501a600783f480cf003c2a2859b003a366c032cc6909ba31da029c0050a8a166c0af8cff00823b2a027c86104c5011e676821f1d3500d65d68035182900fe5e180351959002e005801680530a24056400b803a366c00540238e5a0c7a009cc0d2c7a2ed2005c01300460dd4007800b03a2166c2c08c75003a08a428c827101e1008e009802318720824666800f18ee0da41448cc90e8a02f404f851917c9008e009800f18ee33341ca984d1162241c0e880852b69006e0a4859b0186001c04e846306260d0428788928027006c00e8023183a004c61b8ca5046a14646634013801e004a011c01b0af6005c2c087370482008c462938904fa302a011c01b2c2e2584483800f0e1231aa00ec00f1fa9006e0078052802f003cbff401384d231d2007c01b003a002c0078023002e11bc0094023815e004a00bc00f02fa008a009c37f029a0364104969f0fe655c43b0842e801f006c00e8209075a0004007801729ad003e009800f189a31245e88c43018606f434f8c408047006c007801d00260644005842d0b36060c2e2890f189a0dfc9778ce9050e335200ec013001e000460482811891003e00985bd009e16e40078d9b027a1f042608005032a05840f78046801f013c2dc829f0036004c1d687f3003a008c0be96c70d7a15a49c280bb032a1f04c0281fb0b8a0f9c4878861001e0dfc10497d5082254e403980a301ce05645d5400f809e05f4007401d809e05f403281d10b36006c1bf8013300a1f0405a801d121e21840148ccd06ea2564977803e8053160401480dc80cb013c009817d300a04bc0328067194a58ec60e4067a5ba1cdc4b09595120e306c95c8c1280cb307cb1d8ca6809f006c1d694d7009e01941048017802e1e52032c04f29ae413cafc8621033a090400d82390702052c14f8013075a16f43e084c10d7250ec161942d30aa02ac17d948500d901661408c1c809f535c1c0829f0036004c1d685bd00b2002c10e93e7009e1af497384c1027e01cc8fa914f01ca5e5c9b29539290a0574be5849f245a49e48f393f12535013e02c81d10b36004c027806506ea16041144065850e300a02cc0130b7a0164011806f02de1f0403284270af621e460983cf000e0e7460540658026006c011842d1992328c03b8709195a047c09540598026016403284b900ce16840b740678af621e42e2808718390196009842700b333245f08cc70af61684b0b8961120e0ada027c105199100a610f8c98801f601400993e7000a10b42cd85c5121e218414f80750076003c0148958803b60140e880b5121e007443092ef043e3c5200ecd170b023452007c013001d006e00d800d009d006e00e804f1b36006c00983391785013e00980218b7a4f9c26080d300f2473200dc29f003a0e0c00983ad00425364b6381ef0035008600e94d90b7204f40098021000a07443354021853e054c08983730afa140c8ff80b523d2243c07d88611fa2323a00ec01d00160084006829f0b720dfc00983ad009e0164b638569270a16e41064059801a09d4078404f8026049a010c01d0026002c216859b004203cc0484021803a002c216859b016e004c027802108e22f44028c4dd17ad00862bd8020809f004c13a8cc88043085c5f0401d803a05f40098021009e30d45d7890b180d013e00e800d004209d400080290026306c5e18147040e1fa400995952c7e1cdc42f8cc7054203da010c013084e332200ec04f00460004009816f00ce0084049820700d215ec1bc806500b20144621801d189101a6009810d02de019c01080690127306c1a18c1280d3041c1368ca280cf30d40e08c3880cb327c00e8cb680a300843f483a100ce049462f404f80a2004c2de818701d60144027824080a3000407a404f8f8203c408c853f0af60082009c04f02fa014401183050482004c1b197c3027e034c03c91b50126042409092c118ae11446314013809e0144011824107020eb418280c9000205f42de80a91f9a1b84b1095f52e06004c3ba878d0fb215842ab821100d21c4cb2e80cb00ca03bc29783d302363112054c04f00a20c14000817d01ea013c0be805100460c14063804f00a201661c092e680a3013c00080590516014419980d680a30004027817d00b20674145813f2bf21a5c037824101be413c5c5805101a601e48dc80b3239a46d420a870b0e1e1c0433e91d323a213cc30580a9237e048c9c04059809e00040be80c500b2002c12080f501e2) (ReplayFast.packedGroup 6 0x1c681800d0b3e170c48788610032004448689650016006c076838325ce06d403f9587242e068c01a401b80120ebc003820901a2010c0f381d3031e014c026808f123d006600381d1012900460038d03001a167c2e1890d12ca40bc0088bb3101e3152008c00d00225eec003803f050e01fc6004017800e535a008c0071a06167c2e1890f121a4c744b2806300ce0c64020827319ed00360108007800200440038c3f05062fb2003c00d00020044626857b003205f45e883a5000e310a008c019002e00440028241005a0e3200bc011002e12cc00580e9061631a200bc01b0af6003400c859f0b8a005c00ec0050859005e4868965003615ec00880170de60064004823b001640bc052817d17a60e9400380368037003463b8835001a00440be8be500120ea463180190b3e006c60f837105c224342e282790335006e00c839f001a07443c280cb30690046008805f0022006400d801d07024b9c0be8023094e2f6400e838125ce0064008801b02fa008c2538ca50032585c4ab92c101c23d5a011c57b0b3e171448792c52c2e30744e6808d17c5007600881ac80370044006810a802300241d78017001a00642cf82090072032c06f85c5121a243c99f92c500222f94b0b8bd52f862f8a00bc019002e006c01384e9005a0744014401b80361f040068cc90046306c4e280190b3e0074165401b8046005c00c859f0972006c2bd86b71816248c3628c1280370064006859f00460b2c0be801a8047005c00680190002074401184b90056313461e857b073e0542011c1d1002e00646398c5f2d36008a015c1d1001a006425c859f019617144868965205e318c26e8c54804f00041448c48803b15ec04680228037107c5f2401780da003406580190b3e4f9c2e2890f258a006c0e2801700ae31da00bc01b001a032c00c859f27ce171448792c5002e032c2cf93e70b8a243c96280d50079006e9f3800d019600640008009003630fc806801c80370024104800d019600642cf93e70b8a24341d7801b267e05f45f0805117c9006e0328c72802f05f405c400d8032006c0028241002e009c1c78595001200340e9805e801b0004004827d001a307200bc39900021c1400b8180804f01b400dc01b071e00642cf80010296002400580050482009c02180d7209e57e40be830d0d5e1aa40159629065614e43a480db09321714486890f12ca40bc05880f9187900ae00480d700860014000802f0e9e0b540d3835d04be02f40158bcd04f22f2a015c02b21a500be3b7871f006600ae3bc81110199009e000801b071e1654004800d035900760be8bd080370064000800927ce006c61f8c49188215e40be8bd1201a0a04604401b800a090400c80090036007464a8c730eda24345ff8965205e317c195842f004d007600d80050482006400e802b02fa002c052807918d100ae002824127ce0e3c2ca87f1003200040a5800900560ea4bdb961301b6413c0f2904f2f6e00241d4838f0b2a0064104842f057a403421c8073179603bc102402b97aa5a6c628401da7ce007400282410032167c0be8c6918d615e403a876c803b006cbdd8fd48037001412093e70032007400d8cc718e6043c011c17d17c10076002824127ce0064000800b005e05f400e969b021e318200ecbd717c60074c068bd28037001412093e7003605f463a802312a256d2011cbf118ea088c011904e8037001412093e70032006c04d810f00b1006e00483af000a090400c820900362f545eb8be3005615e4bbc81ce803700241d2810f00aa0f5464b4019801600645f388450016326c2bc800500b612cc2e28919107e00645f38001189e00240248c650512332c01c827d184100662d0800b0002313c0028c9b048215e425985c5121a4b049ae8c650036040400c80612f8631e200dc00b000a090464d85790b4212cc2e2890d25824d74632890f263a05942de818b0af2002cbdd8ccf003632a2008c399001208241c5814b075e00c4034925d0d821a1402e848903960734008894308221fba03cd3730ed901d6486890f12ca4c7412c40618d4e002c1418dc880bb08241d785e10d0a073408b81ab0461003635987fd03250026004800d0016018461d4009801205f40068184809f170c2e3857d02fd00360278009001a01742678bbb101e3232037cbc72e9a32c201fc03f198d019e763880f19f5018e67e880f1d910176004817d009e133c1388c6a80ab31a416c8c74809f002c096404b80161fe4002842d0b3615ec78380991a210106027974c8043008400580051792326c02d80408043002c2be85791a19003e0058bc8801300240078bce803b14dc5f1400f8012028400e8009a9ae0024010829d0042003a01bc3750fd616840a4890d121e259402a807d258a205c40a804b0ffe1e0c3bf86870e761772010c07900120084033805d0c6e0304960890d0d96018c86987750c6e21b49628447001603a463d8c9904e203f401b406780163f5402e97c3088e03a202ec0b70012111c005805c8013535c004962900ce01bc03a8079800a090203ac3a5186e0b64615406f801e019e22380e30012018c31b887312de111cb1494f5192d0026a6b800900ce01bc0b3827a80df00840048067029218dc267886d258a02dc037807903a2090403a857b04e25fbc29f8885096e3b3c0418ee51d060afc0818eae80f3))) (q (ReplayFast.packedGroup 5 0x1c5d8400b8016313c002c00d0b3e0044009800f000e00142168535002a00ac4078c7b002e19e400c80df00750066004801918d20dfcbe192ef2de2315200cc0df0d35005e407802b0196167c003800927ce325401d85c50512243c3618064802b0014216859f000e2f1c5dc8bb707be12cc3b684dd175a24345e189650cf240bc34d8bb32f862ed2008c013001e00540068005002210b200ac007025d004629b80108027008c00780132f6e005400b81d1000a109200bc52f0042007a00ac02300265edc007800704360052009c023001e001c00480130086001400697eb050a09e400d4013801a167c00981d1002e00149f39639182d005e0098007002b00145df4013801a003c0038537178a00464078c96801f004400b800f0b3e00542be85c3121a243c4b28861002600740168019001658fc058401d8b3e15f42e1890d12ca318cb1e902f03a2307a009c59f0afa170c487890d12ca001c005801d054e022c00980a503a1007663b8c63061e022a00ac00f0b3e004400a857b0b86243c43080190022005c00780150af6167c2e1890d12ca001c013400f8022008c00e800e802f00440038023002e15f4014859f0b86243c4308159005600b422181c88057203c64c40298022008c00b801d805200b4015801c805b00240e8837f0946403a014c00b19a1005e01180172f86001c0174017802e15ec007859f0b86243c9628909000e2f1200bc011002b001c5e34011802200342cf801700465edc00a857d0b8624344b2963d101e02040e8902f18a900562c88015077a001c0388028802b5edc2cf800703a21ddc00a804f121a259481789a718be1b146774017801a167c00880090046005c407963d005a010c608402d8b3e58f42be85c3121a4c744b297b70b221fc400385bd006208f425c8033182e1334b3681870b6e59a4609802d0ae500ce60e877925d2304a018c57d03a24f9c64b8c95039e1b1464640178046001c0048017008600be1428bac802f004401197b7001a167c2c887f1000e2f145e184b90b8e24344b2931d005e2efc2668017029a16dcb348573177600b605e8461005900be003877925d22eea016c6c5092900ae005859b2c7a3082014c59f0b86243c44a800717662ed45d6838310122eac396806a804f40bc5d9401f8016007a011c0072ffd003e003800e803f01046594011800e00146818011085a166c2e1890f10c2007c002842d000e01bc03b8bbd0043203c647401f800e002c08a8077009500460038d03001a00441b4801f0636001c17e801b901e2fd2008c00d000e340c2cf85c3121a25944878861003240bc00480110036011c02180448037) (q (ReplayFast.packedGroup 2 0x1c0068669000a3102006c005189a002c2cf8007000a003c011800d2f6e002c00381d10afa001405a8c411896243c0538861004a0602006c00b0b3e0014003800d188a001429781d1001f312431d8c08801b001c2be800b0b3e170c486931d12ca243c0028c49097218ec60481d1188209646214007800a) (ReplayFast.packedGroup 1 0x18001000e00240028299181100260028007001600243348c4080130014011800d0012010c626400d8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35825 : (runProg 6 (evenMask 217) (s35825,get4 s35825 0) p35825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3182 u64 64),Z6212,(R u1 Z3 1)⟩,⟨(R u24 Z1008 24),Z4187,(R (R Z7500 u64 64) u128 128),(R u24 Z1008 24)⟩,⟨Z1789,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z5457,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z139,Z3496,Z6516,Z139⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4369,(R (R Z7793 u64 64) u128 128),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1950,(R (R Z5015 u12 12) u76 76),Z1950,Z1950⟩,⟨(R Z2678 u84 84),(R Z5623 u102 102),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z491,Z3735,(R (R Z6700 u64 64) u128 128),Z491⟩,⟨Z1407,Z4566,Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5153,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2852,(R (R Z5795 u102 102) u103 103),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4058 u12 12) u76 76) u84 84),Z6966,(R u80 Z813 80)⟩,⟨(R u93 Z1529 93),Z4698,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),(R Z5338 u84 84),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3012,Z6032,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),Z6278,(R u65 Z28 65)⟩,⟨Z1120,Z4234,(R (R Z7566 u64 64) u128 128),Z1120⟩,⟨Z1824,(R (R Z4965 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z5515,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3585,Z6556,Z244⟩,⟨Z1316,Z4414,(R (R (R Z7829 u64 64) u108 108) u128 128),Z1316⟩,⟨(R u8 Z2034 8),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2749,Z5659,Z2749,Z2749⟩⟩,⟨⟨Z531,Z3771,Z6793,Z531⟩,⟨Z1431,(R Z4608 u102 102),Z1431,Z1431⟩,⟨Z2235,Z5221,Z2235,Z2235⟩,⟨(R u113 Z2927 113),(R Z5823 u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,(R (R Z4079 u12 12) u76 76),(R (R Z7015 u64 64) u128 128),Z883⟩,⟨(R u29 Z1567 29),Z4728,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R Z5372 u84 84),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3038,Z6080,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,Z6394,(R u1 Z45 1)⟩,⟨(R u24 Z1154 24),(R (R Z4278 u84 84) u102 102),Z7699,(R u24 Z1154 24)⟩,⟨Z1845,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z5549,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3641,Z6596,(R u8 Z308 8)⟩,⟨Z1346,Z4452,Z1346,Z1346⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5048 u12 12) u76 76),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2787,Z5715,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),Z3847,Z6839,(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R Z4635 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2259,(R Z5278 u102 102),Z2259,Z2259⟩,⟨Z2968,Z5860,Z2968,Z2968⟩⟩,⟨⟨Z941,(R (R Z4103 u12 12) u76 76),Z7120,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4916 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z5391 u84 84) u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3060,Z6126,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z6434,(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z4332,(R (R Z7732 u64 64) u128 128),(R Z1198 u88 88)⟩,⟨Z1871,(R (R Z4999 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2649,Z5577,Z2649,Z2649⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3684,(R Z6648 u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1376,Z4510,Z1376,Z1376⟩,⟨Z2151,Z5092,Z2151,Z2151⟩,⟨Z2822,(R (R Z5753 u102 102) u103 103),Z2822,Z2822⟩⟩,⟨⟨Z714,Z3878,Z6887,Z714⟩,⟨(R u93 Z1497 93),Z4663,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R Z5316 u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,Z5994,Z2989,Z2989⟩⟩,⟨⟨Z992,(R (R Z4120 u12 12) u76 76),Z7246,Z992⟩,⟨Z1733,(R (R Z4933 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u49 Z2502 49),(R Z5414 u84 84),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6166 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3207 u128 128),(R (R Z6232 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),Z4199,Z7519,(R u93 Z1070 93)⟩,⟨Z1811,(R (R Z4953 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2525 49),(R Z5465 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3505,(R (R Z6530 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4384,(R (R (R Z7802 u64 64) u108 108) u128 128),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1989,(R (R Z5019 u12 12) u76 76),Z1989,Z1989⟩,⟨(R u49 Z2693 49),Z5634,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z503,Z3741,(R (R Z6712 u64 64) u128 128),Z503⟩,⟨Z1411,Z4587,Z1411,Z1411⟩,⟨Z2198,(R Z5162 u102 102),Z2198,Z2198⟩,⟨Z2867,(R Z5802 u102 102),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4063 u12 12) u76 76),Z6992,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1533 93),Z4707,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),(R Z5348 u84 84),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3023,Z6046,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z6288,(R u65 Z32 65)⟩,⟨Z1138,Z4247,(R (R Z7604 u64 64) u128 128),Z1138⟩,⟨Z1828,(R (R Z4969 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z5526,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3613,(R (R Z6566 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1327,Z4420,(R (R Z7841 u64 64) u128 128),Z1327⟩,⟨(R u8 Z2040 8),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2762,Z5668,Z2762,Z2762⟩⟩,⟨⟨(R Z536 u12 12),Z3794,(R (R Z6805 u64 64) u128 128),(R Z536 u12 12)⟩,⟨Z1443,(R Z4614 u102 102),Z1443,Z1443⟩,⟨(R Z2239 u108 108),(R Z5226 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2939 113),(R Z5831 u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z907,(R (R (R Z4086 u12 12) u76 76) u102 102),(R (R Z7026 u64 64) u128 128),Z907⟩,⟨(R u93 Z1581 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2396 45),(R Z5378 u84 84),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3044,Z6088,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z6408,(R u65 Z65 65)⟩,⟨(R u24 Z1158 24),(R Z4292 u84 84),Z7707,(R u24 Z1158 24)⟩,⟨Z1851,(R (R Z4987 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z5553 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3647,(R Z6604 u108 108),Z340⟩,⟨Z1353,Z4467,Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R (R Z5052 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,(R Z5721 u102 102),Z2797,Z2797⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3855,Z6848,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z4642 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R Z5289 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,Z5956,Z2973,Z2973⟩⟩,⟨⟨Z962,(R (R Z4107 u12 12) u76 76),(R Z7145 u108 108),Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4920 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5396 u84 84) u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3067,Z6136,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z6444,(R u1 Z103 1)⟩,⟨(R u24 Z1203 24),(R Z4340 u103 103),(R (R Z7747 u64 64) u128 128),(R u24 Z1203 24)⟩,⟨Z1925,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1925,Z1925⟩,⟨Z2653,Z5592,Z2653,Z2653⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3708,(R (R (R Z6652 u64 64) u108 108) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨Z1383,(R Z4523 u103 103),Z1383,Z1383⟩,⟨Z2158,Z5123,Z2158,Z2158⟩,⟨Z2835,(R Z5767 u103 103),Z2835,Z2835⟩⟩,⟨⟨(R Z746 u16 16),Z3882,Z6893,(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),Z4668,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R Z5321 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R Z6004 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u24 Z996 24),Z4143,(R (R (R Z7277 u64 64) u108 108) u128 128),(R u24 Z996 24)⟩,⟨Z1752,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R Z5422 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6172,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),Z6252,(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z4211,(R (R Z7538 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1815,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R Z5477 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3547,Z6538,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R Z4392 u103 103),(R (R Z7807 u64 64) u128 128),(R u93 Z1281 93)⟩,⟨Z1998,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1998,Z1998⟩,⟨(R u113 Z2719 113),Z5640,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3760,(R (R Z6730 u64 64) u128 128),(R Z507 u76 76)⟩,⟨Z1415,(R Z4594 u102 102),Z1415,Z1415⟩,⟨Z2205,Z5177,Z2205,Z2205⟩,⟨(R Z2887 u128 128),(R Z5807 u102 102),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4067 u12 12) u76 76),Z6996,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z4715,Z1553,Z1553⟩,⟨(R u109 Z2361 109),(R Z5357 u84 84),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3029,Z6060,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z6362,(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),(R Z4254 u84 84),(R (R (R Z7617 u64 64) u108 108) u128 128),(R Z1143 u88 88)⟩,⟨Z1832,(R (R Z4973 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R Z5534 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3618,(R Z6576 u108 108),(R Z294 u72 72)⟩,⟨Z1335,(R Z4434 u102 102),(R (R Z7850 u64 64) u128 128),Z1335⟩,⟨Z2044,(R (R Z5040 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2773,Z5695,Z2773,Z2773⟩⟩,⟨⟨Z554,Z3813,Z6812,Z554⟩,⟨(R Z1462 u76 76),(R Z4619 u102 102),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2244,Z5233,Z2244,Z2244⟩,⟨Z2952,Z5841,Z2952,Z2952⟩⟩,⟨⟨Z928,(R (R (R Z4092 u12 12) u76 76) u103 103),Z7045,Z928⟩,⟨(R u93 Z1591 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z5382 u84 84) u102 102) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3048,(R (R Z6100 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,Z6416,(R u65 Z69 65)⟩,⟨Z1186,(R Z4308 u84 84),(R Z7712 u108 108),Z1186⟩,⟨Z1860,(R (R Z4991 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R Z5562 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3671,Z6620,(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,(R Z4483 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2116 109),(R (R Z5056 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2804,(R Z5729 u103 103),Z2804,Z2804⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3863,(R Z6863 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4648 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z5299,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z5966,Z2979,Z2979⟩⟩,⟨⟨Z982,(R (R Z4111 u12 12) u76 76),(R (R Z7162 u64 64) u128 128),Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4924 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5401 u84 84),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3077 u64 64),Z6146,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z6498,(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4356,(R (R Z7758 u64 64) u128 128),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1936,(R (R Z5007 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2662,Z5601,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z440 65),Z3716,Z6668,(R u65 Z440 65)⟩,⟨Z1393,Z4535,Z1393,Z1393⟩,⟨Z2179,Z5135,Z2179,Z2179⟩,⟨(R Z2839 u103 103),Z5776,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3886,Z6909,(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z4680,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R Z5326 u84 84),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,Z6014,Z2997,Z2997⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4155 u102 102),(R (R Z7352 u64 64) u128 128),(R u24 Z1000 24)⟩,⟨(R Z1760 u102 102),(R (R (R Z4941 u12 12) u76 76) u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2512 113),Z5430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6190,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z6260,(R u65 Z24 65)⟩,⟨(R u24 Z1107 24),(R Z4223 u103 103),(R (R Z7556 u64 64) u128 128),(R u24 Z1107 24)⟩,⟨Z1820,(R (R Z4961 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z5495,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z6548,(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z4403,(R (R Z7816 u64 64) u128 128),(R u93 Z1293 93)⟩,⟨Z2030,(R (R (R Z5027 u12 12) u76 76) u102 102),Z2030,Z2030⟩,⟨Z2736,Z5653,Z2736,Z2736⟩⟩,⟨⟨(R Z511 u76 76),Z3764,(R Z6741 u108 108),(R Z511 u76 76)⟩,⟨Z1422,(R Z4602 u102 102),Z1422,Z1422⟩,⟨Z2212,Z5192,Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z5814 u102 102),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4074 u12 12) u76 76),Z7004,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z4723,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R (R Z5365 u84 84) u103 103),Z2382,Z2382⟩,⟨Z3033,Z6070,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z6380,(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),(R Z4272 u84 84),Z7688,(R Z1147 u88 88)⟩,⟨Z1836,(R (R Z4977 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2586 49),Z5540,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3633,Z6584,(R Z298 u102 102)⟩,⟨Z1342,Z4443,Z1342,Z1342⟩,⟨(R u8 Z2050 8),(R (R Z5044 u12 12) u76 76),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2783 u102 102),(R Z5708 u102 102),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z558,Z3823,Z6831,Z558⟩,⟨(R u29 Z1468 29),(R Z4626 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2250,(R Z5249 u102 102),Z2250,Z2250⟩,⟨Z2962,Z5853,Z2962,Z2962⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4098 u12 12) u76 76),(R (R Z7094 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u93 Z1595 93),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),(R (R Z5386 u84 84) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3052,Z6108,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3424,Z6426,(R u1 Z89 1)⟩,⟨Z1193,Z4316,(R (R Z7726 u64 64) u128 128),Z1193⟩,⟨Z1867,(R (R Z4995 u12 12) u76 76),Z1867,Z1867⟩,⟨Z2626,Z5570,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z354 8),Z3677,(R Z6632 u108 108),(R u8 Z354 8)⟩,⟨Z1368,Z4491,Z1368,Z1368⟩,⟨Z2136,(R Z5081 u84 84),Z2136,Z2136⟩,⟨Z2815,Z5735,Z2815,Z2815⟩⟩,⟨⟨(R Z695 u16 16),Z3874,(R (R Z6880 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z4658,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z5311,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,Z5980,Z2985,Z2985⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4116 u12 12) u76 76),Z7204,(R Z986 u84 84)⟩,⟨Z1712,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2495 49),(R Z5408 u84 84),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3087,Z6154,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R Z6506 u108 108),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4364,(R (R Z7775 u64 64) u128 128),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1945,(R (R Z5011 u12 12) u76 76),Z1945,Z1945⟩,⟨Z2671,Z5607,Z2671,Z2671⟩⟩,⟨⟨Z459,Z3724,(R (R Z6686 u64 64) u128 128),Z459⟩,⟨Z1401,Z4547,Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R Z5140 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u24 Z2844 24),(R (R Z5791 u102 102) u103 103),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z767,(R (R Z4052 u12 12) u76 76),(R (R Z6958 u64 64) u128 128),Z767⟩,⟨(R u29 Z1509 29),Z4686,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R Z5332 u84 84) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3005,Z6024,Z3005,Z3005⟩⟩,⟨⟨Z1004,Z4175,(R (R Z7396 u64 64) u128 128),Z1004⟩,⟨Z1765,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z5443,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,Z6200,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3183,Z6216,(R u1 Z5 1)⟩,⟨Z1009,(R Z4192 u84 84),Z7512,Z1009⟩,⟨Z1799,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1799,Z1799⟩,⟨Z2522,Z5459,Z2522,Z2522⟩⟩,⟨⟨Z141,Z3498,Z6520,Z141⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4370,(R (R Z7795 u64 64) u128 128),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1983,(R (R Z5016 u12 12) u76 76),Z1983,Z1983⟩,⟨(R Z2679 u84 84),(R Z5625 u103 103),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z492,Z3737,Z6704,Z492⟩,⟨Z1408,Z4576,Z1408,Z1408⟩,⟨Z2189,(R Z5158 u102 102),Z2189,Z2189⟩,⟨(R u24 Z2853 24),(R Z5799 u102 102),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4059 u12 12) u76 76) u84 84),(R (R Z6970 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),Z4702,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),(R Z5339 u84 84),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3016,Z6034,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3261 u128 128),Z6280,(R u65 Z29 65)⟩,⟨Z1127,Z4240,Z7582,Z1127⟩,⟨Z1825,(R (R Z4966 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z5519,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3589,Z6560,Z247⟩,⟨Z1321,Z4415,(R Z7830 u108 108),Z1321⟩,⟨(R u8 Z2037 8),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2750,Z5661,Z2750,Z2750⟩⟩,⟨⟨Z532,Z3773,Z6795,Z532⟩,⟨(R Z1437 u12 12),(R Z4610 u102 102),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2236 u108 108),Z5222,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2928 113),(R Z5824 u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z894,(R (R Z4080 u12 12) u76 76),(R Z7016 u108 108),Z894⟩,⟨(R u29 Z1568 29),Z4730,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2393 45),(R (R Z5373 u84 84) u102 102),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3041,Z6082,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R (R Z6398 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u24 Z1155 24),(R (R Z4280 u84 84) u102 102),(R (R Z7704 u64 64) u128 128),(R u24 Z1155 24)⟩,⟨Z1847,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z5550,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3642,(R (R Z6598 u64 64) u128 128),(R u8 Z309 8)⟩,⟨Z1347,Z4456,Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5049 u12 12) u76 76),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2792,Z5716,Z2792,Z2792⟩⟩,⟨⟨(R Z563 u76 76),Z3848,(R Z6841 u108 108),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),(R Z4636 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2263,(R Z5285 u103 103),Z2263,Z2263⟩,⟨Z2969,Z5861,Z2969,Z2969⟩⟩,⟨⟨Z958,(R (R Z4104 u12 12) u76 76),(R (R Z7127 u64 64) u128 128),Z958⟩,⟨(R u80 Z1638 80),(R (R Z4917 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5392 u84 84) u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3061,Z6128,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z6436,(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),(R Z4334 u102 102),(R Z7734 u108 108),(R Z1199 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5000 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2650,Z5585,Z2650,Z2650⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3688,(R (R (R Z6649 u64 64) u108 108) u128 128),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1380,Z4513,Z1380,Z1380⟩,⟨Z2152,Z5096,Z2152,Z2152⟩,⟨Z2828,(R Z5757 u102 102),Z2828,Z2828⟩⟩,⟨⟨Z722,Z3879,Z6888,Z722⟩,⟨(R u93 Z1498 93),Z4664,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),(R Z5317 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,Z5996,Z2990,Z2990⟩⟩,⟨⟨Z993,Z4123,(R (R Z7247 u64 64) u128 128),Z993⟩,⟨Z1735,(R (R Z4934 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2505 49),(R Z5416 u84 84),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3102 u108 108),(R (R Z6167 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3208 u128 128),Z6238,(R u1 Z16 1)⟩,⟨(R u93 Z1076 93),Z4200,(R (R Z7521 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),(R (R Z4954 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),Z5469,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3506,(R (R Z6532 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1223 24),(R Z4386 u102 102),Z7803,(R u24 Z1223 24)⟩,⟨Z1993,(R (R Z5020 u12 12) u76 76),Z1993,Z1993⟩,⟨(R u113 Z2708 113),Z5635,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z504,Z3756,Z6713,Z504⟩,⟨Z1412,Z4588,Z1412,Z1412⟩,⟨Z2199,(R Z5163 u102 102),Z2199,Z2199⟩,⟨Z2869,(R Z5804 u102 102),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4064 u12 12) u76 76),Z6993,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),Z4708,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),(R Z5350 u84 84),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3025,Z6050,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,(R (R Z6292 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1139,Z4248,(R Z7605 u108 108),Z1139⟩,⟨Z1829,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z5531,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3614,(R (R Z6567 u64 64) u128 128),Z267⟩,⟨Z1328,Z4423,(R (R Z7842 u64 64) u128 128),Z1328⟩,⟨Z2041,(R (R Z5036 u12 12) u76 76),Z2041,Z2041⟩,⟨Z2764,(R (R Z5672 u102 102) u103 103),Z2764,Z2764⟩⟩,⟨⟨Z538,Z3797,Z6807,Z538⟩,⟨Z1446,(R Z4615 u102 102),Z1446,Z1446⟩,⟨(R Z2240 u108 108),Z5229,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2942,(R Z5834 u103 103),Z2942,Z2942⟩⟩,⟨⟨Z908,(R (R (R Z4087 u12 12) u76 76) u102 102),(R (R Z7030 u64 64) u128 128),Z908⟩,⟨(R u93 Z1582 93),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R Z5379 u84 84),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3045,Z6092,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z6410,(R u65 Z66 65)⟩,⟨Z1161,(R Z4300 u84 84),Z7708,Z1161⟩,⟨Z1854,(R (R Z4988 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R Z5555 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3649,Z6608,Z343⟩,⟨Z1354,Z4474,Z1354,Z1354⟩,⟨Z2107,(R (R Z5053 u12 12) u76 76),Z2107,Z2107⟩,⟨Z2801,(R Z5722 u102 102),Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3856,(R (R Z6855 u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z4643 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R Z5290 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2975,Z5958,Z2975,Z2975⟩⟩,⟨⟨Z979,(R (R Z4108 u12 12) u76 76),Z7148,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2470 80),(R Z5397 u84 84),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3068,Z6138,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R (R Z6448 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4342,(R Z7748 u108 108),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1927,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1927,Z1927⟩,⟨Z2654,Z5598,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z408 1),Z3710,Z6656,(R u1 Z408 1)⟩,⟨Z1388,Z4527,Z1388,Z1388⟩,⟨Z2159,Z5125,Z2159,Z2159⟩,⟨(R Z2836 u103 103),Z5768,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3883,(R Z6894 u108 108),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z4671,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R Z5323 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6006,Z2994,Z2994⟩⟩,⟨⟨Z997,Z4147,(R (R Z7291 u64 64) u128 128),Z997⟩,⟨Z1753,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R Z5423 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6178,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u64 64),Z6254,(R u65 Z21 65)⟩,⟨Z1091,Z4215,(R (R Z7545 u64 64) u128 128),Z1091⟩,⟨(R Z1817 u103 103),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R Z5480 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3555,(R Z6542 u108 108),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z4396,Z7808,(R u93 Z1286 93)⟩,⟨Z1999,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1999,Z1999⟩,⟨(R u113 Z2720 113),Z5642,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3761,Z6734,(R Z508 u76 76)⟩,⟨Z1417,(R Z4595 u102 102),Z1417,Z1417⟩,⟨Z2209,Z5186,Z2209,Z2209⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z5810 u102 102),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4068 u12 12) u76 76),(R (R Z7000 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z4716,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),(R Z5358 u84 84),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3030,Z6062,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,Z6366,(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R Z4258 u84 84),(R (R Z7622 u64 64) u128 128),(R Z1144 u88 88)⟩,⟨Z1833,(R (R Z4974 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z5535,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3619,Z6578,(R (R Z295 u72 72) u102 102)⟩,⟨Z1336,(R Z4435 u102 102),(R (R Z7852 u64 64) u128 128),Z1336⟩,⟨(R u8 Z2045 8),(R (R Z5041 u12 12) u76 76),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2775,Z5697,Z2775,Z2775⟩⟩,⟨⟨Z555,Z3816,(R (R Z6817 u64 64) u128 128),Z555⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z4620 u102 102),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2245,Z5234,Z2245,Z2245⟩,⟨Z2953,Z5842,Z2953,Z2953⟩⟩,⟨⟨Z929,(R (R Z4094 u12 12) u76 76),Z7057,Z929⟩,⟨(R u93 Z1592 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R (R Z5383 u84 84) u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3049,Z6102,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z6418,(R u65 Z70 65)⟩,⟨Z1187,(R Z4310 u84 84),(R Z7715 u108 108),Z1187⟩,⟨Z1863,(R (R Z4992 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R Z5563 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3672,(R (R Z6626 u64 64) u128 128),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,(R Z4484 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5073 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,(R Z5730 u103 103),Z2805,Z2805⟩⟩,⟨⟨Z671,Z3866,(R (R (R Z6868 u64 64) u108 108) u128 128),Z671⟩,⟨(R u93 Z1490 93),Z4651,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5301,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,Z5968,Z2982,Z2982⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4112 u12 12) u76 76),(R (R Z7169 u64 64) u128 128),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4925 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),(R Z5402 u84 84),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3078 u64 64),Z6148,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z6500,(R u65 Z118 65)⟩,⟨(R u24 Z1210 24),Z4358,(R (R Z7762 u64 64) u128 128),(R u24 Z1210 24)⟩,⟨Z1937,(R (R Z5008 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2665,Z5604,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z446 65),Z3718,(R (R Z6672 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1394,Z4538,Z1394,Z1394⟩,⟨Z2180,Z5137,Z2180,Z2180⟩,⟨Z2840,Z5785,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z3899 u12 12) u76 76),Z6946,(R u80 Z756 80)⟩,⟨(R u29 Z1506 29),Z4682,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),(R Z5328 u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,Z6016,Z2998,Z2998⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4156 u102 102),(R (R Z7361 u64 64) u128 128),(R u24 Z1001 24)⟩,⟨(R Z1761 u102 102),(R (R (R Z4942 u12 12) u76 76) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2513 113),Z5432,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6192,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3254,(R Z6268 u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1108 24),(R Z4224 u103 103),(R (R Z7560 u64 64) u128 128),(R u24 Z1108 24)⟩,⟨Z1821,(R (R Z4962 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z5499,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z6550,(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z4406,(R (R Z7817 u64 64) u128 128),(R u93 Z1299 93)⟩,⟨Z2031,(R (R (R Z5028 u12 12) u76 76) u102 102),Z2031,Z2031⟩,⟨Z2742,(R Z5654 u102 102),Z2742,Z2742⟩⟩,⟨⟨Z512,Z3765,Z6742,Z512⟩,⟨Z1424,(R Z4603 u102 102),Z1424,Z1424⟩,⟨Z2229,(R Z5193 u84 84),Z2229,Z2229⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z5819 u103 103),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4075 u12 12) u76 76),(R (R Z7008 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z4724,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R Z5368 u84 84),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3034,(R Z6074 u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,Z6382,(R u1 Z42 1)⟩,⟨Z1148,(R Z4274 u84 84),(R Z7690 u108 108),Z1148⟩,⟨Z1837,(R (R Z4978 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2587 49),Z5541,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3635,Z6586,(R (R Z299 u72 72) u102 102)⟩,⟨Z1343,Z4446,Z1343,Z1343⟩,⟨Z2073,(R (R Z5045 u12 12) u76 76),Z2073,Z2073⟩,⟨(R Z2784 u102 102),(R Z5709 u103 103),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z559 u76 76),Z3824,(R Z6832 u108 108),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),(R Z4627 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,Z5255,Z2253,Z2253⟩,⟨Z2964,Z5854,Z2964,Z2964⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4099 u12 12) u76 76),Z7096,(R Z933 u84 84)⟩,⟨Z1604,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1604,Z1604⟩,⟨(R Z2433 u103 103),(R (R Z5387 u84 84) u102 102),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3054,Z6114,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,Z6428,(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),Z4322,(R (R Z7729 u64 64) u128 128),(R Z1195 u88 88)⟩,⟨(R Z1868 u108 108),(R (R Z4996 u12 12) u76 76),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z5572,Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3679,(R Z6636 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1369,Z4494,Z1369,Z1369⟩,⟨Z2145,(R Z5082 u84 84),Z2145,Z2145⟩,⟨Z2817,Z5736,Z2817,Z2817⟩⟩,⟨⟨Z696,Z3875,(R (R Z6882 u64 64) u128 128),Z696⟩,⟨(R u93 Z1494 93),Z4659,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z5312,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z5988,Z2986,Z2986⟩⟩,⟨⟨Z988,(R (R Z4117 u12 12) u76 76),Z7210,Z988⟩,⟨Z1723,(R (R Z4930 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2496 49),(R Z5409 u84 84),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3093,Z6156,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R Z6508 u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z1214 24),Z4366,(R Z7776 u108 108),(R u24 Z1214 24)⟩,⟨Z1946,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1946,Z1946⟩,⟨Z2675,Z5613,Z2675,Z2675⟩⟩,⟨⟨Z478,Z3726,(R (R Z6688 u64 64) u128 128),Z478⟩,⟨Z1402,(R Z4556 u102 102),Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z5141,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2846,(R (R Z5792 u102 102) u103 103),Z2846,Z2846⟩⟩,⟨⟨Z776,(R (R Z4054 u12 12) u76 76),Z6961,Z776⟩,⟨(R u29 Z1510 29),Z4687,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),(R Z5335 u84 84),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R (R Z6026 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z1005,Z4176,Z7490,Z1005⟩,⟨Z1770,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z5453,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),(R Z6206 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3205 u128 128),Z6220,(R u1 Z6 1)⟩,⟨Z1042,Z4194,(R Z7515 u108 108),Z1042⟩,⟨Z1800,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z5460,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3500,Z6524,(R u8 Z160 8)⟩,⟨(R u24 Z1219 24),Z4378,(R Z7797 u108 108),(R u24 Z1219 24)⟩,⟨Z1984,(R (R Z5017 u12 12) u76 76),Z1984,Z1984⟩,⟨(R Z2680 u84 84),(R Z5628 u103 103),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z495,Z3738,(R (R Z6708 u64 64) u128 128),Z495⟩,⟨Z1409,Z4583,Z1409,Z1409⟩,⟨Z2193,(R Z5159 u102 102),Z2193,Z2193⟩,⟨(R u24 Z2856 24),(R Z5800 u102 102),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4060 u12 12) u76 76) u84 84),Z6984,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z4703,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z5342 u84 84),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,Z6036,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3263,Z6282,(R u65 Z30 65)⟩,⟨Z1128,Z4243,(R (R Z7587 u64 64) u128 128),Z1128⟩,⟨Z1826,(R (R Z4967 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z5521,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3591,Z6564,(R u8 Z261 8)⟩,⟨Z1322,Z4416,(R (R (R Z7831 u64 64) u108 108) u128 128),Z1322⟩,⟨Z2038,(R (R (R Z5033 u12 12) u76 76) u103 103),Z2038,Z2038⟩,⟨Z2754,Z5662,Z2754,Z2754⟩⟩,⟨⟨(R Z533 u12 12),Z3774,(R Z6799 u108 108),(R Z533 u12 12)⟩,⟨(R Z1439 u12 12),(R Z4611 u102 102),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2237 u108 108),Z5223,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2933 113),(R Z5827 u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z905,(R (R Z4083 u12 12) u76 76),(R Z7017 u108 108),Z905⟩,⟨(R u29 Z1569 29),Z4731,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),(R Z5375 u84 84),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,Z6084,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R (R Z6400 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 Z1156 24),(R (R Z4282 u84 84) u103 103),(R Z7705 u108 108),(R u24 Z1156 24)⟩,⟨Z1848,(R (R Z4984 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2602 113),(R (R Z5551 u102 102) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3644,(R (R Z6599 u64 64) u128 128),(R u8 Z310 8)⟩,⟨Z1348,Z4458,Z1348,Z1348⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5050 u12 12) u76 76),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2795,(R (R Z5717 u102 102) u103 103),Z2795,Z2795⟩⟩,⟨⟨Z618,Z3849,Z6842,Z618⟩,⟨(R u29 Z1483 29),(R Z4639 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2266 u12 12),(R Z5286 u103 103),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2970,Z5883,Z2970,Z2970⟩⟩,⟨⟨Z959,(R (R Z4105 u12 12) u76 76),Z7129,Z959⟩,⟨(R u80 Z1644 80),(R (R Z4918 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5393 u84 84) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3062,Z6130,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z6440,(R u1 Z101 1)⟩,⟨Z1200,(R Z4336 u102 102),Z7735,Z1200⟩,⟨(R u109 Z1917 109),(R (R Z5001 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2651,Z5587,Z2651,Z2651⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3704,(R (R (R Z6650 u64 64) u108 108) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1381,Z4515,Z1381,Z1381⟩,⟨Z2156,Z5100,Z2156,Z2156⟩,⟨Z2831,(R Z5761 u103 103),Z2831,Z2831⟩⟩,⟨⟨Z724,Z3880,Z6891,Z724⟩,⟨(R u93 Z1499 93),Z4666,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),(R (R Z5319 u84 84) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,Z5998,Z2991,Z2991⟩⟩,⟨⟨(R u24 Z994 24),Z4124,(R Z7250 u108 108),(R u24 Z994 24)⟩,⟨Z1736,(R (R Z4935 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R Z5417 u84 84),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6168 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3209,Z6242,(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z4204,(R Z7524 u108 108),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),(R (R Z4955 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z5473 u102 102) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3531,Z6534,(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),(R Z4388 u102 102),Z7804,(R u29 Z1255 29)⟩,⟨Z1994,(R (R (R (R Z5021 u12 12) u76 76) u102 102) u103 103),Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z5636,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z505,Z3758,Z6723,Z505⟩,⟨Z1413,(R (R Z4591 u102 102) u103 103),Z1413,Z1413⟩,⟨Z2203,(R Z5164 u102 102),Z2203,Z2203⟩,⟨Z2872,(R Z5805 u102 102),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4065 u12 12) u76 76),(R Z6994 u108 108),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z4712,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R Z5353 u84 84),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,Z6052,Z3026,Z3026⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z6350,Z35⟩,⟨Z1140,Z4251,(R (R Z7611 u64 64) u128 128),Z1140⟩,⟨Z1830,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1830,Z1830⟩,⟨Z2574,Z5532,Z2574,Z2574⟩⟩,⟨⟨Z281,Z3615,(R (R Z6568 u64 64) u128 128),Z281⟩,⟨Z1329,Z4427,(R (R Z7847 u64 64) u128 128),Z1329⟩,⟨Z2042,(R (R Z5038 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2769,(R Z5674 u102 102),Z2769,Z2769⟩⟩,⟨⟨Z550,Z3799,Z6810,Z550⟩,⟨Z1452,(R Z4616 u102 102),Z1452,Z1452⟩,⟨Z2241,Z5231,Z2241,Z2241⟩,⟨Z2946,Z5838,Z2946,Z2946⟩⟩,⟨⟨Z926,(R (R (R Z4088 u12 12) u76 76) u102 102),(R (R Z7035 u64 64) u128 128),Z926⟩,⟨(R u93 Z1583 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),(R Z5380 u84 84),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3046,Z6096,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z6412,(R u65 Z67 65)⟩,⟨Z1167,(R Z4304 u84 84),Z7710,Z1167⟩,⟨Z1856,(R (R Z4989 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z5559 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3651,Z6614,(R Z347 u72 72)⟩,⟨Z1355,(R Z4478 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2110 109),(R (R Z5054 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,(R Z5724 u102 102),Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3860,(R Z6856 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z4644 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R Z5291 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,Z5960,Z2976,Z2976⟩⟩,⟨⟨Z980,(R (R Z4109 u12 12) u76 76),(R (R Z7151 u64 64) u128 128),Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4922 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),(R Z5399 u84 84),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3072,(R Z6142 u108 108),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z6494,(R u65 Z115 65)⟩,⟨(R u24 Z1205 24),Z4346,(R Z7751 u108 108),(R u24 Z1205 24)⟩,⟨Z1931,(R (R Z5005 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2659,(R Z5599 u102 102),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z421 1),Z3712,Z6660,(R u1 Z421 1)⟩,⟨Z1390,Z4528,Z1390,Z1390⟩,⟨Z2170,Z5127,Z2170,Z2170⟩,⟨(R Z2837 u103 103),Z5770,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3884,Z6896,(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z4675,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R Z5324 u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,Z6008,Z2995,Z2995⟩⟩,⟨⟨Z998,Z4148,(R (R Z7319 u64 64) u128 128),Z998⟩,⟨Z1754,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z5425,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6182,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),Z6256,(R u65 Z22 65)⟩,⟨Z1095,Z4216,(R Z7546 u108 108),Z1095⟩,⟨Z1818,(R (R Z4959 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R Z5481 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,(R Z6544 u108 108),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z4399,(R (R Z7811 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨Z2001,(R (R (R Z5025 u12 12) u76 76) u102 102),Z2001,Z2001⟩,⟨Z2731,Z5643,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u76 76),Z3762,Z6735,(R Z509 u76 76)⟩,⟨Z1418,(R Z4596 u102 102),Z1418,Z1418⟩,⟨Z2210,Z5187,Z2210,Z2210⟩,⟨(R Z2889 u88 88),(R Z5812 u102 102),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4070 u12 12) u76 76),(R Z7002 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z4719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),(R Z5360 u84 84),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3031,Z6064,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R Z6374 u108 108),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),(R Z4260 u84 84),(R (R Z7626 u64 64) u128 128),(R Z1145 u88 88)⟩,⟨Z1834,(R (R Z4975 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z5537,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3620,Z6580,(R (R Z296 u72 72) u102 102)⟩,⟨Z1337,(R Z4440 u103 103),Z1337,Z1337⟩,⟨(R u8 Z2046 8),(R (R Z5042 u12 12) u76 76),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2778,Z5702,Z2778,Z2778⟩⟩,⟨⟨Z556,Z3820,Z6829,Z556⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z4623 u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2247,(R Z5239 u103 103),Z2247,Z2247⟩,⟨Z2958,Z5851,Z2958,Z2958⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4095 u12 12) u76 76),(R (R Z7067 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),(R (R Z5384 u84 84) u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,Z6106,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z6422 u108 108),(R u65 Z71 65)⟩,⟨Z1190,(R Z4312 u84 84),(R Z7716 u108 108),Z1190⟩,⟨(R Z1865 u108 108),(R (R (R Z4993 u12 12) u76 76) u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),(R Z5564 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3674,(R (R Z6628 u64 64) u128 128),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,Z4487,Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z5075 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,(R Z5731 u103 103),Z2807,Z2807⟩⟩,⟨⟨(R Z693 u16 16),Z3868,(R (R Z6873 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),Z4655,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z5302,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,Z5974,Z2983,Z2983⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4114 u12 12) u76 76),(R (R Z7171 u64 64) u128 128),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4926 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5404 u84 84),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3080,Z6150,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z6502,(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4360,(R (R Z7767 u64 64) u128 128),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1940,(R (R Z5009 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2666,Z5605,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z452 65),Z3719,Z6676,(R u65 Z452 65)⟩,⟨Z1395,Z4539,Z1395,Z1395⟩,⟨Z2182,Z5138,Z2182,Z2182⟩,⟨Z2841,(R (R Z5789 u102 102) u103 103),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4050 u12 12) u76 76),Z6948,(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),Z4683,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z5329 u84 84),Z2329,Z2329⟩,⟨Z2999,Z6020,Z2999,Z2999⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4159 u103 103),(R (R Z7376 u64 64) u128 128),(R u24 Z1002 24)⟩,⟨Z1762,(R (R (R (R Z4943 u12 12) u76 76) u84 84) u102 102),Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z5433,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6194,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3258 u128 128),Z6270,(R u65 Z26 65)⟩,⟨(R u24 Z1111 24),Z4228,(R (R Z7563 u64 64) u128 128),(R u24 Z1111 24)⟩,⟨Z1822,(R (R Z4963 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z5510,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,Z6552,(R u65 Z232 65)⟩,⟨Z1304,Z4408,(R (R (R Z7822 u64 64) u108 108) u128 128),Z1304⟩,⟨Z2032,(R (R (R Z5029 u12 12) u76 76) u103 103),Z2032,Z2032⟩,⟨Z2743,(R Z5655 u103 103),Z2743,Z2743⟩⟩,⟨⟨Z525,Z3767,(R (R Z6747 u64 64) u128 128),Z525⟩,⟨Z1426,(R Z4604 u102 102),Z1426,Z1426⟩,⟨Z2231,Z5208,Z2231,Z2231⟩,⟨(R u49 Z2895 49),(R Z5821 u103 103),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4076 u12 12) u76 76),(R Z7009 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z4726,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R Z5369 u84 84),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3035,(R Z6076 u108 108),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,Z6384,(R u1 Z43 1)⟩,⟨(R u24 Z1149 24),(R Z4276 u84 84),Z7691,(R u24 Z1149 24)⟩,⟨Z1838,(R (R Z4979 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z5543 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3637,Z6588,Z300⟩,⟨Z1344,Z4447,Z1344,Z1344⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5046 u12 12) u76 76),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R Z2785 u102 102),Z5710,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z560 u76 76),Z3830,Z6833,(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R Z4628 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2254,Z5256,Z2254,Z2254⟩,⟨Z2965,Z5855,Z2965,Z2965⟩⟩,⟨⟨Z934,(R (R Z4100 u12 12) u76 76),Z7101,Z934⟩,⟨Z1606,(R (R Z4914 u12 12) u76 76),Z1606,Z1606⟩,⟨Z2435,(R (R Z5388 u84 84) u102 102),Z2435,Z2435⟩,⟨Z3055,Z6118,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3428,Z6430,(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),Z4326,Z7730,(R Z1196 u88 88)⟩,⟨(R Z1869 u108 108),(R (R Z4997 u12 12) u76 76),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2645,Z5573,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z357 8),Z3680,(R Z6640 u108 108),(R u8 Z357 8)⟩,⟨Z1370,Z4500,Z1370,Z1370⟩,⟨Z2146,(R Z5083 u84 84),Z2146,Z2146⟩,⟨Z2818,Z5743,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z708 80),Z3876,(R (R Z6883 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z4660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z5313 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,Z5990,Z2987,Z2987⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4118 u12 12) u76 76),Z7216,(R u24 Z990 24)⟩,⟨Z1729,(R (R Z4931 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u49 Z2497 49),(R Z5411 u84 84),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6160,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,Z6510,(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4367,(R (R (R Z7781 u64 64) u108 108) u128 128),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1947,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1947,Z1947⟩,⟨(R Z2676 u84 84),Z5614,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z480 u12 12),Z3729,Z6692,(R Z480 u12 12)⟩,⟨Z1404,(R Z4559 u103 103),Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z5144,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u24 Z2847 24),(R (R Z5793 u102 102) u103 103),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4055 u12 12) u76 76),Z6962,(R u80 Z806 80)⟩,⟨(R u93 Z1527 93),Z4688,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),(R Z5336 u84 84),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3009,(R (R Z6028 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u24 Z1006 24),Z4183,(R Z7494 u108 108),(R u24 Z1006 24)⟩,⟨Z1786,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2518 113),Z5454,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R Z6208 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3206 u128 128),Z6224,(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),Z4196,Z7516,(R u29 Z1044 29)⟩,⟨Z1801,(R (R Z4952 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u49 Z2524 49),(R Z5464 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3503,Z6528,(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4379,(R Z7801 u108 108),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1987,(R (R Z5018 u12 12) u76 76),Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R Z5630 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z3739,(R (R Z6710 u64 64) u128 128),Z502⟩,⟨Z1410,Z4584,Z1410,Z1410⟩,⟨Z2197,(R Z5160 u102 102),Z2197,Z2197⟩,⟨(R u24 Z2859 24),(R Z5801 u102 102),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4062 u12 12) u76 76),(R (R Z6991 u64 64) u128 128),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z4706,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R Z5345 u84 84),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3021,Z6038,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z6284,(R u65 Z31 65)⟩,⟨Z1131,Z4244,(R (R Z7596 u64 64) u128 128),Z1131⟩,⟨Z1827,(R (R Z4968 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R Z5524 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3595,(R (R Z6565 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1323,Z4418,(R (R (R Z7832 u64 64) u108 108) u128 128),Z1323⟩,⟨(R u8 Z2039 8),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2757,Z5666,Z2757,Z2757⟩⟩,⟨⟨(R Z534 u12 12),Z3793,Z6800,(R Z534 u12 12)⟩,⟨Z1440,(R Z4612 u102 102),Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z5225,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),(R Z5828 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z906,(R (R Z4084 u12 12) u76 76),(R (R (R Z7021 u64 64) u108 108) u128 128),Z906⟩,⟨(R u93 Z1580 93),Z4732,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R Z5376 u84 84),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3043,Z6086,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z6406,(R u65 Z64 65)⟩,⟨(R u24 Z1157 24),(R Z4288 u84 84),Z7706,(R u24 Z1157 24)⟩,⟨Z1850,(R (R Z4986 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z5552 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3645,(R (R Z6600 u64 64) u128 128),Z320⟩,⟨Z1349,Z4466,Z1349,Z1349⟩,⟨Z2083,(R (R Z5051 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2796,(R Z5718 u102 102),Z2796,Z2796⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3854,(R (R Z6847 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R Z4640 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2268 u12 12),(R Z5288 u103 103),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2972,Z5954,Z2972,Z2972⟩⟩,⟨⟨Z960,(R (R Z4106 u12 12) u76 76),(R (R Z7136 u64 64) u128 128),Z960⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4919 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5394 u84 84) u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3066,Z6134,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z6442,(R u1 Z102 1)⟩,⟨(R u24 Z1202 24),(R Z4338 u103 103),(R (R Z7740 u64 64) u128 128),(R u24 Z1202 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5002 u12 12) u76 76),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2652,Z5588,Z2652,Z2652⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3707,(R (R (R Z6651 u64 64) u108 108) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1382,(R Z4519 u102 102),Z1382,Z1382⟩,⟨Z2157,Z5109,Z2157,Z2157⟩,⟨(R Z2834 u103 103),(R Z5764 u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),Z3881,Z6892,(R Z745 u16 16)⟩,⟨Z1500,Z4667,Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R Z5320 u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,(R Z6002 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z995 24),Z4132,(R (R Z7271 u64 64) u128 128),(R u24 Z995 24)⟩,⟨Z1737,(R (R Z4936 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z5420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6170,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,Z6250,(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z4206,(R (R Z7530 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),(R (R Z4956 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),(R Z5475 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3536,Z6536,(R (R Z191 u76 76) u84 84)⟩,⟨Z1278,(R Z4391 u103 103),Z7806,Z1278⟩,⟨Z1996,(R (R (R Z5022 u12 12) u76 76) u102 102),Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z5638,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3759,(R Z6724 u108 108),(R Z506 u76 76)⟩,⟨Z1414,(R (R Z4592 u102 102) u103 103),Z1414,Z1414⟩,⟨Z2204,(R Z5168 u103 103),Z2204,Z2204⟩,⟨Z2878,(R Z5806 u102 102),Z2878,Z2878⟩⟩,⟨⟨Z830,(R (R Z4066 u12 12) u76 76),Z6995,Z830⟩,⟨(R u93 Z1536 93),Z4714,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),(R (R Z5355 u84 84) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3028,Z6058,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z6358,(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),Z4252,(R Z7612 u108 108),(R Z1142 u88 88)⟩,⟨Z1831,(R (R Z4972 u12 12) u76 76),Z1831,Z1831⟩,⟨Z2575,(R Z5533 u102 102),Z2575,Z2575⟩⟩,⟨⟨Z290,Z3616,(R Z6574 u108 108),Z290⟩,⟨Z1330,Z4430,(R (R Z7848 u64 64) u128 128),Z1330⟩,⟨(R u8 Z2043 8),(R (R Z5039 u12 12) u76 76),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2771,(R Z5680 u103 103),Z2771,Z2771⟩⟩,⟨⟨Z551,Z3800,(R Z6811 u108 108),Z551⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4618 u102 102),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2243,Z5232,Z2243,Z2243⟩,⟨Z2947,Z5840,Z2947,Z2947⟩⟩,⟨⟨Z927,(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z7036 u64 64) u128 128),Z927⟩,⟨(R u93 Z1590 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z5381 u84 84),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3047,(R (R Z6098 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,Z6414,(R u65 Z68 65)⟩,⟨Z1174,(R Z4306 u84 84),(R (R Z7711 u64 64) u128 128),Z1174⟩,⟨Z1857,(R (R Z4990 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R Z5560 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3654,Z6616,(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,(R Z4479 u102 102),Z1356,Z1356⟩,⟨(R u109 Z2115 109),(R (R Z5055 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2803,(R Z5725 u103 103),Z2803,Z2803⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3861,(R (R Z6862 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z4647 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z5298,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z5964,Z2978,Z2978⟩⟩,⟨⟨Z981,(R (R Z4110 u12 12) u76 76),(R (R (R Z7157 u64 64) u108 108) u128 128),Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4923 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5400 u84 84),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3075 u64 64),(R Z6144 u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z6496,(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4354,(R (R (R Z7753 u64 64) u108 108) u128 128),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1934,(R (R Z5006 u12 12) u76 76),Z1934,Z1934⟩,⟨Z2660,(R Z5600 u103 103),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3715,Z6664,(R u65 Z434 65)⟩,⟨Z1391,Z4531,Z1391,Z1391⟩,⟨Z2171,(R Z5130 u103 103),Z2171,Z2171⟩,⟨(R Z2838 u103 103),Z5775,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z750,Z3885,(R (R Z6900 u64 64) u128 128),Z750⟩,⟨(R u29 Z1504 29),Z4679,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R Z5325 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,Z6012,Z2996,Z2996⟩⟩,⟨⟨Z999,Z4152,Z7321,Z999⟩,⟨(R Z1759 u102 102),(R (R (R Z4940 u12 12) u76 76) u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2511 113),Z5427,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6184,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),Z6258,(R u65 Z23 65)⟩,⟨(R u24 Z1099 24),(R Z4220 u102 102),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u24 Z1099 24)⟩,⟨Z1819,(R (R Z4960 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z5490,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,Z6546,(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z4402,(R (R Z7814 u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z2003,(R (R (R Z5026 u12 12) u76 76) u102 102),Z2003,Z2003⟩,⟨Z2734,Z5652,Z2734,Z2734⟩⟩,⟨⟨Z510,Z3763,Z6740,Z510⟩,⟨Z1420,(R Z4599 u102 102),Z1420,Z1420⟩,⟨Z2211,Z5188,Z2211,Z2211⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z5813 u102 102),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4071 u12 12) u76 76),Z7003,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z4720,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2381 u102 102),(R Z5363 u84 84),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3032,Z6066,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,Z6378,(R u1 Z40 1)⟩,⟨Z1146,(R Z4266 u84 84),(R (R Z7631 u64 64) u128 128),Z1146⟩,⟨Z1835,(R (R Z4976 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z5539,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3632,Z6582,(R (R Z297 u72 72) u102 102)⟩,⟨Z1341,Z4442,Z1341,Z1341⟩,⟨(R u8 Z2048 8),(R (R Z5043 u12 12) u76 76),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2781 u102 102),Z5706,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z557,Z3821,Z6830,Z557⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z4624 u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2248,Z5246,Z2248,Z2248⟩,⟨Z2959,Z5852,Z2959,Z2959⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4096 u12 12) u76 76),Z7082,(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),(R (R Z5385 u84 84) u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3051,Z6107,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3422,(R Z6424 u108 108),Z88⟩,⟨Z1192,Z4314,(R (R (R Z7717 u64 64) u108 108) u128 128),Z1192⟩,⟨(R Z1866 u108 108),(R (R (R Z4994 u12 12) u76 76) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),(R Z5565 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3675,(R Z6630 u108 108),(R Z352 u103 103)⟩,⟨Z1360,Z4490,Z1360,Z1360⟩,⟨Z2133,(R Z5078 u84 84),Z2133,Z2133⟩,⟨Z2810,Z5734,Z2810,Z2810⟩⟩,⟨⟨(R Z694 u16 16),Z3873,(R (R Z6877 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z4656,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z5309,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z5978,Z2984,Z2984⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4115 u12 12) u76 76),Z7177,(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5405 u84 84),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3082,Z6152,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z6504,(R u65 Z126 65)⟩,⟨(R u24 Z1212 24),Z4362,(R Z7769 u108 108),(R u24 Z1212 24)⟩,⟨Z1943,(R (R Z5010 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2668,Z5606,Z2668,Z2668⟩⟩,⟨⟨Z455,Z3722,Z6680,Z455⟩,⟨Z1396,Z4543,Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R Z5139 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2843,(R (R Z5790 u102 102) u103 103),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4051 u12 12) u76 76),Z6954,(R u80 Z759 80)⟩,⟨(R u29 Z1508 29),Z4684,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R Z5330 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3000,Z6022,Z3000,Z3000⟩⟩,⟨⟨Z1003,(R Z4160 u103 103),(R (R (R Z7382 u64 64) u108 108) u128 128),Z1003⟩,⟨(R Z1763 u102 102),(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2515 113),(R Z5435 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6196,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3259 u128 128),Z6272,(R u65 Z27 65)⟩,⟨Z1114,Z4231,(R (R Z7565 u64 64) u128 128),Z1114⟩,⟨Z1823,(R (R Z4964 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R Z5513 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,Z6554,(R u65 Z233 65)⟩,⟨Z1307,Z4412,(R (R (R Z7826 u64 64) u108 108) u128 128),Z1307⟩,⟨Z2033,(R (R (R Z5030 u12 12) u76 76) u103 103),Z2033,Z2033⟩,⟨Z2748,Z5656,Z2748,Z2748⟩⟩,⟨⟨Z530,Z3769,(R (R Z6778 u64 64) u128 128),Z530⟩,⟨Z1428,(R Z4607 u102 102),Z1428,Z1428⟩,⟨Z2232,(R Z5214 u103 103),Z2232,Z2232⟩,⟨(R u113 Z2921 113),(R Z5822 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4078 u12 12) u76 76),Z7011,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z4727,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R Z5370 u84 84),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,Z6078,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z6386,(R u1 Z44 1)⟩,⟨(R u24 Z1153 24),(R (R Z4277 u84 84) u102 102),(R (R Z7696 u64 64) u128 128),(R u24 Z1153 24)⟩,⟨Z1839,(R (R Z4980 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u49 Z2589 49),Z5547,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3639,Z6592,(R u8 Z302 8)⟩,⟨Z1345,Z4450,Z1345,Z1345⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R Z5047 u12 12) u76 76),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R Z2786 u102 102),Z5713,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z561 u76 76),Z3843,(R (R Z6838 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),(R Z4632 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2256,(R (R Z5277 u102 102) u103 103),Z2256,Z2256⟩,⟨Z2967,Z5859,Z2967,Z2967⟩⟩,⟨⟨Z936,(R (R Z4102 u12 12) u76 76),(R (R Z7106 u64 64) u128 128),Z936⟩,⟨(R u24 Z1617 24),(R (R Z4915 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2456 u64 64),(R (R Z5389 u84 84) u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3056,Z6120,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z6432,(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),Z4329,(R (R Z7731 u64 64) u128 128),(R Z1197 u88 88)⟩,⟨(R Z1870 u108 108),(R (R Z4998 u12 12) u76 76),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2646,Z5576,Z2646,Z2646⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3682,(R Z6644 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1374,Z4502,Z1374,Z1374⟩,⟨Z2150,(R Z5084 u84 84),Z2150,Z2150⟩,⟨Z2820,Z5750,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z712 80),Z3877,Z6885,(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),Z4662,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R Z5314 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,Z5992,Z2988,Z2988⟩⟩,⟨⟨Z991,(R (R Z4119 u12 12) u76 76),Z7240,Z991⟩,⟨Z1730,(R (R Z4932 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u49 Z2499 49),(R Z5413 u84 84),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3100 u128 128),Z6164,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z6512,(R u65 Z130 65)⟩,⟨(R u24 Z1216 24),Z4368,(R (R Z7790 u64 64) u128 128),(R u24 Z1216 24)⟩,⟨Z1948,(R (R Z5014 u12 12) u76 76),Z1948,Z1948⟩,⟨(R Z2677 u84 84),(R Z5621 u102 102),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3733,Z6696,(R Z483 u12 12)⟩,⟨Z1406,(R Z4560 u103 103),Z1406,Z1406⟩,⟨Z2187,Z5145,Z2187,Z2187⟩,⟨(R u24 Z2850 24),(R (R Z5794 u102 102) u103 103),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4056 u12 12) u76 76),(R Z6964 u108 108),(R u80 Z807 80)⟩,⟨(R u93 Z1528 93),Z4691,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),(R Z5337 u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3011,Z6030,Z3011,Z3011⟩⟩,⟨⟨(R u24 Z1007 24),Z4184,Z7495,(R u24 Z1007 24)⟩,⟨Z1788,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2519 113),(R Z5455 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),Z6210,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35825 ok35825)
