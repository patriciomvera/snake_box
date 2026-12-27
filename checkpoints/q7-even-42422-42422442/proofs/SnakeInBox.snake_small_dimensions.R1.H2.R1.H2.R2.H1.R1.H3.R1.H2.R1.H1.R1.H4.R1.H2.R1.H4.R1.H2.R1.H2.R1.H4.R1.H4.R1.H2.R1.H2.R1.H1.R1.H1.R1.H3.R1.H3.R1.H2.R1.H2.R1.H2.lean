import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 95662746484776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 1130511268676403222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621357445551800360) (lf 107763280150566) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 2751537159) (lf 107212987940894) (lf 2751537159) (lf 2751537159)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 1130517868027969592) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587536) (lf 7305793459875714990136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840614172431630340) (lf 1135023662652096579) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897432) (lf 123158993305676) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 114358336749576) (lf 2056413) (lf 2056413)) (lf 8389533761)) (node (node (lf 119307280507017) (lf 8855446045267516456984) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 936833943771676680) (lf 680003) (lf 680003)) (node (lf 843843) (lf 9076770939857856561166) (lf 843843) (lf 843843)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 112155421147176) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 13154607172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314408012) (lf 135252279214136) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5167620109) (lf 918841539252813888) (lf 5167620109) (lf 5167620109)) (node (lf 34638441930791) (lf 112162400469046) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 9076870048736472842308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957885309074) (lf 131952335110256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564843) (lf 1135039055815114830) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 8781478916191355863048) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 1269899) (lf 864776895597117468) (lf 1269899) (lf 1269899)) (node (lf 12027664488512300269574) (lf 1130494775330652172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8929278100447367282850) (lf 6789140490831622602772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 711654507528044572) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 1135039055815114792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965263) (lf 16846274670) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 127557845188696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911371) (lf 112155421147171) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 918839882334961728) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1130531064315183192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135805928259766)) (node (node (lf 100615582834823) (lf 8855148807692109463576) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980123837) (lf 14362329174) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 135249326424076) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 1008892086894460956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14564335813) (lf 738675560569667598) (lf 14564335813) (lf 14564335813)) (node (lf 16443613413) (lf 114359276273686) (lf 16443613413) (lf 16443613413)) (lf 3457359))) (node (node (node (lf 4764852231) (lf 85770363232284) (lf 4764852231) (lf 4764852231)) (node (lf 1974465) (lf 1008901980485697582) (lf 1974465) (lf 1974465)) (node (lf 14430134419) (lf 882796796832153638) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 9076626836764408348708) (lf 7584211053) (lf 7584211053))) (node (node (lf 149538950201352) (lf 116561319460942) (lf 149538950201352) (lf 149538950201352)) (node (lf 35737953558569) (lf 123158187999296) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384981) (lf 5534662808028219293704) (lf 14564384981) (lf 14564384981)) (lf 1139548161054703836)) (node (node (lf 31337759301653) (lf 100065759117336) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 698139315229851656) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 107761669537806) (lf 6510321753) (lf 6510321753)) (lf 3309861)) (node (node (lf 10773348921001831055364) (lf 100066161770526) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 1130494775867523092) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 8560181045397803286550) (lf 6912794663) (lf 6912794663)) (lf 3211609)))) (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 954862082686615592) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 1130534358420930582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 127554489745446) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 548904) (lf 10268778629) (lf 10268778629)) (node (lf 103916265447573) (lf 12080234548) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 1130533261190987832) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 8707755016679445807160) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 138552156323916) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)) (lf 3187075)) (node (node (lf 119309428007061) (lf 138548666662936) (lf 119309428007061) (lf 119309428007061)) (node (lf 1728707) (lf 1044920334828765192) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906201765) (lf 112158642372648) (lf 15906201765) (lf 15906201765)) (node (lf 61028331806735) (lf 13288824902) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484331) (lf 127556503011396) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 1008911876090257472) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 1135007169977630774) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 1130531063107223622) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135041812513980596) (lf 9076843038133824847960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1335422) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 963886876946251860) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 8560262102494514708488) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14430036103) (lf 1130517865075179532) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 9076536755975767752724) (lf 7047258181) (lf 7047258181)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 918820090991370268) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 138546921832488) (lf 12819226791) (lf 12819226791)) (node (lf 7584096337) (lf 16509788278) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332567834702) (lf 134155988795496) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 95667109314694) (lf 954875284275494988) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015642742935) (lf 9298077853035035983936) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1130538760896692312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1112522164304265398)) (node (node (lf 118208171532435) (lf 810731499300388888) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548445) (lf 138553498501216) (lf 1548445) (lf 1548445)) (node (lf 8523620447) (lf 81373390077966) (lf 8523620447) (lf 8523620447)) (lf 3440925)) (node (node (lf 999886538786652302) (lf 10470015004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564237449) (lf 1130512367651176462) (lf 14564237449) (lf 14564237449)) (node (lf 16443547813) (lf 134150485868566) (lf 16443547813) (lf 16443547813)) (lf 3244369))) (node (node (node (lf 9597689991) (lf 918821190502998046) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 936839992360697894) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211025) (lf 8781532974780047196196) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 131954482479182) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 1080969472141819968) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384921) (lf 81372987424776) (lf 14564384921) (lf 14564384921)) (lf 9335178535360133824700)) (node (node (lf 48932092846103) (lf 918817892102406168) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575583) (lf 10402988040) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 127552879132686) (lf 123710025179345) (lf 123710025179345)) (lf 3260711)) (node (node (lf 15369412773) (lf 1008893184392675358) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 1130517865612050452) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 91270471270436) (lf 15638257831) (lf 15638257831)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 963870381587218472) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 11007123492) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 135251071254566) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033287691) (lf 95668451393582) (lf 5033287691) (lf 5033287691)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 1130512371275055172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 9076734934150581715000) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (node (lf 1007679) (lf 14227767374) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667)) (lf 3293443)) (node (node (lf 972878684850667656) (lf 954848888546983964) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953868503918561476612) (lf 1130534357481406472) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925351) (lf 101165002326036) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 1548429) (lf 14227767336) (lf 1548429) (lf 1548429)) (node (lf 100949364581849158054887438) (lf 14496235547) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 118760544075846) (lf 16980517101) (lf 16980517101))) (node (node (lf 918820095354028164) (lf 12886237248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 963870384271835190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1130538759688732742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 47832447049751) (lf 138551552360572) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 9298239993616737894484) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 90169349013516) (lf 15101305037) (lf 15101305037)) (lf 3490065)) (node (node (lf 990878240020267148) (lf 1008892084881047580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15637995717) (lf 1130531059214909452) (lf 15637995717) (lf 15637995717)) (node (lf 7315693605) (lf 8707754996888236507156) (lf 7315693605) (lf 7315693605)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 954870333855924252) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 8264961095818015064110) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 828752501791981604) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268774) (lf 135256305746036) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1006739465) (lf 1080976073842098252) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 12885540928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 1130538761970434152) (lf 48934106603545) (lf 48934106603545)) (lf 1007731)) (node (node (lf 6715326495144419672198) (lf 83571339755544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592311) (lf 16107159664) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 7305586271203111387150) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 303139) (lf 783713201815928862) (lf 303139) (lf 303139)) (node (lf 15638077577) (lf 1130534357884059662) (lf 15638077577) (lf 15638077577)) (node (lf 7986815079) (lf 7231862349700968775702) (lf 7986815079) (lf 7986815079)) (lf 3490133))) (node (node (node (lf 10134610055) (lf 1080950779504255006) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 123156980039726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1044926383417786406) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 9076770951952484466724) (lf 7584161873) (lf 7584161873))) (node (node (lf 7748434236364146507923) (lf 138546787237955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710483300376) (lf 1008918473160114252) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272217) (lf 7305586267904576503816) (lf 15101272217) (lf 15101272217)) (lf 115457101795695841518534718)) (node (node (lf 48932092846089) (lf 963853888912998424) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 747682759421771784) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 135249460641806) (lf 123709958095064) (lf 123709958095064)) (lf 3457327)) (node (node (lf 30239724216359) (lf 116558836432926) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 1130533258775068692) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 114360215797796) (lf 16577781959) (lf 16577781959)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 1008911876090232872) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 16845684774) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 118759604551736) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 954863182198366262) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 1135006070600597556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 1130531062973005892) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781798484) (lf 8707755023276515573828) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670533) (lf 16107462768) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 1080987063388209230) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 221203) (lf 98966515908636) (lf 221203) (lf 221203)) (node (lf 15369609413) (lf 1130481581190922252) (lf 15369609413) (lf 15369609413)) (node (lf 1990891) (lf 118757188632596) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 107212584894488) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877562298508) (lf 15033172008) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62127843434573) (lf 16846225512) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 135253218738246) (lf 16980484301) (lf 16980484301))) (node (node (lf 5301854223) (lf 1135014321366990912) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1130534362313244752) (lf 135804250415255) (lf 135804250415255)) (lf 13798732086116386390070)) (node (node (lf 118207768879251) (lf 6420178589958019465240) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 123159664394326) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 118756651761676) (lf 16980353237) (lf 16980353237)) (lf 3162391)) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 1130538755796418572) (lf 14027382921) (lf 14027382921)) (node (lf 15906709733) (lf 91269531746326) (lf 15906709733) (lf 15906709733)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 1044925283906158628) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235950) (lf 7305739405685070168100) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 149534520999944) (lf 1135019269370642508) (lf 149534520999944) (lf 149534520999944)) (node (lf 1515577) (lf 9298113881832055013440) (lf 1515577) (lf 1515577)) (node (lf 1549287205854937112) (lf 1130538762373087342) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 2072701)) (node (node (lf 7896026205551489900678) (lf 95667712540696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309039) (lf 138003205521435) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 9076473702282449567758) (lf 15101321431) (lf 15101321431)) (lf 3522847)) (node (node (lf 1351843) (lf 783713205037154334) (lf 1351843) (lf 1351843)) (node (lf 1044949476048404616) (lf 10403086356) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449927751) (lf 7305658333195195957270) (lf 7449927751) (lf 7449927751)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 1134993975838007326) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 11677974574) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 1130537658029604902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194321) (lf 7305739406784581795878) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 1008922871206674499) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 116561923440716) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 91268592222216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523751521)) (node (node (lf 10330573028832560971784) (lf 8265096191712208519192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624304824) (lf 882790748243132424) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 7969885230639977381902) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 10403102742) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551800420) (lf 130852890460196) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 1008901980485435432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 1130522263792844822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621357445551783976) (lf 108862791794726) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 2751668233) (lf 112163272884264) (lf 2751668233) (lf 2751668233)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 1130522266074546232) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 7674737348549831868472) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 1135023667417153620) (lf 86321931657363) (lf 86321931657363)) (node (lf 105565532881048) (lf 1008918475173527628) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 118756383326216) (lf 1810587) (lf 1810587)) (lf 8389402689)) (node (node (lf 119309428007063) (lf 123155503644696) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 1130517864806744072) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 8781695092272004923406) (lf 942187) (lf 942187)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3162487) (lf 1597579) (lf 1597579)) (node (lf 1400997) (lf 1008918473160097832) (lf 1400997) (lf 1400997)) (node (lf 8707854109071898083468) (lf 13154345028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 108864805060676) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10537246859) (lf 105558351306816) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 9298077847537477845046) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1130517868967493702) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 8560262136579375169606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 16912769148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564827) (lf 16912449614) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 1130504670935449612) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 783715955829489692) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594819598) (lf 131949851967528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192781) (lf 16846323828) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 130856380121176) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911367) (lf 112155421147203) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 7822338327135587500096) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1130533263338471512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805928128694)) (node (node (lf 118207768879239) (lf 86871619387416) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548469) (lf 131956428636256) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 8781388846397831544844) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 105014031999119) (lf 131951865233436) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638077637) (lf 1130494775464869902) (lf 15638077637) (lf 15638077637)) (node (lf 15906676933) (lf 118757322850326) (lf 15906676933) (lf 15906676933)) (lf 3539279))) (node (node (node (lf 2617434119) (lf 107212853723164) (lf 2617434119) (lf 2617434119)) (node (lf 16107700398) (lf 1080959575597367342) (lf 16107700398) (lf 16107700398)) (node (lf 8929188018558074372242) (lf 1130511269750145062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 7305793448880598712356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 149538950184968) (lf 123151745400899) (lf 149538950184968) (lf 149538950184968)) (node (lf 35737953558553) (lf 9298167925027583557696) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441764505) (lf 78074452492296) (lf 119311441764505) (lf 119311441764505)) (lf 1139548161054703804)) (node (node (lf 48929945346069) (lf 8265006119719660945432) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 1130484879457419272) (lf 8523341855) (lf 8523341855)) (node (lf 6510321745) (lf 108861181181966) (lf 6510321745) (lf 6510321745)) (lf 3326245)) (node (node (lf 88255274414891845003001860) (lf 105563719991326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181279307) (lf 1130504671472320532) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 8560262110191096102934) (lf 16040927463) (lf 16040927463)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1008905279020367912) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 1130537656955863062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763))) (node (node (lf 83572078723204) (lf 1597480) (lf 83572078723204) (lf 83572078723204)) (node (lf 101716973625493) (lf 954862085505450036) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 1130534360702631992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 8781541992974418231352) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 14362894422) (lf 117110136283283) (lf 117110136283283)) (node (lf 499739) (lf 13691240524) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 135249057988616) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 119309428007049) (lf 10201579544) (lf 119309428007049) (lf 119309428007049)) (node (lf 55531042086981) (lf 1130531058946473992) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 6051207677487115059220) (lf 1925349) (lf 1925349)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1548453) (lf 117653516173352) (lf 1548453) (lf 1548453)) (node (lf 61028197523471) (lf 16845946950) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726093) (lf 134153572876356) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093893) (lf 1080969474624847936) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 9076870059731589120088) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650343447) (lf 1032259) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056371) (lf 8855446078252865290324) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 78074720927756) (lf 6241755165) (lf 6241755165)) (lf 3408145)) (node (node (lf 10478164998020038606860) (lf 864776898818342940) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1035945575395639430) (lf 972862741059141644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 7305658332095684329492) (lf 7047258149) (lf 7047258149)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 918841536836894748) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 8264952088618760306734) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078771788) (lf 16846340214) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110620845065368920025317422) (lf 135255500439656) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95668115988618) (lf 1008918473160097859) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968320663) (lf 918839885556187200) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130533264412213352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315)) (node (node (lf 100615985488007) (lf 819738698689347608) (lf 100615985488007) (lf 100615985488007)) (node (lf 2072765) (lf 15033417824) (lf 2072765) (lf 2072765)) (node (lf 6510338079) (lf 8781316789903305113614) (lf 6510338079) (lf 6510338079)) (lf 3473693)) (node (node (lf 999903581552459926) (lf 783713199668396062) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15637979273) (lf 1130522263255973902) (lf 15637979273) (lf 15637979273)) (node (lf 15369543845) (lf 135249997512726) (lf 15369543845) (lf 15369543845)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 86866653634590) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1130517866820010022) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 9076680879959936892964) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 1335374) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272277) (lf 82472499068936) (lf 15101272277) (lf 15101272277)) (lf 8523800687)) (node (node (lf 31337759285257) (lf 8265060162915189489688) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 16845438984) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 129751902421006) (lf 123709890961617) (lf 123709890961617)) (lf 3309863)) (node (node (lf 15369281669) (lf 1080950779504345118) (lf 15369281669) (lf 15369281669)) (node (lf 1053954476615417994) (lf 1130522263658627092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 1008906378532012072) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 11006861348) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 107764488110136) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 864790088998453300) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 9298239976024551850036) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1130517868833275972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 9076770962947600744504) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558540946620442) (lf 1080981565829988430) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 6789149491433807593480) (lf 2056395) (lf 2056395)) (lf 3318163)) (node (node (lf 972878684850651272) (lf 1008892084880736284) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953940561512599404548) (lf 1130537656016338952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 107762072190996) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 1941645) (lf 1008923970718318632) (lf 1941645) (lf 1941645)) (node (lf 100949364644900102929465358) (lf 14496784472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 127556637229126) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8855446061760190873654) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1130522267685158992) (lf 119311441748119) (lf 119311441748119)) (lf 69826975260759)) (node (node (lf 84023517546404981246148614) (lf 702645109988229144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 1080980467258097748) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 91268860657676) (lf 16980386013) (lf 16980386013)) (lf 3522835)) (node (node (lf 990895282651873428) (lf 10469621788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13356277897) (lf 1130533258238197772) (lf 13356277897) (lf 13356277897)) (node (lf 7852564549) (lf 8781541973183208931348) (lf 7852564549) (lf 7852564549)) (lf 3375437))) (node (node (node (lf 1105927) (lf 1080953531236483100) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 100067235512366) (lf 16040452239) (lf 16040452239)) (node (lf 16175079633) (lf 882795697320525860) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796782) (lf 6789149506826970382372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435940877) (lf 13690830915) (lf 5435940877) (lf 5435940877)) (node (lf 9076626847213796245654) (lf 1135012667535769664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 1130534364192292972) (lf 53332287348761) (lf 53332287348761)) (lf 2072827)) (node (node (lf 7895918115861830975622) (lf 783709903281045528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 16912466044) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 7969669057857863204878) (lf 8523604047) (lf 8523604047)) (lf 3440927)) (node (node (lf 319523) (lf 8264925058224903012382) (lf 319523) (lf 319523)) (node (lf 15638143113) (lf 1130537656418992142) (lf 15638143113) (lf 15638143113)) (node (lf 7047274567) (lf 7969732112650693017622) (lf 7047274567) (lf 7047274567)) (lf 3539285))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 1008901982499110958) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 1130531060959739942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 8781695104366632828964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 138551552344142) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1080976068271784012) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638552) (lf 9002686722688942260232) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 8523849841)) (node (node (lf 10330573011789929414664) (lf 10201186328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 1130494775062216712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095056) (lf 8781397854696597929998) (lf 123709958095056) (lf 123709958095056)) (lf 3522863)) (node (node (lf 88859811084653856798556166) (lf 117658348077086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 1130534358286712852) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 118758262374436) (lf 16577781927) (lf 16577781927)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 1433771) (lf 12885426216) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898132676) (lf 12349300792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 127555697705016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 1130533261996294212) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936101522781798452) (lf 9002902928456405270596) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117110136348821) (lf 16107044931) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 15033172046) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 7305739390291907379208) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 1286299) (lf 8264961085922410414108) (lf 1286299) (lf 1286299)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 130851816718356) (lf 1925315) (lf 1925315)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1135030259721961512) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 15838961772) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 129756331606096) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301985295) (lf 105564056043584) (lf 5301985295) (lf 5301985295)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1130537660848177232) (lf 118211661586583) (lf 118211661586583)) (lf 13798700558169410289718)) (node (node (lf 87421443301511) (lf 7084261376612771282968) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 131955757547606) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 127552744914956) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 10551960965571011592206) (lf 117658213859356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15638143175) (lf 1130485979371716622) (lf 15638143175) (lf 15638143175)) (node (lf 16443580645) (lf 101165136543766) (lf 16443580645) (lf 16443580645)) (lf 3539277))) (node (node (node (lf 4764803079) (lf 1134992876326379548) (lf 4764803079) (lf 4764803079)) (node (lf 1581231) (lf 8265060175009817395246) (lf 1581231) (lf 1581231)) (node (lf 14430150867) (lf 1130531060825522212) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 7969822192339821985828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225023080049508360) (lf 112161125810252) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 35737953558581) (lf 954868682575216704) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977304) (lf 1130538762775740532) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 8389566573)) (node (node (lf 7896026205551422750854) (lf 810731501045317656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 138005084799003) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 90169483231246) (lf 15101321375) (lf 15101321375)) (lf 3178789)) (node (node (lf 1368227) (lf 8264952079822667284510) (lf 1368227) (lf 1368227)) (node (lf 1044953874094915720) (lf 16845537300) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449927719) (lf 7305739397988488773654) (lf 7449927719) (lf 7449927719)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 1135014319085289502) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 8264961099116549947444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 1130538757541249062) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177961) (lf 7674674288259443916838) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801155093) (lf 1080980466318344259) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845495992472) (lf 9298113888429124780108) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 101164197019656) (lf 1827037) (lf 1827037)) (lf 8523751489)) (node (node (lf 84122774184073) (lf 8855392002071987912728) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 1130511267736879112) (lf 565315) (lf 565315)) (node (lf 876645) (lf 8781541969884674048014) (lf 876645) (lf 876645)) (lf 3473717)) (node (node (lf 127005875364007) (lf 1080950780444147742) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 10067337238) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040680) (lf 134151425392676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473761))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 819754091852234792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827885064449117683724) (lf 1130531059885998102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145191) (lf 114360350015526) (lf 16175145191) (lf 16175145191))) (node (node (lf 9740061028098481635332) (lf 5234819107) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134702322573477) (lf 112162266251316) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 1044936279022436408) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 7969885253729721565240) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 116556688949315) (lf 99516071190675) (lf 99516071190675)) (node (lf 516157) (lf 131955086458956) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 127552476479496) (lf 1827027) (lf 1827027)) (lf 7584096321)) (node (node (lf 101715094446217) (lf 1008889887871205400) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 972862740790706184) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 8781713106670514438158) (lf 942147) (lf 942147)) (lf 3211577))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1400973) (lf 13690830888) (lf 1400973) (lf 1400973)) (node (lf 61028331806791) (lf 16845930564) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788193594314358860) (lf 114362363281476) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 112710479093899) (lf 107215269249088) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 963870381587415094) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 1130522267014070342) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 9076843028238220197958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957683957892) (lf 16912449603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056383) (lf 1032270) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 7969885227341442498568) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 10478020865789331144716) (lf 8265006121918684200988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736550504384708614) (lf 1130511268005314572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 7305649324896429572116) (lf 7315726437) (lf 7315726437)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 864776894858919964) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 16912449576) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 16509747227) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291503) (lf 134154915053656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 783713206178758790) (lf 112163272900684) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 8265060184905422045248) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1130534362850115672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1112522164304265398)) (node (node (lf 118209782161559) (lf 711652312464211992) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 9298240000213807661152) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 8781397853597086302220) (lf 6510338135) (lf 6510338135)) (lf 3375389)) (node (node (lf 122606218043535) (lf 1080949680932519964) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027366537) (lf 1130504671069667342) (lf 14027366537) (lf 14027366537)) (node (lf 15906676901) (lf 127553416003606) (lf 15906676901) (lf 15906676901)) (lf 3178833))) (node (node (node (lf 4764917767) (lf 810734798842003486) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 11677581358) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 891803996086911014) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 7969876235535350530084) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 131952334995534) (lf 1543675923) (lf 1543675923)) (node (lf 31339772715033) (lf 1008911878103760960) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 6789041405042750504968) (lf 15101272279) (lf 15101272279)) (lf 1139548161054572732)) (node (node (lf 31337759301641) (lf 105563317338136) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 698140414741495816) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 114358739402766) (lf 6510288977) (lf 6510288977)) (lf 3162407)) (node (node (lf 10773348927598900822020) (lf 9298023791147809767454) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5167996939) (lf 1130511268542185492) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 9076843001849941131286) (lf 16577798375) (lf 16577798375)) (lf 3293529)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 12080021544) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 1130538756467507222) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 130853024677926) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 1080959579020197934) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 1130537659237564472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 9076689898154307928120) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657349) (lf 1135024762163740739) (lf 86321931657349) (lf 86321931657349)) (node (lf 1007677) (lf 1135019264740130892) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 972861642219094152) (lf 86871887822876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734412128261) (lf 1130533257969762312) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885)) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 1351821) (lf 123151745400872) (lf 1351821) (lf 1351821)) (node (lf 100949364644900102929465414) (lf 13959913552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 135253084520516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 1080969471201927232) (lf 13758472325) (lf 13758472325)) (node (lf 65424633159703) (lf 9298113876334496874550) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1130534361642156102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 9076897081329353392216) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836387863) (lf 1597566) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 123159530176596) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 6789041407241773760524) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 121506572181645) (lf 8265060165114212745244) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382981) (lf 1130522263121756172) (lf 14027382981) (lf 14027382981)) (node (lf 7852630117) (lf 7305739396888977145876) (lf 7852630117) (lf 7852630117)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 107212853329948) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 98967723868206) (lf 16040452263) (lf 16040452263)) (node (lf 15101206733) (lf 747687708499165220) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090799) (lf 135255768875116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95668115988614) (lf 1080976071694614604) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 954868679756595264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1130534363923857512) (lf 1777753) (lf 1777753)) (lf 1024123)) (node (node (lf 118208171532423) (lf 83568118530072) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 1135030259856408672) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 82472901722126) (lf 6376054863) (lf 6376054863)) (lf 3522845)) (node (node (lf 999903581552459918) (lf 86866653413406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15638143185) (lf 1044920335231418382) (lf 15638143185) (lf 15638143185)) (node (lf 1892455) (lf 6125057705276382412822) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 954849988058832926) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 963865986225324078) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 972868789379727398) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695761) (lf 8560181053094384680996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 639043) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 12885934144) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622493337) (lf 6124994647185017716744) (lf 123709622493337) (lf 123709622493337)) (lf 69826975227999)) (node (node (lf 48929945329673) (lf 112160387203096) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292319) (lf 738675560167014408) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 130851414065166) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326247)) (node (node (lf 1026919682161262724) (lf 10603839518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 1044920335634071572) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 1080963973643681832) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 16845668388) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 108863999754296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 98961281540148) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 1130522266879852612) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329415221) (lf 9076870042139403075640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136316053) (lf 1135030259721961539) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 14362001486) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 7305658325498614562824) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 237595) (lf 8264925057125391384604) (lf 237595) (lf 237595)) (node (lf 11953940565910645915652) (lf 1107970729612066824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 108861583835156) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 15906349221) (lf 14362001448) (lf 15906349221) (lf 15906349221)) (node (lf 1712209) (lf 16846094424) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 130855172161606) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 13087801408) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 1130531063778312272) (lf 122610110881943) (lf 122610110881943)) (lf 65428660084791)) (node (node (lf 84023517546408279848181766) (lf 8264843990133075312664) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389140541) (lf 138552693194836) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 101164465455116) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 990895282651873420) (lf 8265096193911231774748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564335815) (lf 1130534357749841932) (lf 14564335815) (lf 14564335815)) (node (lf 7852564517) (lf 9076870022348193775636) (lf 7852564517) (lf 7852564517)) (lf 3391821))) (node (node (node (lf 1006706695) (lf 1080949679992627228) (lf 1006706695) (lf 1006706695)) (node (lf 105015105872015) (lf 8265006131814288850990) (lf 105015105872015) (lf 105015105872015)) (node (lf 131956429430988) (lf 891802896575283236) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 8560036937906308562980) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435940873) (lf 13691805772) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651826838) (lf 105561572622400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1130537662727225452) (lf 53332287332377) (lf 53332287332377)) (lf 2056435)) (node (node (lf 7896026205551489900690) (lf 7895990173451506008088) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592287) (lf 137998641618964) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 8559964868217642598414) (lf 6375989279) (lf 6375989279)) (lf 3473695)) (node (node (lf 352291) (lf 8855220868584682405918) (lf 352291) (lf 352291)) (node (lf 1044953874766020804) (lf 1130538755930636302) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7047274535) (lf 8560027923010472411158) (lf 7047274535) (lf 7047274535)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 131953073193006) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 1130533259983028262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 9076843009546522525732) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190509587) (lf 8456355907) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107974297) (lf 13690847308) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 9076473698983914684424) (lf 761931) (lf 761931)) (lf 8523849825)) (node (node (lf 10330573028832560988180) (lf 1134990677303214104) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575609) (lf 828747552714588168) (lf 12953575609) (lf 12953575609)) (node (lf 123709958062288) (lf 7674674275065304383502) (lf 123709958062288) (lf 123709958062288)) (lf 3375413)) (node (node (lf 88859811120682653817520134) (lf 123155906297886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1130537656821645332) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 1597575) (lf 1597575)) (node (lf 1400971) (lf 1135012667535654952) (lf 1400971) (lf 1400971)) (node (lf 8117504253868195217548) (lf 16845832248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788193594314408036) (lf 129754720993336) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1130534361507938372) (lf 52232775720983) (lf 52232775720983)) (node (lf 13724904574675183108148) (lf 9076689904751377694788) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6641530511650192507012) (lf 16107724912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056381) (lf 123153758814286) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 7674674271766769500168) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 10403020812) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 134150351650836) (lf 1925283) (lf 1925283)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 123153758814248) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 16846258284) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 43433863536651) (lf 105561572532288) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802505339063) (lf 12214845494) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 1130538760359821392) (lf 122609976533143) (lf 122609976533143)) (lf 135805189939383)) (node (node (lf 100615985504407) (lf 711652309242986520) (lf 100615985504407) (lf 100615985504407)) (node (lf 1581245) (lf 1080981566769725526) (lf 1581245) (lf 1581245)) (node (lf 16980353229) (lf 129751768203276) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 10551960982613777399830) (lf 8855446047466539712540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14564253833) (lf 10403037198) (lf 14564253833) (lf 14564253833)) (node (lf 15638241477) (lf 107762206408726) (lf 15638241477) (lf 15638241477)) (lf 3359055))) (node (node (node (lf 1543626759) (lf 1135014318951071772) (lf 1543626759) (lf 1543626759)) (node (lf 1974447) (lf 112161863598126) (lf 1974447) (lf 1974447)) (node (lf 16309199059) (lf 828753601303609382) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 8560118002699601379364) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080049508360) (lf 112158642372675) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339772813353) (lf 117660629778496) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054346960920) (lf 76974940848136) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 68727329366077)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1130480481410842632) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111)) (lf 3195173)) (node (node (lf 1400995) (lf 98966650126366) (lf 1400995) (lf 1400995)) (node (lf 1044953874766020744) (lf 738675560972320788) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7986798663) (lf 7969822184643240591382) (lf 7986798663) (lf 7986798663)) (lf 3539287))) (node (node (node (lf 1122313) (lf 89620801896478) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319253) (lf 1130511270958104632) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175177937) (lf 8560118003799113007142) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897460) (lf 117661435084876) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643)) (lf 8523620417)) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 891797947497889800) (lf 581699) (lf 581699)) (node (lf 942181) (lf 9076689875064563744782) (lf 942181) (lf 942181)) (lf 3506485)) (node (node (lf 819750800901554310) (lf 138549069316126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468997) (lf 1130494776001740822) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282160193960349040680) (lf 135250937036836) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3211625) (lf 286727) (lf 286727)) (node (lf 31338833174565) (lf 98961281417256) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 1130533258909286422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582820) (lf 118758396592166) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10268778631) (lf 131954482479144) (lf 10268778631) (lf 10268778631)) (node (lf 134702322573461) (lf 1008905279020580916) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 1130531062167699512) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395719213236274) (lf 8560181064089500958776) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 99516339626131) (lf 14362001443) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 9298239989218691383372) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 130851011411976) (lf 1827019) (lf 1827019)) (lf 3162371)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 1130522262853320712) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9076870019049658892302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3277175) (lf 1597587) (lf 1597587)) (node (lf 1941675) (lf 1135019264605519912) (lf 1941675) (lf 1941675)) (node (lf 44535523106831) (lf 13288128539) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 118760409858116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 954868679756505152) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508503) (lf 12214452278) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 1044943975603830854) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980628) (lf 9076897071433748742214) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957885309060) (lf 16913031292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466539) (lf 117661971955796) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 10478164980977407000588) (lf 8855301932278463594524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503909063) (lf 1130512367516958732) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 8560027921910960783380) (lf 7852597349) (lf 7852597349)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 878307490923020316) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 1032232) (lf 11745452175) (lf 11745452175)) (node (lf 7583965261) (lf 16510050422) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 135254426697816) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86871016292486) (lf 954875276826345539) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418967) (lf 112163071557696) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 1130537661385048152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805122822326)) (node (node (lf 100615985488019) (lf 783709901133512728) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 1080987064327864416) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 7674674273965792755724) (lf 6510338127) (lf 6510338127)) (lf 3391773)) (node (node (lf 855771350710796430) (lf 138548935098396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638143173) (lf 1130511268139532302) (lf 15638143173) (lf 15638143173)) (node (lf 16443547845) (lf 130851950936086) (lf 16443547845) (lf 16443547845)) (lf 3211601))) (node (node (node (lf 4765048839) (lf 864777994370547742) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 95665967972398) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 1130512369261789222) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913489) (lf 8560172045895129923620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 82814444134824463330082835) (lf 131948912164931) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542185) (lf 131954281152576) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509721) (lf 8781289765007005958152) (lf 123709622509721) (lf 123709622509721)) (lf 1139548160517701820)) (node (node (lf 48929945346057) (lf 864774699795087384) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 1130485978969063432) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 118756785979406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559)) (node (node (lf 12148056197) (lf 112160789856286) (lf 12148056197) (lf 12148056197)) (node (lf 15772262603) (lf 1130512368053829652) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 9076897045045469675542) (lf 15638257863) (lf 15638257863)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 100060793061416) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871693) (lf 11006148635) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 134151559610406) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 11678277678) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 1130538758749208632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 8781587028970692018232) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 15033720928) (lf 99516339658901) (lf 99516339658901)) (node (lf 516139) (lf 1008922871206674510) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 6789140484234552836104) (lf 2056403) (lf 2056403)) (lf 3285391)) (node (node (lf 972878684850667668) (lf 810733698323644444) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953940565911115702338) (lf 1071941932593037320) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876163) (lf 91269397528596) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1941669) (lf 639016) (lf 1941669) (lf 1941669)) (node (lf 100948774286038799349235726) (lf 16846028880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 114362497499206) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758603405) (lf 12885426211) (lf 13758603405) (lf 13758603405)) (node (lf 93694038668630720082395158) (lf 8855401025763917086774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 1130537660177088582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041811574325428) (lf 9076870068527682142312) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447000599) (lf 138546921832515) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150015983770) (lf 131955623329876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 81373255860236) (lf 15101305045) (lf 15101305045)) (lf 3457297)) (node (node (lf 846763051944411276) (lf 112160655638556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564253893) (lf 1044920335097200652) (lf 14564253893) (lf 14564253893)) (node (lf 7315693637) (lf 7305793440084505690132) (lf 7315693637) (lf 7315693637)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 954848888547205148) (lf 13221666949) (lf 13221666949)) (node (lf 12819226767) (lf 819750794927980590) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 1130494776941264932) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058031) (lf 135255903092846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206178758790) (lf 1080976068271767619) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 1008911876090347584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1130537662458789992) (lf 53332287348821) (lf 53332287348821)) (lf 1040507)) (node (node (lf 118209782210711) (lf 10200875032) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 6789077437138304417806) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 10603528222) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564335753) (lf 1130531059349127182) (lf 14564335753) (lf 14564335753)) (node (lf 7449944167) (lf 6789140491931134230550) (lf 7449944167) (lf 7449944167)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1080953531370700830) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 8855446057362144362542) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1130522264866586662) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 8560262117887677497380) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 1597518) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 1135012667670364224) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368537) (lf 6789077433839769534472) (lf 14564368537) (lf 14564368537)) (lf 69826975227967)) (node (node (lf 48932092846101) (lf 954846689524039704) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819226783) (lf 1130493675550572552) (lf 12819226783) (lf 12819226783)) (node (lf 1013431976714764496) (lf 134149948997646) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408175)) (node (node (lf 1368103) (lf 86869874950174) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1130531059751780372) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 108862657576996) (lf 16040911015) (lf 16040911015)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 12214255656) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 11141341222) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 114361557975096) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 1080962874132160564) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 12080627764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1044942876092203076) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 7969885260326791331908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 123153758814275) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 117656200593486) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3449251)) (node (node (lf 253979) (lf 8264952078723155656732) (lf 253979) (lf 253979)) (node (lf 14295867589) (lf 1130538755527983112) (lf 14295867589) (lf 14295867589)) (node (lf 1892515) (lf 114359142055956) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 15906152589) (lf 1080987063388209192) (lf 15906152589) (lf 15906152589)) (node (lf 53331750412365) (lf 15570526312) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 134153707094086) (lf 15906676941) (lf 15906676941))) (node (node (lf 3154370575) (lf 1135012667535679552) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669491) (lf 1008906380545622070) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1130533262801600592) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351)) (node (node (lf 87421443301523) (lf 85772107743256) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 14228111444) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 114358605185036) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 8117414155484147122316) (lf 8855392004271011168284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638077639) (lf 1130537656284774412) (lf 15638077639) (lf 15638077639)) (node (lf 6778560549) (lf 90170020102166) (lf 6778560549) (lf 6778560549)) (lf 3440973))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 972867689868099620) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 7231952429390097743908) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5435924489) (lf 1135019264605519939) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346977364) (lf 1130537662861443182) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2056427)) (node (node (lf 7896026202252887867526) (lf 8264925054926368129048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523358271) (lf 138002668584987) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 8781325797102559870990) (lf 8523603999) (lf 8523603999)) (lf 3490079)) (node (node (lf 417827) (lf 95668115193886) (lf 417827) (lf 417827)) (node (lf 972891882010476680) (lf 1130485979774369812) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7986864231) (lf 9076536757075279380502) (lf 7986864231) (lf 7986864231)) (lf 3408215))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 138550143057966) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 1130534359494672422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 9076870031144286797860) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 13087260750) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 112158642389068) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 90169080578056) (lf 680011) (lf 680011)) (lf 8523849793)) (node (node (lf 10330573028832560988168) (lf 7896161310237346398232) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559225) (lf 1130504670667014152) (lf 12953559225) (lf 12953559225)) (node (lf 123709823844560) (lf 8781478919489890746382) (lf 123709823844560) (lf 123709823844560)) (lf 3391797)) (node (node (lf 88859811120685952352403462) (lf 1008893186406088734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 10066550806) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 1925291) (lf 105561572507688) (lf 1925291) (lf 1925291)) (node (lf 8707854109071898132620) (lf 13153894427) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429734148749317144652) (lf 130854232637496) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155085) (lf 918839882200670272) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 8265060179407863906358) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1130537660042870852) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 8560262135479863541828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822122132367603810436) (lf 1135039060579942512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 16107044942) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (lf 3178761)) (node (node (lf 1269907) (lf 7527136358968959959068) (lf 1269907) (lf 1269907)) (node (lf 12027736550504854511682) (lf 16845471756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990851) (lf 135249863294996) (lf 1990851) (lf 1990851)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 1134990677303123992) (lf 9463472261) (lf 9463472261)) (node (lf 11142328842320922066958) (lf 16107044904) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510223439) (lf 15973179502) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574799) (lf 135253889826896) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 107215269642304) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 1135007170112225334) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1044953871208480856) (lf 135804116066455) (lf 135804116066455)) (lf 135805928259798)) (node (node (lf 118208171548823) (lf 7895918115857467949080) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 138552827412566) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 130851279847436) (lf 14832738461) (lf 14832738461)) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 123155772080156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15637995657) (lf 16845488142) (lf 15637995657) (lf 15637995657)) (node (lf 15638241445) (lf 108861718052886) (lf 15638241445) (lf 15638241445)) (lf 3408207))) (node (node (node (lf 2617368583) (lf 89620667678748) (lf 2617368583) (lf 2617368583)) (node (lf 16174817455) (lf 963865983540903982) (lf 16174817455) (lf 16174817455)) (node (lf 14295916691) (lf 1130504672680280102) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 8781478931584518651940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149538950201356) (lf 112163273293900) (lf 149538950201356) (lf 149538950201356)) (node (lf 31339772813337) (lf 8855446067257749012544) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509781) (lf 6789032397843495747592) (lf 123709622509781) (lf 123709622509781)) (lf 139104664527037)) (node (node (lf 13745439023113) (lf 8264961083723387158552) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 1130481580922486792) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 1466531) (lf 8855256897381701435422) (lf 1466531) (lf 1466531)) (node (lf 1044953874766004360) (lf 747682760227078164) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7986798631) (lf 9076626829067826954262) (lf 7986798631) (lf 7986798631)) (lf 3178841))) (node (node (node (lf 1677795335) (lf 86869874860062) (lf 1677795335) (lf 1677795335)) (node (lf 101716973740181) (lf 8265006135112823734324) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007239381) (lf 1130512370469748792) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175145169) (lf 7305793449980110340134) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980732527781374738436) (lf 14228676692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717040857240) (lf 8855446073854818779212) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635)) (lf 8389533793)) (node (node (lf 101715094462601) (lf 117657945423896) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 1130512367248523272) (lf 614467) (lf 614467)) (node (lf 827459) (lf 8781623034677966864398) (lf 827459) (lf 827459)) (lf 3359031)) (node (node (lf 1035927981531652258) (lf 10604232734) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551661581) (lf 1130504671606538262) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760168) (lf 101166210285606) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p24289 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c0fa47698ed21cee40b873a9dfb01ec77e4a3d827e15742624a3b94761c0c37e8a48947728ec37b8a3c82b305646c8816d1c3105660b581711b3105560ac801902a93e2e1738f869f133e247c58df50426386a7c5c217043237aa7c4cd0519f6085467b46b98ba2169c34285f9100a20ac41186b89f0f25741768a809f0b3e146cc8e1902c2370a7c2cf851b2205a46c44f8582de058c6dd4f8381d204727c0c52f0d5f13ac2b746ab8d5e16343554f7f8ae20f3c2b94423889a14c42114f7d8ba617fa7bdc6890b8e1aa27bcc2bd056e0cba7bbc36b05993dd607481529ee71ed441787be9ee31104224844715e13dbe3c7880e83c3074401a81e09edb03a409146c781260322361c6c30b261b1a2bbc0c9043a024c11c45758aee13ec2ba478190521e027b5c3830b8e0e6c29d84891d653da636086bf0596130a7b3c2c3098506d60cd81b49ecb1ea440fc82d103d3d8e13f811c9ec3077410e80289ebf0a940fa4f5d847619527adc01b0b413d662f083a386fa0e8a7abc37d00ce0e927aac267065d3d4e14d83029ea3076c2f785a09e9f196438f4f4d905a1c827a5c65910091f167a187c49e931e9c415871e9e8f006400f80c68f9f20a43e7468f8b421b5434785169e8b178c303439386f60e4a7a1c82b0f4d3d06281851508393c8e0e881e09e0f0dec2d483929c07089c1974b4d84ea16ac01c81e2968b16a42ff478385de1d94415878295c71a943724adf81d2047a3b9c36d0ee5102e0cb835f017e06fa0e5c19d0395101620284f50815254625887418e2e1d4a386cb430de62d2a385c70b15ca2b7c3798ae28e171c2c5a386f716891c2e37d870116991b9e29e86e6824f1b4c37286e70d1217042d041218242004409343ab83b2010c2e4828d03d907f6005870d0e15020603c8080819b20a43a04081870a12fc2f883aa800f015c02c805b00aa01fc04080071ac636fc70180530496076c78385ef1c6a03340fe49478b560782066c0cd027a25344a3864712a13c1e0298e0183b60802003c05700b201540298385000e2fe46a68db9049617d406683ab1e1615741b681ca8013076c7a04007870a035c02c805500a6001c0048d651c0a3d0c2fa8f071e150026003808100fe016402a8f431c02014c2fa8f3d1e163c8c1658d691ada35c433c85d10caa0eb43068d61001235aa7a1cf431aba094c7064f43849a092c6b6400781ae016402a8053000e3594702824b0e1f076c2fa8200800f016402a8053000e3d0c3878f3d1e4635a27a1c3b71c111c3e12583b71ad1001e040807f00b201543878e0100a6001c791cf0b0bea0e14783c0cd029e0eaa387c08100fe016402a8f070e1e3c8a7a0c2bf04053c1e1258007875a35840038f071ab60ffc1178d6a9e7f19e432b4f3d83b617a410046c585961b12137c26f065d3cee13382ce8f0b1d743c24f398dd619945a84f379056201279ac0e902ad1e1e40b87869e4b076c0fe4e018e1e0eb4700470f80a60ed470383b71c120e147928e0d0bda0eac25f870f0ba23842791c3ad1e453c9602983b71c12173c1c2870f075617c47088f2507fe001c705822f1bd11c3e1db8e090b52125c25f8e111e4a0fb41ff85ff0e1e382a799c4130cfa1152410c45b0a2d1cd679985fe800b00140008734902b20ac40a47138e262082799c75d100d3cc63fa87a28fc719fc131473582021cd426c475d905a1d72362c6890d891c3e405867d0e1e11543f1855f09b53cbe075832e8ec701341498122800f173c2d48007000217fc40781e10e2b1c543b1409d83420272122c249048a0cba004c3ff00113cb64058f17902e1f8a3a7cf170e9d3cae2178f298e321d52793c60d0ca13c962e880089e4735841258e009e4317cc101420583b6081278fc0ef02a13c7607481509e3711342b74eb98a6a3ae278cc34903653c5e41987f69e2b04640848028836714ec0d94f138a6e1232788c5f11e1f0e141d54f0d870a17d41d54ef983363be2785c1db0bea0812784c531089a1072783c5cf00113bde0cd8ef68f7b20cc3de4737902e1cda409c82510253c1634486a69ddf14c420e47359dde1cd2781c533068e3c0636986e69dff20b43ce4efd8bea080a77dc813104a1e7a3eac8330fa91f0639887f88e331c643e047178e2e1f62773c19b1dcd3be629f8ef7867e06d277ac7a30fea1d82779c4d91de31e74777c82d0fc13aee29f8eba8ef31de441487489d7b161c75e879a9dcf15047734009801200042d483931ddb17fc775c79d105a201a774c19d0342031a773c34d03693b962f586509dc716243604ee18b2616643284edf8b12162c3284edd83ba077c1974edb8da60d2c31c86e89d8f0d447634ed98e321cbc06f47478f261cc641787468e371c6c3984777905e1dda76bc3870712145a76ac45709613b4e1338ed184360d0c1974ecf832a14b40d44ecd81e605d2765c345021e3aca764c1b503620d140914ec784ca0ac23ffc11503251dce0ce813d0395196641587648caf195c2c886588197032c00b80cc8e3b1c743b947098e121ffc2c3477190321dc2762c0e9005107360ce81cc9d871e44760c8330e9d3afe41b87578ffa1d5a418c83310613af641587fe9d77066c0578eb9869206d275bc0df1d6b1d1c417872a8367066c08881b29d67066c0d9443d887a3ac65828437163d10f621e844315e9) (q (ReplayFast.packedGroup 6 0x3e6a813c6710af14096778838ea04714c420d4e7388523c3c2f68e72a04316a40fa501f853a055a80ecd8d1bd605bc6f94f5f806e3d7a80dc5b30729406673784a31ce9405e28385729cdb17542f08e6ca02b0cfc759501386d2071a808c7ad1e2e136a804c36d038d396e8048dee9b43395c6d08e5d1ff6396a527ca5f0262293a7eec5e51fb9403e13680f0a01b3e841d24dd7891a143420e4dcf8a0e15ba6e6c06d1065180e6ea8dcf1ba2375c6e685a900be206a300c5a9103515e630185790c01402e2ad81c8a01337cc2508db687d30fa404e4fd985460a946eb4fd787f20e4a698cd5b01a634c27d5ceeb1ed13e567b485a90076201c77f83949f17174c1d14f698b5217f27b1cf9d1f5d3d7e1fc8f069e9f3b848004ec981d23dd40ab8ec786da2b8e2ad81cc928f14d40d84833849a20be2f78e008dbf170436f473982c61ce239ec1630e7920ae2f98f68904f01647a7482583363b2240dc5d51ebd20662ec8faa8f0701643c1481780ce3f5a401c03f01151ff6034808a8feb0df47ca47f380ce3f623f8c3711f151fbe0758f6283a307444a347d18da62b8a0d4c195035106fe0cb81be83cb07440f241e383a2078a0d5c195035506960ca81a4834f06540d3438f86f60e3a1c8c37b07211e6616d8ec68383065c0e041bd832e06f20ddc197037507de0e981f6874b0df41d241f383a607ca378c6cf0de10e861be83a081cf1e6407347598f321d623a6c7990e991d0e3cc87428e671ff4399478f8ffa1f42393c78f0e4d1c463fa87108fcb1fd43f247af8fea1eba3dcc8190f711cbe40c872e8e0f20bc3834313905e0c4a3dac82f0f691a1e41986868f1320cc3c4477f90661dfa3f6c817104d1f2641287c8801720ac005468790361a1a2c3c8030b0d13e63f984f88fd71fb427c47e98fde13e23c4c7e909f11cce3f884f88e0f1fac27c43138f120c4a073c73301cd002e383800a8e231c4400550078bc2019c21383a29fab066c7ea4fdb80c23f6a7d7c0671f5d07862d881e09eb3019c7ac46e78da61b9a205c55508152d3610a8b4c9d73066c75c40f1833e03c20ffc1db03fd0fae1c383ea835f066c0d741b1833606c20dbc19b036d07b60ec81ec87370e0c1cd46158dae1852372c6d30dc91b8e36986e28dc31b4c370427183be09c2231c38908c507260ce81c8839f06740e741c7833a071a374c6d30dd13c8603b8f209f5b01dc7d64fc980e63f22785c07b1e153b6e29e8eda9f3f0c9c19082ce873f174c1be8f9b073d1e3622d84c0893b04dc014449b8a76048a0fac5d503a63d2c0fa42ab81d23e7a100c06d03b6092c10042a9866e0aa415583130f1a1e643f984d909ba127424d852109f13e360378f0e8f17197c2fc476989f20c4c3c587f08267018c0e981330ed23e3279bc03b1f21203e2e88f4b101d1d962e987651e6e3df2802ced104c53b4e1b58ed28f171ff43c5500384e6048a7e8c7f90acd3ef60368fbc8edb1e3c3b647a7841e3f423b2c1d306fa1d943d381f5074a0a7424b815685670acc19750018bd61afa7ffc06b02ae00440454ffd86e20bc27fdc03b168a3bac7c847d989f21f642584f5f841e3d7c7a5cf4b0bfd3fe6045800f01913c860ed82cb1e413e5e7cb85fc8407076c1018201056609127dec1db1f793fde3fc87cd905e1f327c8c37b0b523e427b7c0590bfe3dbc7f64ff58e8e0dca7f5c37d1fd53fce12586c69e1b01ec786439586f60e527f8c5a70bfd3fbe0e981f49fa3074c2ea8fd09f57074c7ed823d1f553bf60ed8efc9fdb00b40b680849fd712841d2482989f21f663ec88290fd93bf615f8efc9fd3025c28b4fe780ea3c3a7f2c5a71ef93ef62f98fbc9fc71b6c5a74f6f9ede1c9a416cf4d010904ce07281630265204641688108f07083415287831ebd3f86072816308da00ec0804fdf815e047a7eec6890d7d3f5e2508fd69fb7176421583a29faf0df41068fd6826b02dc09a4fd78bc23f5c7ecc2a31f5d3f3e3d3882b0fbe136224ac1db1df9124624884fd09291f9e0338fce8e7b0394236813309b21cf43c787e69faf3e741d24fd58a7606c232ac58b0ca93f4e2f286068e7300ec23680e5072a04cc3cd882b0e713f4615181f485130a2413f832e9f9f3ea47ce8f5f83a63d7a3cec79d08da20b43f084dc9f9b182430f4ebd8c123af27e5c4970d853f261258f3c9f8f16542cb80289f8b08ec0644f9d9f3a1eba7e1c05b1f51200641688010b0d380e3218b508dbf18ec36f8e028f47076c10147138e261e8a411c82b10453f0636d8b529f7f074c02c8f5f8bbe3d7a7dec2c104053eee1bd803107293cd60be8f349f7319cc2f186549e4f19cc7934fb78bd216e47dac67b0c0d3ece39887509e9b3d343ce4fb1806213227d7c1d30bc207d27d6c5e900113eae3d78f9d03e53ea61be85dd093e0e927d3c6850d753e9640685fe8bf717ec3b64fa3846208941974fa19dfe1ea27cfc28f02453e763fa876a9f331ebc7cc85f8896b141c20d44b3896a12cc28b4f9b9f2e17fa7ccc7f510193e5e7a1880489930dec2d9846b0729131e263850509913e462368394901f0ab47c845fb8f1e203c2fd4f958bba12ac1d24f939efa016c4068725810a0b563fa872485a70b4c18f82d4969b07445a6426b8d4e09ac3554f9183a63e327c7c00d02a53d3e0e9820d03e63d3c0424f8d8baa) (ReplayFast.packedGroup 6 0xd34372507d88ae134423b506d8a8241b283dc54120f513de2a0907c87df13dc1f784749fab04447ea507f82221232765c5351d9541f6087907b869a3aca20bc34d1dce105c37350798a663c0283bc5f303fd41d61a08cf0a0e70d047804ebf8aae0d8c35b8ebe9e3b0cec17c83788e3b01cc792424184821c74219476f857e01dc78e46918d221dba75fc1310de23afc0e0507180ee3c92820c52f208141be19f8378a0db0d34780506b869a06ca203c3e1080d41a62ac85729eef07e47bb506186964182833c507083d419629986e4a0c714d475c8eb3008e028c08180288f031e043a950618a66414282fc5ef03fd41763a687d2a0b73b9c2a082331e0141660878298a0af116c26150558ab2139c2b8505387c210ca6e7cdcf083d41463188f00a09f0a3c355504d8ab61dca253c0bf0aaa1b3c32384330f7e1f0c38c87070eb220d40e084a70de1412e35b8b3aa09303dc0d4504782363aca399c733106d41163e7847288f711ec28b50438a6a4052820c55909be15c281fc5e903fd1c7638e87c28f731ee43a54dd98a6a3bda68ac535036933c61b282f706f133b6397875480c73764031806700ca33b2031cdd91a2a018c6784dd980ae016402d8dd8a07b01642f080851e920e92189c17b1ee90a8615083129d8b01c4762503b8bc207ca3b4c4570ed11dbe07582708ec712143b14007800e0212189c3130ede090281cc03102e220b42644f91805a3fb47a68f90a03711c480d50378e321fa212bc07304ad40d62dd8132a0670b5440690318baa17fa817c5d5168940b64c389890de6262a815c02d1cd53e867d08f58a04316fc0994f97809a3e5a6eac5b71ba9407e2ae81cc8d1b1a341384e658b960144732501d9c023b4c3d1400980ee002280cc04d0b920a4c0f644bd897a3c3a808c5cb00a20e6a801c0310109118e32e857881db03b42314feb86ee0cba7f0c0e90516048a7ecc28d03d93e9616a8fa49faf08f46e84ef58b9e199c2128ef49f8b101c7d5c7b90fd13e5e2df8f27851607b2788c5b7072518562db8fd687cf0f9c30a478584ce0b42122c78505dd080e11582030b1207b413e8223048a0cbc15c8f248fc7088c197424f849e0dd43f14ef59f2e0e8a778c3931dd617f2764c0690126369a73bc03b04ea078a151c06305463fba73ac7cf0fd539ce2e481ec9be737cc4034e7184ce0dac1684e6f89f61312736c04300da399a38ac03d0b6e39ac13a87a50e2a078a735c46d072939a62db8f231dea0e52733c5e90b7e39963d18e011da607b2730c5cb03d9397e0b18e5b9b1612847e74e5780d605fc0454df9969a16ac39a4df780da022a6f9c75d03c537be08783450a7e3aca6eac03d072a078c23290029ba706140454dd18baa08440f94db780b208447f64da98cb2369c7d7801f203d369e2f080670cb23f140f9425784ae20ba6d1cfab1ebd002e0058d5a9b4316a46c6ca111ebd362e0328fea8d8b17cc3624d438e0e1fe2698c2670529303e77585789457201c2fc41359f423f6a005c135181e01846f88427001601b46f983d3079237d46f685d30b520e8c7a18805106617e43338df8929712241cd4135981e0e742668a2b001637c4213806d1a6220cc4018df902ba3f6c4a58d8d02f604d2515ca2b1bda0f2c6fa4a2b981e37c42e9842700c20e8c7a1880501fe28ac6984c138b2218ea607c00b00da37c46988def10660efc1d985f51bf237d46f68e010b9e10a433385a9047617e440288150c961824515c2331bed284677585f8929b119427947a79dbe3d123cec5e31e4d1cee1fb8f068017002c6ad405f89ba3bc41c8400b9bd2002c02f879c826719dc7a2405f87a637cc6f890070f5a3c5c3d3805f077e0f4c698803f100600640358db71cb6159426d84d702d2058c232846b1bd63634091828f1bf5017e1df83d31be6057480387b10eda1eb439d85e100be252c6c6818502f637ac6db8e5b054604ca4a5c7ad1e2e1ea477f803b08da13742228390901f16e430347a7879637b23cec00b077e37ba005c00b1ab5180e7d4849f2021002e6f4800b1cda37d46f88d311bde401c1198f431bee201407f42a98b4e17e209ace5b162904ce09a81f681ff169433685f8801737a40058d5a816b0ad40ab408f80c61e9a005c3bd026637cc0378df10c06002c0474091851e122a047c8031a61002e0bf81851bea05742ea837b00be074c6db8c13181e363401d8f3708da03943cd87a10016196439b8f170122023c05a8fe101fe0aa40fb4603876637b2099cdf50266083c6f545df8f3a3cda099c3b31be2177c099806f100637b46fa805f00de17545a28807100a3bfc32c8f5f03e608f46a186018bda3c3a099c3b300de0ef40bf8185026639bc7328dd3101e3c44738413380be3c440998e671cea375480c8da7055a1cf2099c5d5026616a47fd81f51b160ab46d441339ba239ac6d182ad094604ca2efc3bd1be637c41d983bd0bbe01bc78886010c060b4c4a58e571cc23974407c5a9101d252e7ec816912951806037860114223b24516894d09a628aa508d01d1299180602f84291ce63c3c2f885ed1cee39a43008e5e8bbf01bc788805f0766177c7308e751cd617548108ffb1fb205ec6d445df8766177c30182d3055a128c50845df8bbe017c1d983bd02f636841528ded204237d2814c52f09193e6e2e983a30b52))) (q (ReplayFast.packedGroup 6 0x1e2e2e7878a92f716d44bd4c6980b60e8a632c437211531862a88fce98bb0d1482c4c598696416a62bc3372091001e015800698ab083c8174c5380b23f5a30ac0350c291b4601e8e68833300ec73540b581de02d2073c19901cd1a1e368868696fb0ce45be4c5180e63fca626c03d1e2130ee033903a986700ec80d44bd8bda12f23b7c17d0edd0c4e0358312984314ec82346c589721b123fac0650fe930461b48ae283670cfc0d9468d850e1a324a5c5c712952fe61a0907897db15048404bdf86d242125eec55b09da15c25ecceb3036a024c78a4bcd8a4a03e419c81a896e314ac5b84bc18692418a5d5cbad1756145a4a8c95103792ebe0df8ced01c12e562a8812d03792e3e2ad85729713133c76a44f987c2148c27c4b85827a0db41664b7d8a5a06aa5bcc49f1aa52dd631c86e696e302840d54b6d806216a47c985d30b523df40188807100a3bfc7a1839509a2428a3f4c5551e5606ea185c30d06161fa23edc54d08ae1f6c2574279805e16ac7c9410188de09e4080468d81d61a325b2c0591ba12ac677f875d1ba9252e027894a8f1716943c54aaf80d603a40bd81568547362c7ce82a2954b04b409789e08c1b18342f6865092f709e40f1497780ce3bd240cceff1e0d1d8635988008e4b019c40c470f8bc2019c32c8f5d03e516e601e85b71e45144600e8f5a86530ca40b587250ec10ca62db8e76812330ec048870e86471bac5a0409181223edc117831b9822082460b40918cf616e4855831b01222d945b88979170a19ec2dc850b06460ca42888fd3098a0b5c5ca82ad09462abc3ce8b8f156218fc5524091863625dc048822f12f502464bc867b0b72067c2858511033a3f4c0be8b6d012200340a990bf098125de4bc867b12ee2db618d85b91fa62e545c2850b0a220ec43ce8b7d09820f0c5c7849f17022d862128b1492ef0c6c5b08979170a19ec2818511091a2de4236831b170a16e428585111fa62e54303879d0bce2e3c5be84c1093e1bac594470f987608bc387831b16d11c3e18d897716da1c3c0398b748e1f0c6c4bb8b6d0e1e2dd65e080d104662eba5b6c2171821293e3328b2e8e7b1cf45c48b71041e2dd24bdcbd916da2dc41038b7492f325e418d822f149e16e433d86070bd208cc5b490b712f5293e5278b6892f737c41048c6892ef25ec4bb8b8897832f3410b8bc092f30c6c5b4822f17b91cf639e897897bb0f345274bd997b2084c1068c4c97b331741048c50949f304410b8c3692f725ec638820918b125ee1088217189925e6642821118b925de5b8820b16d91cf610c820d18e11c3e0d0819d0496031235ec17b01150c6e387831b1f6e305a18dc31b1836081c35e470f8636306c61b82150d790c6e18d89770e1e076c856817f031606140cf81a101123f1c01487a3070a0a745fc8c2917b201946108c3309421cf2387c97706361c3c2dc80891f8e3ed24bbc08706351c3e62986bd845e304211ec23d0856293c4e8431b845e0c6c0cf819d17f201ac0a9815105860afc6088c530a1614441df83d309810c6e5f6803f06361834020804517ba42d428a8503083a2e746108c2d07f230fc3348b0486372fb400680410086011428585030d7a0c6c130825b1efe3804608870f07a6314a18dc00d007e01040218045216a2e7418d870f079e3ba462a8c2c8e1f2f6461085030a2212344bb8c33077211b40b18c2d12f611244bc431ba16a145418d83291e122f7a35ecbed008200fc0218045001a1c3c85a86bc8e1f06840ce825b018a315c1dc83bf0e1e0e9c629800a98af06740d080c512ee0f3c85946bd8b122fb401f8041008a098c35e863b1e822f761e783b912ef142c28881290986140c2468c29186630844bb8bd88d7b2fb40208043008a04a418d850b0646140c194830306020a6c35281fb05ae3dfc2f885e50d7a13cc5ee4bdf98ae17047a94bdd97ba2f7a62bc31b065218ec7a98013002a42241814bed8ffa2fb411990b298ab034c5de4c53982e082c61b4bed878a022c1e783d1077201b40488bdf045e2f762888503091a142c09484c317ba2fb4629897718ae082c65f4c53994e082c62a4bed98a6082c64b4bdd97da082c5ee4bdf8a22140c246850b0252130c6368c6518c22f7c4bbc4a108da058c4bb4f4d9e9a3fb2861c67f0c0d3f662e48fd88527122414950c1807e02c285fc5e70c0d42f67ec81ed0516123a85dc557037d42e62d282110bf942d685a867d21722da40348ee8a17330b485bc0d7173942d633e90b3985a2ef40698b9ca16301ec38750af87ea1e2281ec167094240f27dcc60d1f7142b60cf81a10706011401450ab8bd2181a854c4972145429e2f18650a14b0b544068b44a147016c1d2429385260492850c60d1ea102460cf819b0a06144408f80910239427602d82132139427e106909d82e202127e3c19f03423f1a84dca9521331bdc54b5095a12a078284bc3ff072542563b082d5000d3f3e09681ba8fa314e41a387d09ccb127c7e78fa88c5b17d403d8e648c4f189c31685a0a12714ec04d80930a2e0c740da50918a4241220a6cee7008e41ea0a4c149029a00a2847c5490d9e06542908706a11b0e0c1c3841aa117147420350898d421a8c2d0414f86da15740a781caa10f164c2c486ac827f157409f81c88fb710bc38c87daa10b157409f81caa1070db40a581c6a103) (q (ReplayFast.packedGroup 6 0x1b4c35140359eb60d0c5ba803503d23d6c09581cf04fe1b4c60d8ed3043e08cc7738ab506a242fa10fc03503d23d6c09581cf04fe1b4c60d8ed304ba087c76885b1068641ec14384ca843f3d6c836821e8b632bfc55944cb8a823b9c11986e883cb0d6c5d7403582563d6c36986d9068609cc131865d0c6218840f48625033a0794133832f1f4624d41118297039e387401a8d3483cb07a4095826303ca132c2d88a188c53204c40444cb8256098c0f481e5099616c65288f5b0c620d0c5ba906d217d132e52a84cb15363c4482c41e59fa618a450c40359bd600d42d881e50ebe204c2bd83ed07fe252c70946219eb6316409581e90c4a255c310821e9303149c199896381f206a24abc36d143229544ab907892bf082c6ff421f869e087a351cab71381189609581e90c4a2b82265ca1912c6338454d427f82562b820f4c12b034b0694570414182823dda0e7c62115c104ae12d8a3902560bcc7ad837504c21a8c0f4871d1e4a42ac03b81c704fe08bc0e7427f82560dd417981e90e3a3c9403b81c704c23d6c35190ab06861b8c14681ce83d304ac130837505e60be45388ab503e2195c60b8f5b06862dd43e881e90da638344c0822704660cbc69984cb04fe363c4af8641160602844e049818fa21b8c705828f0cc2363c4af898093a703e483e412b84b604aa4dec5950b3619420f4c34316ea1b4c0f44985802a009c08f412b825628e24b5c36906f104ae844812a92bf26f407c8b2a926b0d0c1978223052918a66aa8ab4899726144af898112d624d432081f101423512095c34302560de20f4c19b0a822fb4836862904661b7c14381b682573d6c4f487d104c20c7c1b2812b1e1641dc38e8f251e2207a403b8f89045e41cc27e84fb0996274c7f949e993d20da41308a3920be2ad41338f1f1709417e8428a7103e22d0c14e86c316962ce432086b71c22417c72746a386861a8c31a86e293d327a41a18cf1156907a62f481e893d327a44fa50d5863e0de24f4ca39169609841ad8b4314e207c44f450d38142069a868c50701460272867c33916e1432e865875292af28640f78a5506da2a6c0ff90770e3a3c9478885e900ee255c05d8ace9d9f0ce4767495188ae2542866c2670599432e0668176a19302ec6b850b7839601c40e6505b8116200c02081ae83d3181c1a181e89eb72d2485b8ae104c21c320f4c1e90b760a5a78fc2671e3e0b440e385f300e6380278fc19d04ce0d0c09e814b1eb63cf47c48223065e2dac60e82191871338604182e519f5255e670905b054e35c2095cab51aaa27d46ff81f112ae020c0958cfb1b7601ac78f8f5a9ff33fe4109820d1bd13fe667c820719ed2c663238b18963b190c58e4d5585ca260a6a7c0691ff133866708d4f043235527adc34300d63d6c04550c7842a37a27adc1e71eb541e64b19079153542b685b8ae0a10301ac0ab49e9816e27a432090810ea9427e03687a2a1130da41a18378a08f005c0584ed589a23b5281dd0771e163c9403b84c6a03b02e42aa8bae9eb7010414a4625a08e18864c182ed1471069684f81a48a230d1c37341a5834a0b645a58357043f189485f41cf93a63d6a0d2cb4b215a09745a590b70a2206941338631068e1b4c3128621033a04f45c2836d05a2076c19785f3043e407400e80732112073c27d86e88c4b42dc1a38b74834b03cc1a38357207643244df83331fea0692288d0b70da6432c86390b7068e432c13382990d461a843698b4b0a222dd4310c357137e29c458089f50666385c4f4457b8c4a15ec3104ab3956626f2865d0b7068e2d2c1ab903b16ea42fe4df8b01066642fa864cb75137e0284580509f821e427c83d8b48a18f0d1c7698b750a063c0430b8233218b02445ce89930142288a70bcfb316e12ade1998b03156e42fa57fc4551ee2385a559c33315662bfc1a890bf9fea2dc285cc0a11d6d42de84f8b488a23067409e8b8506da0cbc16885f3043e144470046e78c5e1b9a85ac33316e142ce5a590ad8df62d0a84fc6f71695425627e84c2a127060c0e5508b86aa39aa833c4fb20cd27a62ab89e8893b04ec24e50818ee2090a76cced90ea941fe1af81be8187067c1348ed08183030c060507985ca4162831c0b706be374282dcd5f0e3a37fa82cc1f11bfd412622786330d01411e06589d31abd40ee51c82e1156940be0e680931ea5406e03b8e009fe713cc6b389831fbf2ce42688b2c9faf1a9c14c4efb9df6187a083c107022e00a27e9cab505c6260a7e7c023018d3e562388f949f8f05240e546558b1219523cbc0471fbd030606080288e371c6c3cb4fb5844209627c6cd5d1ab6082c6b44f5d86aa02e45d74a5186a629427adcd5b1ad2085c1058ce31e223572528c35114a127a605b81be93a727a453080b913a527a605b80bb13d13d4e0e581cd00e20322761c8051e863f6a3f1cec306e509f61a1827d0fc53d06025839a9e2b0f7c7c683d49e2301b47924e77872e106a735c0b90aaa06fa734c27d04712f6629d8bd8880f10ec20343e7843e0f9a6eac4ef20fd37462a881be9aa71e441b94cbf86da0cba653c75909f12ade1a9835114e63b4c55b4c21868a308264bc1310aa206f2327c3451d651936326864f0b41040601c8100854717841514c858baa42e227ac19b21250fbe27a83ee98e3016484f4c6d806a42525c4c5451711) (ReplayFast.packedGroup 6 0x107411b841aa267144c280822f045a107a898c6090cbe187a897c22f196d44b61178c9aa2571db40fb4b4783b216fc5a351298dae17b433c8650a24f015c0b290029f2b321c63e8c8d17c619b47ca473b80621cea7a0c6d70daa0e147a051258c32000c40051238972448636a85f30d7d3f860268fe0a23f1b5488f45b18daa16c288fc5f1096e1afa88ec5a91f75446e3a681a68d531b5436986a8a2333bac8184fcb8e3e3d0c7e58dfe8d530a3435451178daa1afc3608497053a3d8e7b18dfea22b12e435f4b478dae1b541c28b46a2271b5c289832d0a1214046508c91070a1a3a416c82d1f7544460158f9302ba05c43b280d100e22f2a887c171186944360b8816b17d5442e2d28f92973700ac0168b9aa20f01c43b24f3f8b961b5436991068527014414945fb8bf63efa5e2c059100a203432c8f4305aa07cc1d2823b092e3cfc6458725178a01c46d486c702ba001c5d151098056169484b510789021a9a882c65f220708bc5c6510195720b8c57350ff82de136287ec17b1ed943ee2c486bea1f31b5c36a81d90706172c2d045ad8b5a11ac1fb838ea1ef16a42d38c9ea1eb113480850f386821b9286fc52f21bd43c62d48f7ca1df0cfc0d750ed893e177435d50eb87ee16bc1d18001072537a65958217042237a2187c0f9061e07a2874c55b06d2072a873c0310b5e0e52151c20705453d5e14e86591f5d37fe2f08f569bd737ac6ff820919f529be53783729a2f081c68b50e586be02dc2a58baea1c7156482b5025a04a1362870c33b052e0de286fc48b0a0a15c27d9c51b0a8a41f478fcff70acd39a61b48f1e864f0d0c1938e689d9f3b3c7d981bca1bb315c7d98b94a1b70d0437350d980e63cf2869c52b21a51d7e17c875e9bab14ec6ea4279842e09e284ec02f21392f7619f896a92f714bc5ee4039807225ea855c5bb2155424619b9090897b01e425e476580ce1d926d4c0711b51129e1b184a68e730dec39c50d78b8e0e6a865c3551729431603b8f74a0ff02dc83f4f418bea16822e1c4190b853b0e79084c0863f3b0c3c54297863e0c5414b4f0592a20c0273ec5410dd1397604c832e92a306744a846a58c621a9272acf05052d394e35b8adc9a3f0d941b38f0a9a1f2d042678b3692bf0a9450b447f92be37aa23dc47f08f5170e2e18f4099bb343c66e8d3701a2340266ec0d301aa3372688c74f0379343e6b28d2b01ae338a265cd111a3e343c10582170995347e6888219041e132a687cd0f0422394a688cd111a3e081c10984ca9a3f39f41048d1e9a23397472a820d1a2142fe85d897f099e25f2134d0bf15b903c6134810501e142fe2678ad69faf0a547eb50bb89a6135459344ad8a8a12b2859c019001a0492844c59f0b1e1ab24fbc35706aa27da842c2d906f138362818e0d012141e609689c1172941de09690ca9b0b04440db46a98b921aa2194c0310651360e29d81b482a301c40a9401f803e0542581cd830cd63612086c0a9021a06ba57fc06915fe031a1adc00f16050b76007800d018d0316021808a803f007c00c80c485630d6c16e82650561411e1ad82b09f8f154c05d9046836314fc08681b09e3f15747e34b1d806a2c745474c1785ce2b825bac0a1043e2dc258ecb750c710d761ae8b1c96eb2dd462c8c1696eb0cf460b8b7504b626fc5808a71066e02845b8874b0e5e3c7a4dac0f71369417e7948432a0b3027c773427b866209ea0d8c0ab03611a3e2f8868ea08f191c2194ff3801e007c0914fd386962dd270bce171cd53dde16d87e29eb70d2c1974f1f834a2c6a789c5c50c751de619b877903513876010801b01892ad65708e1d156935166a28ab49dc7165c2ce86509d6b007c00880b0982f1c345a44b1d8a9e305a58cc6411d7d26d607d89b494df1d1c0d4443387c210ec2194a6194c22c74539477981fa1de2530cb1914de18fc5304b198c822c62730c62f0dc1387616d8a8e9c3702e463046898d121b02709c52b080d383630b9072968f179c2d04b1d963a2d1a4b1c689210e1b02187c9630e91090e2df81ec847f090c187823e83530cdc29380fd0351382e020811c992f0d6c64b42718b121aa2077c0ef04e11e060288e60856304c42a882b10f0206f26c7c5bb0d511de63bc827a9aeb004400c808a9aab008400980b092bf257c70d4d47868e09fc1bc4d458d6e2ce269acd471a3a03446ba4d338bde1942352c3470d4a14e43744d1986c642ea686c66b171933b65c986db171933861d383dc997f0d441b94c5d819a1d4a626c4e108b6306e1cb8f12982f1adc3784b858296051c01447a38bde1e8a410c53710412cae6828cf9041633da581c00d01912bfe007808a956f1a2477186a69567118428b49e981e605ca4e0c75312c703340ba4295852a172414c495786da0b3a120c3610176191c2a9843b07c209024a8c267197d24d62a884d112a1202641b86f08ebf317418f8f1c8d4733b406c415180e2054231cd0b315c118961fb8c4c8c430da40e645b18be21b02265cd131a1a085468c42878a1e140424641cf81ae33920d2c43b025702ec06f403582563d6c369803504fe073c30b86310c7208cc13190c51da60694180427f868641ec14784ca843f3ad407141cf9eb60d0c5ba81ce83d3149c4b141cf825600d47ad8ae105b20d0c7808503039e0d5c85f403f900600fc82341cf9eb6)))) (q (q (ReplayFast.packedGroup 6 0x31e403385d30cb23d0c1d284970d860a747d784b9842206261e78b9280c7129462586990d523f0425c85c50312018c5f7418999321b0463980670bc2140428780f308e230cc249879b0cb23d0c0c48dff1eb217ac24b8ccd0d860a740fb8647166d1716360865d0d52174c87b85c518c6018c8928be08d831b542f982c10d81171632e86a921ee174c36a80630b8a37fc24b86bf0d8617ac14e8b551f5e084458645c5a1ee174c7cc44b98d321aa47e086d70daa14042878063092617142e98a4f0d7e1b0424b84b9053a0b045998067105637fc32987b1047644aa599cc6317c22ff461980652019293e7e0869900c6140428786a9092617142f985eb1666318c5f08c7708e2293a599c5eb0d321aa47e080630a02143c24985c521ee174c415829d0d86125c5998dfe90571aa45aa806721ee174c4158f8b16671ebc4068b3296ab43dc2e98659100a2cce2fc866b0cca451a415c0670d321aa487b85d31f5e07dc108882b161b17e44038eff142a30cc87e4a15879e2d8a415c643172219ac89e45c599322fbc61984710f3619647a181890b9a17cc2f58c73199a019c6ff8f59092e285436141898daa1afc3608497058237fc63940639f821b54793828b0312168c2c485c505fe1afc16182c1092e0f3c0318c991716332c63980311bfe1ea477f822d07260ffc5d840638ba61b5435f8497073a018c1d287af101a17e4686882b0cd631d2415c211222d1a662528fc1073a1b5428485010a1e330464a8cc90ba61aa42458cc70d3220ac5f58f270b121afc7b386c090570e7436a850f0a1220ac6378067186611c43cd86591e863d646ff84971e9e1b0c6628a15853a07dc32386431665206e4158c6e8d33197464a8cc10b52140428783db0756122c66385dd224a2faa2eec04305160614254cd75024512967e0839d142a197440d84a519822c341ed44a59036285432e85dd1f820df435483cf229e12945c58b930b5217e440388051dfe3d0c61987f516c62d9c79381891fc2119434c44a5942a206c252828b0312098418144a5942a206c8a786a908a617747e085010a1e124c2528ccf17de30cc3cd8f430fea428c6028497030613ca252c03100b61aa416c85dd086a1b2c2d49145100e20144068eff1e860b547dd83930fea428c7c5852307c212a42528bf120062d6c6198b550f121cfc0ba4b5b8d962d6c5fa878901f61fdc2b3803514152fc61088bf11866302c63c8009057e01dc2f7822f1e4a335c8a88cd497e308445eb8be100120afc03b85ef045e3c945f98bf122a308b41258fdb22122e628a7c3cf0d52114c32e85dd1f8232645bd90f70bf220147a187f52146300424b8183129a1aa47e08c9921ee177432e85f9100a3d0c3fa8c0103060f3c5bd90a3092e1964403881f193e1a1422985010a1e1a74139914f092613ca8a7c1831e4e162400482ff18c60a741088faea28b19742fc5125942230ca34cc5a90b12171400486991726335463c8fbb1dd6321234cc5a90d0a17e44038eff103e44741ca838f0d3244945c6513b900e1e2a5daccc3045a44ea40dca150cba17747e0839d228a2ed46608c830b52206c2fc8c6f100e201477f8f430fea300c03b83db018a05ec5f58c33229b331c143c5c9050d2ed65da8f68a293452450f4f699f8230e25dad145142a19742ee85a9176a3da42fc88071dfe0f3c5bb8031045e3c1c64483ff229708b45d14f6984320f3c5b54bb5948e177432e8f69100e3bfc37583cf045e19e45da8cd2a293286437a8a1ca28b28547e08c95228a1bac33c8c9ca28b326463e8a47043243f61e78b7a9e73318c63e881b80ce206a586c043192a16a42ee85010a1e0eac2458cc70bf2201c4028eff1e8630cc3fa8beb18060a2c87e4a159e723f043698b0d19323304666822f199634cc63983cf1716451450a86a91fc6333a50acc730d620c941958c87059e08341528a14a28b0f3c5c580310b5e451430d86db0726333c3cd86a90cb23efc6435145879e2e2c3698b530df22c74278898901062912586cf39161a331464e9145228f08bc66951458b52177433585f9100e3bfc1e78bb5972244241168bb49a671b5c6994b0d8bba1b5c32b8651047617bc5868805228a318c2d485f90cd608bc63a51458bba33b42fc8f7d0cd60844881913d845e0f3c6614b0d961a33b62d485a522592c367a187f50cb2177489e806710362d940fb8dff0d6e2c3402183cf1806395c6414b0d8a2614043698b7b16ee08bc11686a9171a10845ae8ced07fe2c3289ecc6f18c60f3c5b9822f045a31d45d0866b1422442279ccf3922793c9e0268f26a27f322410c8b8ca27b3f0489a86eb0cc22d4289ac22f19953f061e691350b7e1404287822f0cfe3d1430385e5227a0a1c2459141227e3f046508cdb199211ac5974fc18a120e7428785e50982450c7e08cc6a287127c59d51418a1e14042458509073a130466a8c9b198644e4726513f879a16fc89a822f0cfe3d1430385e50cc244f27dfc20d1f7d0a1e36a86d320320a1a89ecc9d198a334c66c80310b5e3f0c3d48eff0992066466b901917e544ee1ff8baaa26b0f442df839d0a1214042878b7b0cfe44d45c98607079a17942458b8709822e5c89cc46b226f127c59351358b7e1b543699019079a0a1e14386a69f831bac3698fc0883b144c280822f045a108220dc5130a02) (q (ReplayFast.packedGroup 6 0x3145e3828b0f5e203411780ff193503160b0850905de31f410c820f16f6318c034824b018a3c443b980ca85df17dc031839d05a30f6414ac0430ffa062c1ea428b80c2109c7c541618516058413bc22d17490586145816117ca406464f80631926106c369822f19360fec2524161851644b414582d11932174c0318c93073a0f541ec85c50b12172414a8ca102c2445c6314161993e32642d2866d0bfa202c3c380f31f7a448c84f8f9518020a7413b816105dd0a5614585c9193e16241688c990b4a174c0318c930cda17f44028f4301e6106c18e86d306561fd4324839f1802318c12b8009178e0a547ca842704ee281a2e2c2d100c60a2c64c85a50ba6324c33685fd100a106c36b86d50da61714650839f0c92318c4458f508c933d0c32c837d03a63ebc6ff86b50d6e1c24524861914510e7e2d285d3192619b42fe8805102a201c1be8c9d084a1824324839f110a1d822e2c28b05a232642d2806319261b5c36a81d9111616842f985eb18c625dc64e42d18b7e018c1458c930dae1b540ec85c505a2198c64e85e3137a1682168c2d1147d171636b86d505a1129636d8a2685a31814168428b894a018c14584d7845a2ea2145c4a500c608bc65b83ff051512e601b9096894b0a2c156c3f707f20ab218fc22d17650ab611682ac85a3222c2d042ad845e2eca153c4571cea41f2145c063050f106c512406380c613341438f690ba60a2c03184cd1f820e7487b82d1193e17fc4028f431b163004156846f17ca0a9c1ed42ad993e1334287850109160c7419583db00860a9c5f28e57055a31f2168cf690516018c5b685d305a211ac2368b9317ea0a9c5a28c0b100a3d0c6c542d180c61334287850109160a2c51842ad853209dc504428b80c613347e0839d07b6018c2668287051500160b7849f000a3992145cfc1051630e2153c06b02f60312145c063099a143c280848b0086174c87b828b193e0a9c6c58c0b1cae0a2c03185d3099a143c280848b21ee327c1538d8b1816010c646820f18f23c841178dcd19aa37dc1688cd6854f1ea43d78eff101a06645fa85dd191a083c63c822f1b9a33543c58cd68517018c266850f0a02122c1ce8509054e0ab418f81290942130c14580630ba6362c3d7880d0a1e0e7428484cd0252130c36a832506560b3436485eb094a083c645878b045e3222252cc5f18c611ac0c4431f855a0a9c03190f7099a143c280848b063e30641078c1c863f174c02180630dae129425c831f0bba2f5c79b8eff100e17e43c5865d1dca302225cc0431cad129672b8c00855b0a9c87b8063099a143c280848b055a1294235846f194230045f28f3902fe3f82252c2a7055a14241ce8063099a143c26085010916010c25291371cae3032252c509073a133428784c10a02122c2e28b27041e127c63d42ad80c6133428785d30a02122c6c587ad0fda0ab423584d6855b32846318685055a43b2153c06321ee174c266850f0a02122c25284b91b161eb43f684d708d611bc6508be50d0a43b414e82a7213e31f42c48f2689af1284284839d099a143c2608b26897314241ce8063099a143c280848b21ee129426080430972395c606849f05171b4c59f8b270d2e11ac2378a8d05162f9225cc509073a018c266850f0a02122c87b84a5098208bc6e684d722821ebc406878b09711716284839d099a143c2608c8f227231f226bc063099a14241ce850f098214042458043045e37348a08df705a212e666c913919390b4687b8043063a0cac3c5865f1fb61824403881105a205ec14c81ed0b1208b4100861f17320ffc5e342d1864a0cac1688bbb04963c42252c5d300c617cc79084a51b1637341008c091fb62eea252c50f073a142403184cd1e42130c7de85d30f5a1ebc78b880d0bf212e426b912d08d6129226bc5d30cbe135c2358dcd1939135e0c48c1c89733c8418f865f1b9a3022252c4a116521be426b431f845e301a0c4c1691cb5018e252806303123da425c8c95190633242e28219041e2e1c63785f3045e37341008cc3198a0c7c5e545c5990633245ac85a70ba60e7436a86cb0a12143c7f88807100a203477f86591e860b5461985c517d62e1c40d8067011e07d46ff8c0310570a7424b8aae897312e43ecc6d3148e2914362c6f50de628e42298a3e89730f3c0c48f690b4e174c03186d3045e44fc36d866b0bf22d3c403844f1dfe2c2425c8b7b07fe1b061168b5c89733da4031821918fa44248a54421947645221d2c6791a65062603184a51f8206246608c87199e33441d2842118e608341e78b8a88431b4c2e486d509710e960c48fc1045e332c64c85130a0208b45d8842107fe28920c4cced0312201c4068eff05aa45341d28c428b8b174c0188fbb224e428c634839308ae15341f085230fb10e960319019074a171463e8be5079e2dec34cc05b005a05ac04245c5a032172436a86d30d4e11941ca911d00762852270c5130a121404287822f176906268a685d300c606242ff83a5a03217242e98063094a1b5436984e1191e31f45f1803b0d4e11941ca879b1e861714362912117fe125c03283a48b8b317c10883cf16ed138610c820f1832172436a86d3079e2e5c25cc6a709c244820c4cc8d0bfe08640c44063894a3f0434c86a900c6333c66d85d321ee1b0463c85c5100a12e488b85fd0bd6199466b45c58d82) (ReplayFast.packedGroup 6 0x1e7c40981eb0cba198c0eb41eb8dae1b547e68cad0bc619dc46885a08117018c615816101160e9461c8c25000601bc21a841b0a02143c0ec83f7063e3d042e483bd091620cc66b81eb19890a5614a85ac863f310400183f70cda169418f8c1887e731e428086d30a1e122c637846b0db62bea18fc003086a106c2ea831f071f083c512431f83b21b5436b83850bda16842e4831f14223c1a18fc03b077a28441c7846507e611ac5fa85dd063d0fce64185dd17d50e96045800317162e445bd86c10cda16947af8eff100e17e42ea8b73055b01ec41942959dfe0a52045c08b045a169400182ad174a0fec177c78b0c5244c2156c5cf0b4a000c1fb913110220a5640380fe8117000c3318609193216bc1fb822d01162ec20f5c46b15f1000e031800303d60a541568ca907722e2a156cb4707a22dfa14ac1eb02c2018c36b86d50a021b4c28781d9052a3244654837b0b5e16fc1568f970d522f9c2498caf186611c43cd82ef0b421b6c48142ef8b9a178c2f285e9195a32c463386090d0a074c38442ad80c60c941958c7f055a17942f48cb118ce0b3c106895e855b018c63f85bf02c21b5c36a81d90b420ab40318c91083a08b444183ff174d0ab6031820d18ce3f241168bc901a22e9a14ac1eb168e30e20f5c1eb00060a5415642d180d61af2156c06318560ee48948b90852b07ac001816100c61b4c14a8cad055a0b443548caf0cf21b6c5208211074a319a168c06318fe086465686790da6290c3628a40855b19ac0b0429583d6000c8948c4083d7000c14a82c1055a173c0b0865f05a244ec77f82ef076a05842d2806303b20c7c10c85fd100a203432c82d503d6327c2e48f4122263efc63141eb8b4a00c425c8f0709c200c479b8c7103d608b45db41eb83b2172480c81ea863f31f46418c8d1e6e40645f142ef8006058414a865f0b9e0ab4168913b1dfe0bbc18f8c7d1f62320a18fc6d304321b6c52242ef80060ed416042d182c216945158b7b02c2169477f831e852b0b0415685cf02c2197c2d282d1100e201477f8659052a0bbc5bd831f89721b02177ceff02c216941778c5307e50bbe0b08eff07fa1aa42e785a5063e135c0e9821100b22d947f7829d05dd135e6318bc3097201d43638ba087fb169411d8b6507e7318c25c822d17410c7e2d28c79063e0cb611d8b64863f327c5e984b900ea1b1c5db42ef8476173c30485b11dfe1694177868511122002177cca117aa12e403a86c717710b460b085a50bf10b060318c2a855b05842d28063077232443c588071dfe12e41168ba6852b142428785f5092a01ec77e82c11e1e0ed426241eb9e822f820ebd0a71959075626481879dd62d120b0c22f1879000e8978c9300c6328c5a38cb50b520c7c0018c8100c6328c5a38cb5192616a436b85ed02c2061c32e8653045a09345d48c6b223212e20c3c06319462d1c65a80031902058464985a905de15e2001c06319462d1c65a81871976324c5ab86cb03d631ac24a807b053a0b0465e8003106632e2001c5d10d0a16a41bd86090cbe1e2c35c8807100a1bbc37688111dfe200441191310c3a075400181d70d760fcc1fe86dd0ed20e520f5c0631946061c65d8c93052a07ac16882ac863f32e4177878a85a32d1c65a85a905a20bbe4038eff0972135a168d03104222e0c0378dd2855b0a545a38cb50baa16a45f48c331dfe201c2fc878b0cba3b7c65c4295968e32d42ea81d30b520dec1c286d70a261b5419685090a0207643478f270b4232f45f485ed0d0a30cc75e8cb8830f018c6518b47196a0e1464986d70a261b5419685090a0207642e490191e821a3c2d08be90b9a17b465c865f0d5232f463585a91902083c2fd8ffb17060ef465941618432083c5c18dcd18d5031630c870881173bec25c40638116018c617408b8dae0bbc04585e30cee1942045c0c5055a0bbc06280630836058404585c51996061c1298656830f34cc63985af179e401c11687a917623bfc25c408b82c20bbc031839d0dae1b5418e86d306560f541ec804305a2094c14a80690ca6022c2c484ef030e3f5c0f642d180c6058420d867115e608b4213831f17310586168865d05de03140b08063073a1b5c1c884a50ce61ad41168ba10422083c5ae829517451ad61168b988ce716a42e98f99051512961168bb085a3197417780c502c2018c1ce86d701a608bc1c8831f19962f3c63985af0972094c033879b1e8637fc24b865b0bd633443fa8fa9180a33041688c73064a0cac64382cf041a2e2c0c08ffe863f0c7c0624391849a17bc32d431f8ba63682177cc4100c6031420d84250722129417785c51996199c57980630836031421284a505de17141fc831e8b8b1b5c3698f12894b08bc031841b018a1a041c8c4250dae1b540ec85bf094a16fc21286d70daa1b4c2f486050c760bbc63a8f590f523bfc1168bb3006e0fe41c8839308ca16cc3538cd485df0fdc3318af2818b018c20d86d70daa1b4c0ec8c93018a32642df85c5193618ec3398c9d084a23bc17745c5818a32640318c930dae171432e8663214e32722e2c06319261ad464e84250b891ad60628c990b7e018c649841b0dae1b540ec85e30b4208b45d283fb0cee23422e2c0c5193216fc0318c9308361b5c36a81d9073e09de1fd8276894b23bc2d0439f95e62314177c6050b4103160318c930ba6))) (q (q (ReplayFast.packedGroup 6 0xa1a14ccb87198232942e2910d005a08648858cc2850f031480c81eb17d6000c3c0828d19060f141e183ad170e3304652910d005a086402d808505aa203423184548217000c3c080c5051a406436a831d0da60cac7eb40c583d6000c2e585010da6143c0628f27091e40441e18413089e30e41438cc70216330a143c00303d603142e58f270a02143c24783c5078640441f684150826113c61c83ad07060a1c5c991030da6042a143cb9b0dae1b541438cd5195e2fd42d2816d1f26084463c8f5105de335a143c6d3187a042e3358fe2818b07ac00190f90b9a1e0413985cb0706031480883c507860eb420a844f0216321c6608b8b176205c4015828718e6083463888270e4608ec3c38ffd04c50a1e6548cc10dae1b54284850f1ea217cc66684c119a2127c191410b80060314808844f07da0eb41e290f503d643e42e583830dae1b54284850f02162ddc5c38b7f22060a1c1078b731ea217cc5c884c1172e44148a142879726169c5c385cd0a12143c7f88287100e17ac40891311721042e00190f903d603141d69011082a104c227810b04321f62143c4c1146228d42678a38821714242878c8318fe2e8c644802b0216323c260849f0cd62cea062c1eb000643e42e6878104e611941e283c3075a03145bb8c871906323463f85a700b60e7c64785f318be08447f288051e862f146c58bfe821717342f585f31916317c3c58211178a40f45ff40c580060eb41e183c5063a1e0419582990216045423281eb21f2173406285eb0be608b414382c117262e1c5bf8b9116e6169c0c4820f0e4a2d9c8838b5e858308642f9894f02e205946638ca518de2eb460185a722210a1e00190f90be607ac6608b8b18e605c4106894e818b000c1d683c3078a1e0418e832b053204540f580c50a12143c2608cc1171632a46688171093e25fa062c1eb00061e041cb83ad078a0c741958299022a11940628219221e253a062c50903d6143c260800321f217343c082730da6440c5c98b97170e2dfc2d2868506fa127c34e8afd120e2cfc062881c83d7000c1e08063050e07ac65d42879e7e000a0f5c1eb00061e0418e832b0d260a64241828683d7018c00185cb07061b5c36a81eb1ea20e3c1608cb907221e2c89743918582018c0018781051a32ec1c790f903d617cc65e85a70d0a09cc403881f0d3a1194143438f800643e40f585e9187107ae0f580030f020a341c78c390782000c117806321f217343c082730da632ec6359133196e32f42d3868507920ebc8088b8319461194108869d0c9220721c7c3c7000507ae00190f90bca30e400190f90bd617940f582c18782000a0f5c003045e018c3698c6b197244cc65b865f079240445c184eb042207ac160427794861bd4520406380060e3c1e4839100c6000c87c8277074e17cc1fe8a2f000643e41d385eb0be2018c1178cab084a334a1d3c00321f2142428783f3083628d41d384c088370fcc001838f00c61424287841b045e0ecc6558cd309822d8220dc2770722018c00190f90bde0ff61178c75041e32221f9c3f308360ff21f9c063045e330a13bc3f3071e000c2e585010a1e0eac13b441b871e0ecc00143fd80c608bc655849f1c990fce21a828700050e7e3428fa91eca1a721c8c38f00c6000c1e59134871f018c116822f171a035c5d9431f8d6e291a0b0c71f1eae3f2a031c063086a000c87c85cb0dae1b540ec822d226605841e58b470bc62dfc5ae8b9107f6198c212839e82c3000c21a91332022142428086af086a44cc0b0866f03af3ac45a141618006018c0b083c916d5058621a86170dae05841c8868082c310d4001861721f205842f5868082c3000c21a913320220c7c0b0822d0a261424280850f0ada075c1fd8ba717622e845dc8bab1746083c3f341d7960210fc57a4161800610d48999011045a018c2e581d91e820ebc1d98b73063e2d745c58b7707f60e3a031c617086a000c87c807d03ae018c30283dd0bda1a02031c1d700fa10d4001878104e643e48999011063e018c33183f307ba17b40b043f38bc617942f48cd9198a322c63b83a582e21e0a031c1d7086a44cc28485010ade018a18fc0030b960144280850f217909de793848e83af10d400190f90da60f1c0eb85ef04ee08b4899901109d61204337831f074a08447f18c78874b19bc3698bb1199e0fec36d8b06863f1b4c160ca4314821bd451b4277800610d413b84eb050f44cc8084277800643e40eb85ef078e07ae3698261183230e4108842083af000c1e38617086a44cc80884eb02c21a0403141618cda198c66640638da62d3c21e870c8007076400184350836018c03e82c1168e05840eb90b10bea125403d8f41053a168c2e4883304963c3c1ef8497096e13a40f5827701aa2f1a13bc3f70e761e6c77f8823100e09dc1438cd708522f4a143c287085233642e88fa6850f1e2c5e842779442020c4b441eb9932333c6668bcf19a20dec01883f7072618242eb84290d0a3cc4460858683af075c1608b4700c6000c06b84a483af0584031800303ae318c1088277000610d414341d78006058433682c100c610d420d83f70e763bfc4038c8503ae086462f86a901fe174463d911f07e5075e0318161000619b4607873a8117199c2fc40638116018c5a38c910b7e000c21a841b0dae0764117822d19562e9c2d783f70972) (ReplayFast.packedGroup 6 0x1a7404282df1be640c234ec5ab1f4919d62ea85ab04263d2a32dc04d1ccd180e02181ec8bcb3d3481545dd805e015c042459b81d205ec0208ab088c71aac7bd848c87e7000c60a439180b6180a1c7c0030422085c627432b86560e3c534863f14d90e3e323864316790cae58b8a5f0c822c4a166c6d5064a0cac16782cd0bca44521c3c45b09be122a0d3c0f9034d0e166dd8cfb02be36421c1c94f141a0ba450d42b987220e3a09ec0111f1d009e58586fd158d005600a80271225033e2558e30804f1ae42cd401d86da04f417a8784802b007400a40238f9e1eda00ec4f10705005606780150d7a244a00ac383019e007401183f3070e00542b480c70cb64184231401587e614cc369838305720e1400e85dd1dae15cc6148c3f09d61134774801508562ef200ac027002a047c01180b1109a238441c869d118916b676090ca890b12145f6432984260ca22cfc5010a1215ca1f9c0cf07e5166e06788b48b2b424c4b540cf84c2033a070c08301c112961b284a48b1f0bcc79d44a585e61e12210c363172908f60418bae840b02d419740cf819e244c48e86f91259033e1c180cf0ad614d4299852f003a008c2d6825f019213c4477885911fe163c2cd40cf87061ad42ac8675084200141c38205019e0bcc2759088819f16542cf86bf05720e142528e3f1c72393c0678669084a097c47442058d6a15642108341070e16542cf837906ce0d9436484a5019f009c00e815b0b2a081401180cf05720e146e58e391c9e35c411e8e108d6b15cc33ac42117f21b4c1c182b90ad23b5c706867d079a30fc61b8665110d10862d6845311de108432dc58f05720e147178d63085238d22cdc38508ca20f407c89851b2910865c784208b1f0ae42c78427084a35b22c7cd65057210ac71e44a5913a24b435b890a8573166c2ca89bd0d6a0ae436c84a485730ae4493441b86da072a15cc2b9137a19d483642b98cb6244c4de82b908a219d420d44a5894a163c45f44a58dee22d21f9c58f11690ae64de82b90b36165435a42b98cb6244c1c182b907e6212c29384eb11910fce15c865b12260e0c295852309d621421f7c8291da90ae645a865b1226005401180b107de0fcc15c88df0142218a1f9c8d5087623ba1f7c4a50cb6244c1c184f1107a196c36088d506662dc43a287490f9e065436789130706133427283f3121603e42a7845707de1e22360c84b08762132252c023002a02c432d89130dee0ae432d8913137a129483088d8894b196c48989bd0142129215cc3831a6e15ac2b48b9d0571196e32d86bd916a1ae637e892c8cb7166c2ca865b04be26f235ac25f0cb51abe17c896a8d530fe41fb8d3c8d3b028407c8d2e8d1f2fb4242907a8d0b3b640df466f8a4219ba187c333061d1a066a185668cf30d2c7804673841237c2317c62f20d919be2b387c1212119463a785668c930bcc1bc463b869618c437146298696414230ec35306e518660d4905d08ed17ee0b08d988be718c483945ed8aaa065c22b8ca7219517ae318906c836f0d340db45dd8da6066c2a08ed68baf0d9416645c988661ef43a245b19ff237aa2c7c92d0dee249a252d06110b90e0e2e283828713142c2b843878a661b4c1c383890949160e05c8d6c894f0f8421d84a687070e0c2c785950c0d143e2ac84c0870716c42e4838507060f6c1ea844d0bba24742cd858f0c7610d403e8595003a008c28785350ae2194423185430ab6031c2eb86f30b05143e2cd858f0c76005401180b10bd6228445c850f108d17ae38088d910ba028469e866b1a7517762e485dd123912960ce84a48bbb17241c1838507aa14cc21a83db00fa16c423185710a86156c2eb86fb1169175e45f8f5d110117261c2838308a60f522d8c5b10b8b114c2ba45b18b62156c2b885330b5b16b449345b18046007406385950b622fe4117825b1c0223bc43b888b01723e322d8c023003a15bc06389bd0b36163c31d85830b5b2474379892c8b0724c443d891f11e618fc05c8b028adf11342ba450f8142186c69e44e183d6370a261c5590985135e1b4901e8973156c25bc5350ae112962ad8516892713ec759446391d223dc37d88a4884300747e7441d8c7e38f220dc53121190ff605c8d1887e7244c27588fe874f1d243e7847485732e7c76b42b385720aca1cfc8071022207c30f85830d390e4607d80f713210e3e504898f01f22522191c057005e0594109808485df156c2b84299867e2f62143c5af097107ae0f58dbf094638e20f5c4a1093e372a0b0c10b1b2611ac6ce410b88de11b471540c59f421892031c03d0729001629990f28007018c6178003075a0a1c14c816103d6042c0018781018a0a3480c90f90daa0c74369832b1fae09cc3698465000a28e4160ca470dea2912002c219041e2d8c5bf8b73000a17cc5cb429980060f0c61c416180061e04062828d050e05841e18c86850f0f14001416180061e04062828d02c20eb463f4161818a40640018781051a2f8c5bb802d021605b42e583830dae1b5402d8161191e3f0c73287b10f5e1194393880d202236dc042841318be44fc7a8878b19150586062901900061e041468be30216058487c41eb83d60a1a0b0c5f318be36dc1088160850f142428085708217042c226810b018a40640f58beb00061e041468c83078a0f0c1d684530531042e001810b072e)) (q (ReplayFast.packedGroup 6 0x392c2d28d9f0ba60f1471f866d04ae38841d58e5108de0e7c15442578cda174c2d28c45189205bc2fc8807100a202c40886591e861e1c30f857b1f9a0a2c3058e4f1ae2095c708820f1f5e0bc414f833505410fee1fd8881878a38fa43ec0c90386397243dc0d51ae11c3638688778796342a386c70d10bf01f41e186ca8fdb35c411680d11a811c366cf87ed001a01a403a80731a1638e4708802d0e1a37f412183c71c8e217c1278f491bfd1fb63f68dfd0796342c116882b9a820f0c40ac0d71c7d093e1168d41188e31c471080d704fa093c71f47ed8fda3f2470847ed82ae0f0c71f470d8796342c104802f00e201d46e58e39207a0f1c723415783a2392c1e58d0b04120ec471c8157092e37fc3d8876d1876035c11d86c71a81055e0e88e4b0796342c104802f076238e41e38e47207a372c3868d9f01d201646238c4b0fda1c7c06b80851a82057442e82311eea055c1b68edc8fdb074472583cb1a16082401783b11c720f1c723903d1b9619647a18da71b5230ec7ac809302ba08ec2128d411c9e31b47dc8e4c8e1b074472583cb1a16082472380590b7a3fb438f8f431eb210940998e4e83a31c346a082331c9a19b40e88d0b041617542d585fd100a3b243c5c3b31c7107463868d4104663934336820b005e3214403875d03a11c3638680d71a151c3602283b307921ff4723820b1c7210d43868e2102fe131c0f585750aca28ca386c20b0baa0a8c6fc8d9f02f6372a2cdc5e100ce166c3b387a91fde20ac6ff464b8432342a214cdcd1c9e173c71082151bfa08bc726865f08520f241de83cf1c5a38e471f84250e1a201c4028eff1e8643aa214c2151bfa08bc7268dcd1c9e08041e2822d0f1638fc6a0880707f620443f642019c8e38b41008e390ba610a47088dcd1c9e192c71082151bfa08bc726878b100e201477f8f431e6e362c6cf86db1b95192e6e68e4f0ba6192c0208d9f1e6e1e6c7a18d8b1fb6372c6b8824b0469192e6fb8e5702ba06146e58e5b08da367a214c5d30416083c6fe8e21008608bc72b8e4d1b96362c3d48eff050e0a561168d4084030ee471f82011c221754105820f1bfa388411783ab1c9a0a54728420180de16a46e685f52162393c100823b0cce173c6b88d8d0bf210a46a08807100a200c77f88151e6e192c6cf8609030a39347108237042a37f2439c5d321e23fec4028d9f1e8621be36d8d8b1b95218e06b83291a821b8c6cf485f80e201d40f5485d82da059c6cf86e31b95214e1a68e7c909b0bdc361482d806220b241eca47148a1bdc50d481d8a6e20f2364c4cf0d9108a600182288c5b000c31641a78a4e069a32dc0030cb51fb62d291308db70104168427584ea1b6a2c7c3650b1d0e1e29783868ca705f47f0440f800639b204bc40f012d180e2df860287cf18ac1f3459d80062dba2cbc00318b509f6001827c8407000c1014583947e1be4523427b8da63d6a0efc6f3125107761aa8f77192d006e00d81df03ba3b9c42686310fd908e616d826504f5077611c81df03ba160a11cc01b121d077640e81dd03b20d2c318823883bf09840ef45038a8217ca0efc50304ea0d9c447801b03be140c58e8ee7013e165c42380b70eaa1cbc42980de8a07096c00d8b1d03be140c2cbc87d0df221ba281c1df10ba16742cb86531c3a02dc6b68503103a34ac050885f0df23f4c46d485f9fa6233242ec8910df22232426d06d10391fb658e85838b06213445545838e0a1be445d40c7866e2dc2010c447217242d200dd06110ba3b8c494801b0042031c47588730fda160a42ec85d03bf067436981de90bb22c449486fb1231214e224843f11c9210e05b8ed88a07210c429864110bd0e26281838890b3115c07e485184162dca426c6fd124106de2a081b69097191c05f8ebe908f152c83f483d889e39da0efc36906823b72012c1db003600940ef815312ae055a41cc5311b9d20a66f48b2b1c1208246fa48278d6e411a372c551025a1b92400c1970aaa200240ecfd31aa9206e29184a690030f847e2427583361b4c1a68edc848b09d45a6816f04891fd649186f712511fb6475863f12311fa667581691a0519ce3398e04887310e482947e786620b9c1b940b1802e0034058420586d2156c85b90e9033a1b4c1a08bf906f2089c10245c98b922dc23ecc36f0ed1129e0cb84a68f0b0cfc29a8d150f0a3aca3e2c1cd216e1af23c2d0e90dc630423a7d07d0e9e2e523c1c4cf08ae159c7fb84768ed3156c571801503951b961aa89c1037918661a386e481fb149c07e86188ec304b449a474f8f9e1d4a11ac2bf1e2108a61148235065d1c9639286f30df62872392ca490e02287a150cfaf054230ea391c089010e00a2386c5d30b5217e2377c44b0f8a3e2a376c5a900b2084481990028dc7024c02380148dbb073418a81b48db714cc2ad834d1d6634540a68ae30396024c00a40638b6e11b403146cb9c7e35c406a8d0a8d93115c2a284ae8c1f02e41f0843b0fd10fae2a58d110acd0ace2f7824d056607fa04bc60f012e0faa00ac0151d890a6600a82988d8b00547344107802a041a360c0151709127600a849c8183005406046bd802a2f6235cc01521411ad600a8bc08c9b00543264149802a0522313c0150c4d1a7600a8f60824f005409345a1802a1682014c015005119d62ea80590b56084c01786751fde) (ReplayFast.packedGroup 6 0x38b41e88d0b079a0edc7238e3903d6016c7d6901b1c42023c81c8e510b76430a016c02f005a014c1e88d0a80a700ac7168fad1b9601443d08f170cfe0f348558e471ca2059c23584d880a319fc0158e2d079a42ac7238fb11ca100b60158e2d005e3e5c6fe8e3f00a2436479e90b11ae2014c0168e3880a338fc0158e2d005e3e5c6fe803d1f5a372c0258d0b07a6061472383bf1c7201947e48d71084e0e843d48eff09923944855828f04be0c0a025c051009500be017808b1c720edc019408b805e342c71085e9073a022c86c8f3d203607fc6b88dcb2106059436583cd0322131c4aa893f017e25c2045cfc9005e35c404586ca811f311c62582131bfa0134121824905063b42045c02f1a16016c710802b1c5a0f34723808b07421ea43d88eff0e4e3ec484e8e51203237f2045c42b049a393a017c6db188e103c6fe8dcb07a20efc71f8e3900ca00bc025cfc91ae100be0158e2d005b109c1d087a91dfe18947db8e4c805700b4725802b10ed00b60158d0b005a1b6c0158d0b078a38fc0178e39009637f407f87af101a16ac2e9808f1c2237340458e4e811f00bc0158d0b0792391c0f58dcb01fe1ebc40687b10eda012c6fe8e39005a082c0478f631fca388414e8e51030a0a3c17f40ff8056342c1e48e47005e38e42e9886f0059012e0178e390ba600ac68583c91c8e012c6e58d8b0f5e20341e28e3f01fe0a82025c02b1a1600b402782d0805f00ac1d98d0a805700b40158e4b005e37f40258dcb03b2047c6b886e31055047e0158e4b0786014606a8e3e809700b40158e4b078e391c0178dfd1f2e388462380511c72205c708804b0cb5014601583b11c9500ce7e486ca805f00bc0158e4b078e391c1d88e39078638fc0198e11041240f46e580d51ae201c40ab40338056392c7e4885e805700b40158e1103a238e42e980331296394402883c11c8e047c6fe821704f23f940b88167100a38846e58f4300ee0afc8548f34823f00b401980510782391c0158e1103a238e42e985cb03863c9c80880771c4211940c48dca80a3014471f40338056384403e8033038601cc36540518056384406a8d7100e6070a019c02d078210542098e471a8239340198dfd042e31b40ae816703b6372a019c411082a0f041cc83970056384403e802d009e070c793801900ee0644412811e805700b42ea8211005600cc390871f0eba3d0c028839703e60f041d684150826391c71c8d411c9a362c0f08dcb0ca637f20f9c051073200ac01681f51e4e37f2028c03305aa2034108802d129639442d3903080670164108807d005a00cc6fe85ab005e02140ae805107820eb47238e3902ce372c07481db129639447f288050eca19647a1807116ca43247c541db81d2013c1cb84150822209456f4033805600cc016402b8422388433a8dfd03b600ac14a41db8baa00b438f82d50cb220340478ff11b963944074894b1d760a4a015c02b01ae31c471f83c11c8d070e016804f188e070c10c82171c42080c6fe41c3838620cc72741c383a238e42e981db00fa17dc016804f188e091472383dd03e638841018dfd04ae35040e18dcb02ce362c7a485dc8387076c016804f01d21dbc15f8f250182070a12bc2451c8e00b420a894b1ca23f9413c880510ba3d0c7ed8d70848b016c0168483078238fc77a80d70b4a35042e18e4c83e705c413c8dfd045a08bc6a08e4d0056442a0e8c3ad1c7e03546b8824b2161014671f81d10d9500ce2e58f26805b014471c80331c4200b43868e4b1b3e0f241e08d0b1c7e086434c82d5101a409a028c3af005900ce3868e4b006600e62e9828b1c7100ce0168c47006638441e48d0b007237f40288203009708b403981c31a8100e601680331c220f24685870d1c9616ac10b80391066393c1d783c11c7238fc02d8ef4807300b40398d7101aa0912019c033009635040f98d0b007200b2122c3c11c7d00ce0f98d0b005a00cc6a0803987822052019c0331bfa1c34725820b03e6342c2d58d9f048a394439a8038848b1c34725802d0b8e12041cd841503eb38fc0e8887a83e70f2401641c381a235c2019c02d0e1a392c0198211038500ce02885cb188e07b413e822d1a823f64728802d0e1a392c6cf803303870f2468540338b4e016401985ff03ea2014406829d0cb20b540f9808501a208ec0ae815f1ae2372c0e1801e805b1c347258d9f188e391c12b8d0b005a38e41228e2105160aa46fe80511fb218b47288e110b4e08447b742a98e1a392c0168e390516391c12b8d0b1b3e16ac10b82a91ede3842154c257005a38e485883ad04961b2a145c5d50b9e38441568e4e848b00b471c870d1c96391c12b8d0b1b3e08641458dfd0cea37e41228e110b9e0a74727824d1e150a2e3868e4b1c8e095c6858219005a38e46cf8c470c5a38446db82d5101a15e41d686711c7d00b66cf8e4704ae342c0b6870d1c9600b42e9828b1c4208646fc8f931bfa1694150c22f1c990a2e3868e4b0ba6367c72382571a1605b40168c47051637f40288fd91ca2169c2378f931cbe08446e58e1100ee080a145c16d04f1095e72382571bfa0ecc71c870d1c96174c2d58d9f0516388415087af101a17fc2fc820b1c223734727866711010a863868e4b0ba601146c58e571b950a2e10a8df884af391c3c5822f1c9a172c1168d4107f601140f682730e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x142021c0391c9a012470880431c9e004c725802b1c5a01b40258dfd042a388410083bd079e062c71c8e3f100610946a0861501a61e6c6b88f4304963e2c11a80651b95012e01c82a08093004c0248e4a8087004c72580431c22012610580508087004c725822f1b9a37f410b8d0a807300ac0098e4b00723844108820b041e342c6fe8e210402010c0c583cf0ffa38fc6b880d3052900e60158e2d0026392c2d4804b007200546fe82171a1608040368dcd0316200c1e78e4f1a8238fc32f8d8c8073012c0158e2d0026392c2d48c47007220cc72785cf0cbe080c0248d4114220a1a025c0131c963884214864a8073004c725802b1c5a311c625807300da01ec6b88d0b1c720864710822b045a088c6a082b300a60a1a016c05900ae384477e8dca802b004c01c8e4a802700b4708804b1bfa004c685805d1b3e010400a81850ffa35c40158e2d07a20efc71f8e39200e109c3d480c51dfe393430a8024802b01746cf804b1bfa004c685802d1c2200ac7168e21040e005472383bf1c720a8c2cd8dca80bb00b4708804b1bfa004c685802b1c5a017471082070e2a022a02ec02d1c22012c6fe80131a1600ac71680151c8e018c3cd8f4307a20efc71f8e39200e37fc7ac8d71092e07ac212806902fe393c72b8d751ffe054c129800f057607147a9404b8026342c025808a80a704d4727404b8026342c1df8e39008600b4708802b1c5a0f4471f804b1f2e0eac6cf8e5118661e6c7a18dff200e07ac6b8817f0ff9012e26680131a160efc71c802d1c2200ac7168e210096125c2638dff0f5a3c5c02986db1b3d014e23690fe8097004c68583d10096367c710816f1c7e00ac716846d007608b411786a90aca017a025ce21005a38440098d0b077e38e42f08603068600ac7168c4b2032394423581891b962abc1898f9f12a1005600983d31a15004e0168e11005638b400a804b0026367c02990211bf9014e02c85b704121792009c04b002a004c710802d1c223e5c6fe9035041200ac0468e2c809700540098e21005a38440158e2d00a6012c7cb85bb1bfa3944104805c809700ac716802d1c2200540098e2100a63e5c6fe820900960236728805d88d61b42025c02d1c22004c71080531f2e37f41048e4f00963934304802b1c5a16bc2ed805903a60dec02e85930d06181c384867f0f36189471f405d851e363c3568465090e20b40ae90730605014e0098e211c9e012c7268609005638b42d7802d1c22176c00a805903a60dec6cf85e5205608243cd879f1bfa1c24409822d0d0635041ff80531ca20a346c786d90c45014e0168e11002a00ac716804b1c9a16bc6cf902b0f363d0c02c85e5041237f41168d410f4a1c9c06b8e3f076e38e47ac83ff0f3e204c72786090bb60dec0e9870908da1334349849100a6188c7e686950c7e2a2a029c22d1a8200b4708802b1c5a00c400a80d1049e35c2025c02d1c22012c10480508097012c028c22f1bf9012e0168e11002a004c7108059005638b401885b70bca367c0288e3f046635040688d71076e38e481e8dcb02fa3c8c3ad8f430095014606b80258466350200ac02d1c2200ac7168e47002a37f41e68e3f01ae35040128e4f077638e421280c504663932012ce47005a384400a8dfd079a38fc104802b1c5a178c3ce8677026639342c5862507761e6c3878e38802b391c11683cd102a3502009c02d1c2201640158e2d00623114624820d002637f400a87670ed63bfc16a87af18e20214723815d02d605946cf8dcb01d20eec3b18e391ca237fc7ac85b30a9a0e4c7dd83e10a4611a41f74015805a38441068059005638b401880150f361e947a1872718e20214723815d02ca00946e583bb1c72012e6ff84971b5100560098dfd005638b401880151c720edc71f804b0b5e0a82025c02b1c5a0e4c1fb83f91c9a08dc6a04015802637f40168e11041a01640158e2d0062311c62587f318763ebc6e5823b053a00543d8872718e21a640428e471b3e057402680e90ec639442d98fbb08ca048c1418291003e009603e83cd0d95007e038887d003d00560168e11041a3ebc14f8c3b04761fcc0098dfd1bfe3d6400a8e4d1f72393c32386430cf6290a00ac54d00b200ac716803103a6311462485af21ce0e4c22b852307c200543f587210e2e31c4258401587c215346e581d9005638b41bd8c451892115c1c585230fd61c5c25881991b3e009402681fd011a02f400a8d70802700b4708820d005638b4009872100671d742dc402588b2039c27c4013805a384402c802b1c5a0ca46cf820d05b200c403e8c71064602147238dcb02ba03a41dd8e39079a38fc36588630026009455884970f5237fa016c02b1c5a00b46cf804b1a1601746fe8fc91ae2015401983291c4100ce019867f00ba37f4029804b1a1600b46cf8fad00a20f348558dcb0f42391c72880e50e6e040202ec04b1a163f243f64033809600ca029c04b1a1600b46cf816b02be38847d68dca8097012c6a08fc91ae20f440698e3e80973f246b8804b00a60efc71c40539b9601740158e2d188e103c6fe85b70bd2427c14e802d1b3e0e74029808b87a6391a029c1eb0e71012e0158e2d188e103c6fe85b700da00b46cf83bf1c72200c0c08e4703321e6c7a18fdb005f3734727402d805a00bc68583d3077e391c36d81ea805f012c01685e90056) (q (ReplayFast.packedGroup 6 0x5d2039c33f06d201ca101c2171256091428d854f0d9e119424b858506f60e042c0857f06fa080c02587cb08ea11cc07d815f0dea1be434d881f100e09242fc824f075e0ecc1d88d28849f093c69283c71a4d093e1e483cb1d4509261bd85810afe0df42fc82491d2e348c1df8e9e8493068c279424586f60df411acc31184e0ebc60f403186d200c480a4219813e100c3da8fd0842f068c488402386f60e041bf802284070e041bf86cf0a9e1e22011c5230806008c23a41ff8ab212da0f9c37b07020dfc0ca80a103e5012e1c0837d009500562ac8014837f21e40df88f0811b0d2475c80a31d6602a404641fd8a6615c20dfc0b9037d077e14e81de83c31b0c00341dd9cea11d20ccc55103321d0486541c586660ba47fa8c5683470714229891b03461bec49541c58aea068c26684eb09e2071447e883b06f60e0429380f9074e26020e2c1dd125613940e2892510ea242442b827506da226c0efc6c30d6e001a0eec92b0dee068a025c04b0fae12ba0ead05d03d1068e0ea81e1116624940fe81df0aea1394278892b0a5a068c0ca89091076153c0ee41df83be156c7c088fc83fb071443a806d10ad07d62ad85350ae50786459818303bd07560e28435089a114c0ea853303ea2fe430b818310d221fc0f0886a83070d04299836921d2156c1bc85710306139410241e18d9e154c0fe819503c107f60e281fd0aa60dec1be837f10aa080c31f852303fd07f62a9837b06fa0dfc0368ef710e2027c31f81fd0809080e0e28841109e156c100c4eb0ae107d60e2837d06fe22f444f88a3115a219c36785530c7e10b43df81f50a56148c42288a709d612e20fac7b506f60dfc0258403032a027c773884483ab0dec1be837f03aa22dc45e889f1146080445641d587020df41bf81f503aa21a446b88dd119e01b436685530c7e212421681950a5a40da0eac37b06fa0dfc1018c1103aa02cc29580a108061ecc3dd87bd0e9a10bc2a990cf125d080e1bd837d06fe21e4438887f040314a430d863f0aa607fe20081fd9ee610b20eac06d03aa218431f885483eb23c447a86f311cd077e0e2887483ab0dec1be837f00da304442d8855016614a430d84311ee610020e9c09f1ded06fe1be837f0aaa3cac0df41c5925607140ef844d11a507160e285c507da155c1be837f03a60754476842f0f861d6468c41f39f56100a0f0c38106fe14ac0508fc483bf07142ba41dd8d9a0e041bf87890e8a2f3442b41db8aae1bc20ecc45320d1046e47d811b112d075605c88ec83a7074c21d8441119d074e461844711cd07462988f1a838b13c441d84e5099a2424495855103321f743ac8420838741143f5419987020df409684ae831310d42ba41878aba415a0bcc08305d605e20c0c181017602dc4f5418194c602e44ea4149a15a05240abc7030dfa2d4a0a4d0ad15d61bd457641358fe20e0a093c0a1108641fa025c37f07021c1a01cc39709de14dc0888dd50072375c22f845d00960294047860507bd047e08f82df05c62a0208fc95d05b62592083ca8f165a1a5c5a441018ab6016c0e540ff8946127c6ed40e784420272072c029023a048c0518d82818b0d240da40c19c6a127c72140bd9bb6377c24f8ddc8037006c371408f80361c8a046c01b0fb1022e00d876880e7006c3e2406d80361e12031c01b0531017e00d86c480bb006c083405b80361b0202cc01b0939015e00d80c080ab006c35e405380361932028c01b0291012e00d86268093006c35a40438036049a01ec01b0b4100a600d8028807320742868c1a806313ec0e5402f8a7a3982016c3470d5900ae19881dc804b126c0d7401b804a0984458801b0fe9009648c81df0036248a00ac45b09be1312009c4951d85003e16482c5065d001e009802b005e001c71f8e2d1a16392c00788071dfe1cec7af80251c99003e009802b002a38b401c8b451c95001e0158e2d0072004c72585a9000e38e42e98eed005e342c0038e3900b600e40158e2d0062003c042815d0026392c5b685d307b616a46228c49223a3c1c29185ff1f3620141f08f432146125c22b854d0fd61c5c2588129025a04bc4a68569139e106c50b400f8026392c0038e390ba600ac71680392149001e0098e4b051600ac71680390026392c2d48f4b076a391c0098e4b007200ac716802f1a1600c40ea8e51007a35c403a804300923504003815d02e2059c0b68e211b96367c016828f1dfa03a47088b651fde08ec14e80c901963cd400781c50976048c27a8f82809300bc68580131c963144363832d1c21010e0158e2d0072004c8528e4a807b0ed472380131c9600e40158e2d005e342c01881d51ca216a401e911d08ca3e940178d0b0072004c725802b1c5a01547c88d9f01a2400c6a0815d02e2059c0238e210556372a01ec0390026392c01581871c5900ce24981ca805f00e40158e2d0026392c2d480331c9a010c71f866d07ee00bc7788da3007a35041168dfc805f004c72585d50b9e00bc70840338072004c725802b1c5a01240198e4f1b9a38440098e4b0baa004c7258671007200ac71680131c96368c0124033805638b41178dfd0072004c72585a90b9e012c2fe8033100d010e01c80131c9600ac0218e2c8097004c725802b1c5a00e433380499c7e010e1e783b91c8e21cc71c40398072393402480431a1501260098e4b042e) (ReplayFast.packedGroup 6 0x47c54e428b823e25841748a7c850f2a04575869715ad0a0e27e8e6e84eb18dc315803c847b1e04739848a8287050c11e40a9814602a2137c98b09aa2cda12bc51b0a3a2be2127c321216e1a72124c43f088a2bd2122c9f10d2e277211ec139005108d64fe86ff13f108ae4ff86f513f908660f98261037d085e19b8e16840b16642c886be8407010425441f396761be45a041d398b204420dfc111037e41840e941c586ae07120eec44d072e13ac1eb41d396762b7437d8b40839b3b0419882e91aa5071629581c4838702e42aa83fd0c7e417a0dfcb3915ba1bf45a0410384da3e8a054c0a90051015e0658d6e80670dbc10d8349021a00cc0e3805700b243440e64033826e040c01941bd81421d2c397812a83570cdc0d541bb8f8242d20d1c45120cd04361a4810c8097012c77c40238346008a0d8c22304560cba0c3cf73080d04fe21d80b9027d04460888b3e82eb02840c34111822205d20d6c6d504dd023629a808c8047008c2c341a380461c42052c349014905d60ba8adc829b032c1958657029a27ca0bac26102e9066607c8ece830f3adc5be417596761bcc5a0414d9ada02dc05c8a5e827f3b6468c411b87aa17c478a4119868a0292088c6f71681043e3558e44821311142b34101816e0d7c11e40bf8e3a3c9403b901281571294862858e814b14d468a8eb3008e0db4080809315c5015683d801b1dcd01462aa8643017e102c79484388063156c1b48341040a16540fe40238046085c290837f070224ac2a481950d9e1e243e581110062014486d88d306f617cc31d85390d2623f4239856503e501464958199042d00c60ba82168047068c4888857004600c408c8023006201440118109006224ac055805520f6040c0a68ee70a920ea40148093027e21d40cb80a48157240426a84cf107e2434055835706c6043a055c6fd116e2f7c0d840a59dce41b42e1861717da1a4c04f907b01e60dec1c0837f184615842b287891f8a38943e58417118e0dec1c0851b08f10156836837b06fa3b9c2e18e228097029405580288063042449280230212012c495834d0d9e13341bd837d20f63b9c018809f10ea23b408d8e230752015405c8d6082370e04244839710a6234c30b851d086e2002025c9251212134c02541199076135447e41098dea24aa028c909099e23f201cc44f007100c62ae845b0212046401884f500a200a41d481868063157422d853b033607240e686dd00a20c947f440239256085c37a8023121224ac10b88570222249401888750236436c0ccc6f91235046e46981970a821524367837b07020dfc28e87890f6641b430b81d30811044649582170dfa22ca087c87917be22da025d06b107500c62ae84d706d23b9c83d801b0395008e42b82170236012c018802320f615141bd838101e604440df88c708ea1f343fc81bd0acd008e08d804b0062111483d80f302223b9c04f802311f900c60ee81bb042e043c87781b303ba070c366819903861b340d68031037b10fc46140318a8a0e041bf8031043221a2018d01509f60df41bf803106d2073409480b30fb6230a0d6c54521de027c366837b07020df41bf844508061ecc3db87d50f121f3c364819708e604a4349869700621d7c43241998a8a027c1bd838106fa0dfc463844508061ecc3ea8789095e065c094824e821f07740798111021e06ec101809f035a08d40cc82350a8a0dc40de4235834623e446580230876238a0ddc1a3037622a437b891683771c0c0dd420383ba068c10188cb0dea2372101c1a30406098458e42039dee13ec0e186cd07020dfc2a28445040621d410cc1970d01080e1b481cb02fa2f720eec1a306f60e0446b8915088a151428e81dd01e604444808f1f08e907760ee8349035d07760d189150a3a1514222837b06fe08620e1c1a30a3e14a446541bf834606fc47c8523119506fe28d851d118d012e08d81dd009506c6478843f037d012e02581b303460522025c2170332085c2a2804b0362151429f8def0e0606f628f837b06fa06f411a81c2837b0dec1c08893202a03cc44a8475087e3c7a0d8c879120206c412288b6836306c428d853f06f60e041be837f202a3bdc07980a511e211d402c843f0f96404c3de80b3085d012e10b8925032e151429f86cd0a3e012c0988def0d9a1c0c101833f19e2405444c80f30379080e45381c31125071e1b78057038d070e366837b07020dfc29286970385077608d81a30c5e2c74317854503ba22cc382891a83bb41b41bd81b320f63b9c0798419183e308c47e81bd86f60e041bf851b03b9046e41d8857023604b410b8203049222cc38188fd10ea04bc0948925113640241a6907b00aa01d40de424f806221b2124c129025a09220dec37b06fa06f2124c37b06fa21d41b481c7039613ec80a8c590332018c03a81bd9c46120c718419992021bd4482411b842e15141c0837d095e1f743a1819910ae046c43a8bdd05b205d4766907a82eb24ac37a89248237080c10b885706f606f483d811b17da229c34784891c4d046e1be83810a8a12bc3ee874320f603cc0ba814d20da2fb41a6837b0e0a0ba408d862f1ed6308c60f804b0cfa158c71241bd837a09163818924837b22dc0ddc6f5117906661be83810a8a12bc3ee87430eb2065c0cc81bd0622012c28c8857037a0d3c0dd80b91146405419f80f3210a))) (q (ReplayFast.packedGroup 6 0xfae37e89c880230044006815a873f36646c4816719d10e5e03c815287172d2c3618d45000d044e1b88113151d0d7636784570e660d7202fc33300bd044e60b8a38820b0414089802886fb138c3c642918522254c05c893886bf1adc4b043278a6615ca0f3c1e7005100c60188261064e259207ec69701f90c9e4c1803113161bdc19342e185c225821a5c2e106e50c9e83089888627262c37b898885ff0994413405f83520b9c7fa4031930640b4153898704b614cc36982ff0ab63044018805f0ae10bfe4b6894312b201444b942a7846a261a14ac34b0c6a16ec3744135826a259211ac9650df6262a0b9c6410625035e0b980d7046a0e7a0bcc23513cd035e0bc80d7046a140c0134179846a0df20b9c2351615035e11a82ff054e035c11a8173004e0da411a8b0b046a05e40ef8aa082f30cec3244173854e08d44d784d3072e2a143a480f7019a05e451240d7854e08d414a837d135e279c19387d1161604b426983eb08421d443a98af90e62033407c81a701ae05ca193cb0b06c6437454242a7803e08d457e41cd86aa07348654235854e0e2c8368617046a1bf400f8b4109a6416419385450dfa14742b387f90f6a0d7a1c5c2a7046a1bf428e801f13922d042a284d3064e0e2a1e1c859166d0e2e2b3866f0ff22a5c39887d113022cda153c157046b0fc462c801f046a0fc4153851d043215141c584430df20f0a1c5c2a70432151428e84450ace1fdc3fc87310f9a0cd462b838b07dd0fd63e88b2e866b0cd44e443f1846a0c8a1f5c12d06c60faa1f7cb2f0fa22a42153c4d303e509f64e386f5139108d610c83d50c5214e431d86930c6241b413082a713562b6c07c823504f90a9e2a2851d0d9e26a456b819501f20a9c13e907d07e2446c3e943d58abe0f2e1308148860b0c145b843b784b6032a1c5c19508ae07a40d380f9076d0886110838a8787159c3fd872f148e020c4e480e38142038a1dbc475061a42ba1d5c3f508e90e9e7298a9c87432c2c1cfc6f916090e5e4d78c5715090e364b28705130d0d7e6328b2486530d7c4ff432386460ca21c5c36b1ea90e0e1c182eb1f0d0a36146802886bf1be44fc43358df2270a196ca750df229e2194cb510dfe2d4a193c43716490c8e37c86f5169d0bfe29089ae8593274431f89d885031514140413586e204d20efc49703bd0a7e14f870a8433007c10c42b980d2200a140c51b0f0509f62698fb284ef057415c426b8a42159a11fc35306ae0d544ec4235886e2b42111c2e906620dca011c38d0716008a106c3650c9104ae0f88e068087421c021401f8256096c00f41ef93161be44c3410b93121bd44c5401f84fa3f4c0958261065a0b2400f807d0216439411a410b873e007e13e8fd302560984164832d04ee007c0658335046a152c05b835f108e2ebc3aa8771021607bc6af820d1ab907be19681ef047e0dec3238e02821713a40ae82611fa609dc1f6833d092e0dd417b82f9177a2efc6b3903b1aba08241088d5b1ad208bc11187811f2e16fc6b5832f1ac231346a4826b0b5e042c812401f82560cf41b48379025609f47e9826109ae0d6c13b8bdf0652020c75d83690aba0674196833d0abe40bc7a98b6b0396053c04d801f0e3a0bfc41087ef05020e5c193832319d23424799847119f90e7e0958bdf1a9e135a1cbcd0119f2053c22481f115710e0658f8a750c8e2d421b7c36f14f10dfe05c8a6486df1bd453b427d8256157c130827d08aa10f45ef80cb0702359213ec12b04c210f42af845504fa353c6b284d705530aa453280b913ad09f60958261087a157c22a836f067a30b471e839701960da40a783790e3a0bfc13e837f0b050e5e1308d6509ae33740c082330cc238ea1c0c1810df206f21bfc6731a010df658586f516110dee59286f5164509be13786f51312135459a4335866a08d21b7c12b04c2195a19ac54b06520404196ca770dfe29d2194c9870dfe2622191cb350dfe2cba190c0bb13990c4e31f89528623421c30342f189f612d204ec3dd07ae16f47a24045843a0272020c04500821232168c463091d0b2621f8449163d06f616480b703790b264f780bb13b10b160c9894b07b5084e1098df084ef0b1413b4213842634741048e7a8427084c68b420788fe081c10790c6840f37d41038e08858b1bfc37c8a4880bf0d6c1b4855d033a072c02f809b096505660ac8ce919f605bc68142b38b12304a156c5fb1c8a11c471342ab833e3cba148c0b7017624f2145c54b0ca2211a0dec0b914cd04ae2af812b1fa60522095c2a1037a04ac15186310c521f448368519004e097422289a915ae2bb452b8ad10a923f1c1f087bf0e32423c39887fb21a6119c2b3412b85421bf41458249004e272459290b501421d2c397812b04ba29e2145c5eb054506f6150825d037a0a8c150863120da009c1458a8114ae26a457689e315a20d8410b428b854218c4836863b0c5214e427e814f0d26258c5408a9d13522b5c1328779051613a451e41bd8542097412486fd05420a8c31485390c6241b40138b2513920a440de8a78855302ec05b89ec8547157c0a4429f853e1c143818b4e85430a6438286fd16a10a7e57386ff15d50a6657686f915cd091612289fc85232a5c1488b36852b148428e89ae85272b1c05089a8852306a44e4428d833e2aca068cd6701a234e2145c28b023f) (q (ReplayFast.packedGroup 6 0x379c75384a109e23ab206ec4570a9a0d2475980dd01e608e43ba877d0f7a1dfc3c7842f0f32128423b40dd803a0d240628eb3013e03cc11c87750ef61df43de872f0f1e10bc06e839108ed099636c8148847f06ec0f986d9079507ce0f981b300ad07ce00e8b4903cf17ac0dd41b389e212e202bc1b303ce015c0c4c6f713fd015e0f981b3047e079c2a8805709da3f5404f8265016e0624342405780ae099637b8a7880af09cc36c86ab016e1bdc02b8b3683e7079c36c81b306e2052202bc69700ad06ce0f98261036507ce4f18f1915ae079c52b85251d762bb41328ac683e3007453841b38366079c53a86f314f106ce0d989f903ce1bcc4ff41b3837607c40f381b31d7607cc5978525160a2d442538b1e83e7376475d809f03e61bcc0d98b3683e71bcc29284570d9a2c2c223861b10022c920f8cf190376079c56b8ae70a4a115c75c809f1d761b3456384470c3607c20f3c1e714ee079c0f9862f1dce027c4eb8a7914ca04fc52e41e784d227f40f38269066209ac1738a4484d70d4c3f1906284d317ac0f9c1e703e609a437d8b4e84d32d4c0f9c1bb069a3454119906c83cf07cc13081e6826304c435b8d5883cf3aec62c8a7718b227f40f381f318b206cc19f80b719e209a41358ebf1546206c554426b8c82191c590426996622c645564219803a2cb20f9cebb03ce07cc10c9061049109962538ad08493007457041f383ce07cc10cc9e514b23c645648ad90a46129c56941f393c641ac773809f20da185c57386cf158e2b5c22384570a4607c64008ad083cf31645a941bb803a2c720abc01d15c9050600e8ace824f00745a4410b803a2d2a084c30b03c104160508b0a81eb13cc6cc40d7938618fc4d940278df62a42011c1df13c1007e1a182f5021604141338d310282079a00ec55f00460a8412e801f01ea007413580f5003a007c01189e2803f008c2af82a1003e111401180f50abe052406b8511004d007e1ff81090a221f4401180270a3a007c134828b04ba055a084c02301ea035e0dd8a8080470424011833b04c20ca435780d68213152c01181090fa2098406b84f7066a3f4c12d8219087a0e840ab812704920a04145410984c20c8a011c261004603d62af80f50542042407a83231fa60ff2084c10918b2096c07a83350a4204241a080f5065a3f4c1d0843d018e1d143988ec10efe1fe4423832917be25ac0f98cf105b221342a2836f0b06001c2b3826506b207c41574109864603d607a8109003e086431d86310c521a4c836853907d60d1c1af86fd166d09a613486fd1a1d04262af814901eb097c13080f50432007c13081090dfa0f5431d86310c521a4c83685391a1e0f0c1f541098432151413083d50c7618c43148fd30d2641b428c853907e20fe4267835f133e04243fb87bd04dd0fe64d18ac3018e1d143de8fc715990d1e134834713510fc64d5835f15b50fae1f589a8825704ac4dd43ef8a7636121f2c49f000d06ae75b81aa87c701ac0a9438d86620b9c30e42af89460aba1bdc331197d0dbe55e86f915710d7e267885886170c2c576405980b2072207ec45701f90d1e42c8ad6853f1264383427184e20a7c4ea410585ea0412185c497074d049e2238126860f149c4e942c9a1763f7a0d8c00303610a8615086388583055c525421d814e0872151c0b913650a7e13882c8853302e457b4281899e2cba13ec5f11fcd04ae09589c884af19f4836410584ce0504085810484433a0c2558e908217068411040d784e6042c06b825b04ba0e32106c0071b8212ac71740d7841a09cc08580d70abe3f4c12e829e841b09cc12d810a83df24ec4a086fb128905467a3815082f30d7c4c5410b8432055c00e82a302f2250c0f7810b0fa2436c1f78497217e151442382570ca105e6151833b041a05e2115c33b041905e610c8157003a0a8c0bc849702aa04b406580b71a9905e60bc822b21b60ca2138c2710c8e190c4fd427193de19044f5426b8dfa27fa124c5210a3626da0abc0f504c20cb207ac24914ad00760ab801d01ea29341608a5681eb03d400e832c81eb007407a826b01ae2562135d0db06dd03d600e815714ad02fe2c98270803b00740ab802304c22a02032ca970d6e29f2011ca970df22a4200ec0bf02ae0b0414c8aed04fa14840ca855f0d9e15241b0801f0686086400e81490c760fc435288af0d26009c56b8269088a115c13582810fee1fe407a88310faa1e2439887cd0de22e2425683e507c62dc4239864500ca0c1c3438022803b1ac400e83a684fb09f4160c3691e3909f62af814909ee26a2137cfc7134104ae35b899c817f0c2c15180bf021624dc1b48d46817f0cec06b80bf0dce3aec19a40bf868e09f42af8c21003e2f74179826f09e60b0405f812b15790d1e37a89c70dea007c5ee811105e6077c55d42a382ae0a8c1a383f101ae2592185c15706f610041fd87d101ae007c2a3852107fa0fe432380bb12da25fc4be83e11f8e172422b871906150fe606b83f888033f4c1ffc3d506450fe6130896686f70dec1fc43fd81ae07ba1fdc0d702150dee7e9837a87f3035c4b943f794f229ac0ef8a5287d3380c592421d843a0fa2124c6fd14f1055e0ab81bb8dfa2a5a0abc157068e0dc400f82190a8a1bf41f887d107ee13dc4e480271a1e09240dd826a87ef035c4c543f18dce0a821f7c44512d9) (ReplayFast.packedGroup 6 0x2812016cf01005a1b8214ac2951bc612ac75440cf819e1382198cde11d46128c752432b87b60f74226894a86430cac19089ca865702dc05c8a00839f3aec018407b8bea01ec2ac8f0e81a734d406981cf1a590c3603590811d8e054a143c18d050d051e18181470601052e07c8ad6815f0e04057814a861309c4096832a85d7278c37d89fe85c343340da42df965e03e44e142a195220ba457340458a1a1184022802880030ca420587c700022062132c08300b109062a980bb0c8e090418485c8803b1974132801c83af00d417e41b5836a075c1708964836b06d44a740d381aa034c66f40c380f2180200fc0c3003d0a2e0508e12811b0234131428782be00c211cc23905da0bac1d0423986b20ba41b84223894238da0f4c52b0f9a1cc40f480f909a2115c18683ab0e0d019684d828704c201920f3ca91169e1a5c59740f789ce063200ec01d07220a2c1308035021203dc093c12707420ccc19d412786620cdc1a640f78516049c01a810904ba079c07b83c283cf049c01a810903ce088c1f883a1067642d43a3810e84470a2c093810904ba03da0f3c40706e20d7c196833506b20dec5b841279fa6049a07bc3ff04de10ec0d981f1014214ac05d81aa803b049c0f38127082a0a2c0ae8035003a0fac1a683a105be03dc17d841306b1007601a804904ba101411187930e621ddc31d86291fa61a4c29c839f003a08e20a0c14101760a8220ac2610515104e0418062849f00d406383a0828f0db44a881cb028e093a0bccaa502f1103e5a8904b15710b9e1738a44880727fc1fcc6f313f90dbe2c690fa85cf28c434b8a0c85830dbc16082e705410d8636980dc86a703dc07d89b884d715ac259415784d60a841b0815684d70d5c1a9826a87df11b420943e994de08621cfc39f07f10dee3a3837a873f42d41f743518c26107a1a5c6fb139104ce32a813285ff390c68381671b8d05a66e38e4302d2387a0dac1b514350a6e14d8267060103fe07f8e8c85933f4c06e4295893e12846f2425f8a660a52100c2011bf616cc6f642018b6e16d471541d785da0b9454e41b585da0b8c50b416382e2370a0afc39f02c6057c0b68dc282c7340c0b18cea8297299431f8a78825f13fc80b400f801e41c2087c3510695041e2ac84e703f902d62998618815f19041f4409589a20252054c52f0401025617480fb0dc901ce2d88f3d1f1101b62238b7480c7364467d8d751c1501764fc89fd0c36279a02dc12d025e277a025c04b00da06ec12f81f0809708ec02584d706d215740e5807317be0cfc0cd835b1ea640bc04c81af036a3db4280828906f101561b780bb05fd012e0878261009601b41b481cb09f602bc77b404b867e0da40e980170296066c02586210a1213ec77b9015008e016c04a832f016a0de2025c1470296012c05490ee8097052c031805503a6005c0a3804b006201b419f801b036a1404083840300b9043e036838a820f13cc1648107021d02be05781d708aa096c32b840f1c79075e7b881d68227092401a8112880702644a8416f82de100a209cef31e6d104672084a11c6506662a8812d0331007600e89b482270074089440f803a2982018c01d00610e2e00e838a820f0074083440b803a1bba204c01d13ed101e00e8ab4880b00745284403803a177a200c01d15e10ffe00e8b0087fb007426d43fb803a13721fcc01d13350fc600e8a7a87df007454f43eb803a2a6a1eac01d13b50f2e00e8ac48787007454143a1803a29fa1c8c01d13050dc600e8a0a86df0074501435f803a284a1acc01d14310d3600e89a4868f00744d6433b803a265a19ac01d13250cb600e8a22865300742254323803a26c2185c01d161d0bfe00e8a2c85b7007452d42af803a2652150c01d14a90a2e00e8b4285030074543426f803a2c6a135c01d14e500960068019004a0312134c9c70dee2722049c093218108fe272855903a107fe3ab8557101107ce36a86d7007907ae1998ff51301061e0c38fc6836700744df41ad8a6a193a067c1eb019e001a084c01703a6042427381fe8213042409fc2610375042601c80758a6a005c82a81d28073079c0a4402b803a00e200bc0171d9600d200bc01704b600aa032ca95152e1bcc548405795261bec54c403389e215ba015c02b0066426c00b802b092e01d40324033950200ae00b825b006604fc08681b3021200ac37d8ab900ae27e2015c9ff00562af2084c497021104fe019801700ea0374086c4f10b89037606e810d0e021bdc5a8410d95ce1bcc57640dd969e2d4c37d8aea80eb0dac0cd834d20d62fb483685c10d5a086c0d640338066005c12f81ba80b3007451c403384ca00ca02bc2db05fd00e63148b1c8067005c019810b024e00741a6854f0d9e092458e89f500ae0fbc04f8b1b027e00e45804057803a065c59684571636422c3ac84f90c5e2c02013c01d13e9005e00b80571d96293402b8ecb002e009c036833f13ba2a5c5448cf1109629f2013c0571d96005c013909900b1009e02b80171d96016454b8a9520c2009a032c6c300ca001a02cc0571d96005c5404057802e012401ac01d0069012600e8a8e802f015c0f9823f00da41342ad86d904e6057475d80491e32043400b813b00b202cc03a826901ba1bdc59b40dd8a4a1a5c29a86f703ea2c9455e8b0b086a0f8406e4269892e1b0c35582870616)))) (q (q (ReplayFast.packedGroup 6 0x6c62c80c90116044405b83f6819304fc03a81cf1bb2096c821853500363164025819b06ca0214023809f022204b405b80c919d62dac0748f6d072e3e8c2758cff058e0f9468140c9825a1ff436d837f1a99031632b80cb04e205a4074830d1a0d02de05b86a320c5029620189f8814733bc67a818b05ca2782046cdb90d863714105814b000d022e09f8535010901d603a813e803704fc00d8075039d006e29a801b010b156427285708037006c3618c5900d70444041818b000d006e0418dd92086011c62c833f00960d9400d84eb09ca04441bc815d05e61aac1738f6d139e04b46e4401b80d614d46ec904318b2012c0cd856f003615642b8401b8222020c4e7812d011a022c517801b010a02e45df408d9b8630d4042408b8106059c5fb8bfb148a273c5128a2f0aa2386c294860f07c20a7c3a8408586ca0ad47d1406b8106410c6ec804b00d2006c0358d6704b60c82035d0431bb2006c02581711abe096c154406980fa05fc0b2816280570aa46b6401d8376098400e81490a7200aa00ec1bb04c2007201bc4d10a4e03e422b854f032a0d8c21090dd0ec21d3c3a886b30e621f340d3847503d216cc01b83930e261a6a024c363033100e62789061006b02ec0eb401d806a0124035839104320074035803500d203ec01c8121029e06fc26880f480d7092401a8109024e0974024811302ae0fa40d94069806a01a409381b30226092420483730f221e4c760873100d6422c14081a9061501ae4f881a907a901a62f5814880b311f40764025804a012c02c81bb0c5e052202cc02503ea114404640258212009401a8025035a045c1a28d150ab6012c051808b028e00941a28d150232023412e822d00d203c405240258062009402c806b01060214052808d80960232052c53503b2074c0c581e0810b029402c406b80d2156c025809f00d60db457181cb097202cc09484cd01b21cb4066808502ed01ae17d8cfb05c6047a02cc04b004a00c411c80c505f601640418cfb0572200c03581c90aba0e2a062c031009608e401280c50192099467d40c98572420c40140c580960c0a012ceb903760d240d780c50a763fcc012905b00aa337412e80c8811714d4192831d01163aca042c04b06b901a6034806b0db6200c4a340698ab6402c0e58069062a416a01dc03b100e203477f875d05aa0e540f180fb0109054e0588eb502a507c67ce83a283570a6c18141a58fa22cda0b9c559092a004c26141618d86001c414814b831628d20a0c2e9158d037e0a589a88177098401880bb037614c42ad8160817700c47e980bb04b6075a05dc0cb0522195c4c58d6d02e60e0202ac26108a6015412b814880ab114c22783ff08a607c42298035089e10d402a825d01760d34191834706760abc0d2871b071902ee01a80bb07960e840a0852b035502ee01a8127043e1cbc06f8157042e1e4c398824f080202ec16d4217842e0dcc3f382c1034a0a0210fc74b0f2a093c10bc3c3071a0b6a02ac035086a0cb41b883350a5606ac12e805483e302840d941d7862625920d0c1a103ae128c2558d7883af2de46a841a19afa36042508d58833f2b4405c89e2802f005c0e9419799fe127c681418b863e285a0c2c46b1f621e8478b83fa80e3032c064807121d103fe3798a46817b02f407f8e8509563a4a07fc4a101fd05fe67d8e1902ce36ea005cdf1001633dc06a8d5a82c311342b9401f86d6007a078c5b1207e3e2202fc33d19e1009e0bf802700be0bdc87482f9021a07c40788a91167627e451f8ab9081e0ac2078c1f1004e017c0c5857507a20ee421a8185015200cc17c904302fe43a417b884d02c2065c078819f019e2a32078c9bb137226744e489af1366148c1f080f0833f067c0678b40833f0d8c0678afd042e2c520b0c98d13fe27cc4f389f113da0654367854f052a0284295845707c219ac7e240a98aea02a41e285052051046e36180ce80bf017c086802681c70a0c82a408f82c20ab202fc1f1004e05fc0c581bf00be033c1dc857480bf009c02f904d0d85017e0c5811b00be1b0a036c1a1033e023a02fc1bf00da009c0bf818b05ea017c05485710a66038a02fc02703160e2415e82b702fe3ef40c2850500be3d3c04781d7013209ec06e41d79f6a098a071c2450d5639141118dc880db009c0868109004e062c03680e30aea11340eb40e380fa062c013810903e206fc036855106aa15d421a82a3175d01b603e818b004e07c40df855101c600cc2ba843500da2c14050821f216901b6199835500da2ebc37d829881c7038c573411b87720ecc1df811a81c701f40c5802703e206fc2a8817f006615d421a83b907a2033c1af86b10cca038c56a80db1595038e1b186f1175e20d405c872f01c62b020f8c02702fe062c08541d7933e26844d581c3134d036e05080b90876036c394872b1d821cc40e3c3051cd5042e2ac85751efe0ee484a40f18c7e0d6202fc0f1201e0bf2013c17f031606140eb82f505ee02240848059004e1dcc282900f038e055c0d980490492042c13781f100be090410c8c1b07fd009e0eb82f505ee042416c81270492009c1aa833106e50d7e2088dc486631e44760908b04dd075e09f81d6852b0a54198424fa16a093a099c677026500961a4802486bb05741c140b5816a00d21acc54f06b90ba658586f716110b8e17682e905c6) (q (ReplayFast.packedGroup 6 0x5941b4813b00de3c7412d835b067a090c2bb401380262f7c015401380ea004c00a8145021500560098107002a01b41ce8117024e03ec054845b06fa082c0bd82d0802b004c0c5802700da04e408b8bdf092e057400a8093045a096c81d82070642359c6b08d690b52174c032401580260224043818b00da0e7409c811700fa041c5ef825b019601140358203156e05ec06d401380260be400a878105ee041c08b81cf029213f40b9804d10520b9a026c01305f200543c08117020e0524355815d01da34247248dfb04f20eb471b401580260bdc083811702ba0f6c24a804d01ee0054827804f1c1e342471586ed1c91013e009811707b60bdc17c804d002a041c173804d01ee004c17b811707b6125417c882906ea0764071869103610136009811705f2041c0ae817d04321aac0268e491a0a38a40c28e40809b045c1ed810700260be40be82190d560bdc24a804d009d05fe4e386f31391013e0478e0f1a120844518404d822e041c00982f902fa0864355810d03ce023c59b86f31669004e09c804d022e004c054819303fa0f6c80890e0809b004c086811704e606445ef84bf1e3a0d9c68f80cb04ad004e0a48117032205140c98107021a04240748127024a013c02683db0976004c2658a3f01ff03fc522411f815e35b208acaa10d6e2c2a054c11f022a05fc17c80a882df36d47578e951d5605bc750418f850e009c0c7417f821a0852054c0a90ffd03ce1248b250dee053c591406380d205fc0ae8f8501e603b41dc809f041604440e987d100c5095e32b82a9015e339c6bb8d7f1b0e0e946b9425581960aa4671401d803a0c4476d41ff86c607fc210424f80f63c3c03c82d6831306244fe424984c22b42099c40f000d039e099844701cd04ce582844115e900ae1db825b026600ac13080ae848b03c411b8241878e03b211bc0f1048203c41198236848304bc09a423f8de62c8a11ec303014633ea11cc0f501d5068e0d180ea846f0bc4114c0c501d5089e1cc813e842b1f4406e420f844e09ea0a1ce41093e38ca09cc117024e06ba073c43b163d036e04780da80db045c04380ed01120ee41e8810b1c66057424b8117004e062c0bd823d0286051409c812700da085474b8daf07fa1f843ae8b4d1cc608a41078e7f00263c44125850d045a039a114c4971d2e0ff43ef88231922049c11f84c11d3a1744032857d0b4608e42d286bb03da3a64152869d06860a1411b82291cfe003c12a8044847f3c8473f85d500ca16941178e98842b057424b8117004e062c0bd823d028a38c42d483ef07fa1f944068c551b56427c3d185cd1b6601942fc865f042a36c41178da4847b3a047428e8707de36b211cc5a90b4e3a6a085c1170215062e1e2818a80cb01941fe40db93e22be44dc80db1621088e17589f8838f0a2c3d987bb1d821d340e3421f8df62c2a10cc45b0401062e08b80ec802b00540c585f10d11007612f801c842f3c0c00e40f781ee00720b9c173003900e601c801c8217042c00e40a981520072105d0e30039038e071801c8407130c00e41a383460072100d029003901c6038801c80f701ec00e41fd865600720fac23f003907a6777801c83c7408c00e41dda0ca00720ecc38900390746135801c8307060c00e4107820e0072097c12f0039073e82a801c806700cc00e410d821a00720e5c3270039072625b801c837707d400e41b383fa007200ac015003906be0e8801c835b20e400e41a985de00720d0c56f0039066625c801c83170e1c00e4171a08600720b4d0e900390016002801c82cf437c00e4165982200720b1c97b0039055e5fc801c829f418400e4149a08200720a3d04d003904fe211801c826b3c2400e41278ab20072091c5690039047e276801c823313ac00e411789ce0072089c4e5003903ee297801c81f313c400e40f58ab60072078c44d003903b62ba801c81d715cc00e40e58ae2007206cc56d0039033629a801c819314cc00e40c58a62007205bc01d0bde14c435c8351007901fe00e852f047901ae287801c80cb3cb42ff403b803a14242808571000702dc035801d0da613c41e784eb076a0f3422683c10d5600c4090806517b6000c041807f184a0fcc6158c39040200ec7be40658da61aac5c98b6306a60192035c01d09e213941e78055089a00c41b0822b0d862dac369806a816f1b4c02a800b01b902ae2cf801c81470d7409a409f9c3236ec2508e14810b3164042408d8b3a21445c5408b83ba0072042c25d04b60372037c2b3101d011e1308c5900960292005c13f0a6a0214045813f1bb201d40e79043008e006c62c804b0336044403784eb013e002c3558123040609140758cf317263e8c1b28aa4801704fc03a8dd9045a01bc275809f18b204440458225039e410c02385350036012c1158aa50d8602ac05b8375014637dc3fe83d3079e023400540b7a086066c144906e815714247bf8b66813f410c6ec8047009605541158f6c80df3164088808b027e3764112825b00ea073c821804704c2006c19f804b033603141ba84b70a120a247d182ab01ca048c03782b502a901be25b85090aea012c13880cb0cae410c19f819b05fe01bc1e290df0d1a3de415481a0811704fc03a8dd9045a096c04f85352086006c62c833f0096022c6108085022202dc1fb80ab04ce0bcc1b78e54811704fc12d8dd9013e) (ReplayFast.packedGroup 6 0x92c065402f803a00ba01cc1bd0cae032c08f402f805e01bc4c5402f805e262c0168127037e13445768b510e022d4c0e681a5152d00be09381bf005a262c096802f010601840bb80b90e7e16b456a402f8056290a016c0f513fe03d44f1802d01ea1bec4fc85eb01ea1bdc4fe402d81ea278c4a186cf024e06fc4c686fb13f2015407681190666065407a89ed0a8627c422b898100be1d3434984f913ce00bc0c4402981ea0b6403a8079005227c4036802d131a278c1ab81ea805b00a401680f5007207ba036c0f513fe00a601684cd00f201d416c8127037e00a44c5812d15da27241878b36805300b403c8075024e06fc1b184cd05b200c483c80df0df6007401440318072014a016c0ed01ea01d409381bf00aa03c4018802d00e60f4404380cf06be3d3c111812d1b86371c332806c810f01cc040c0f5024e00fa039c02d01e200c402a80f500f201d409381bf010204f40aa81510586054c56f8072805b03c402a80f500f201d409383b90102055415d82b50586093c2c485930a1613ec06e820f0059020614380dd02420a3c05a4079803a037413f830280ef007406e4075823203b402a80dd0fa20c0a039c007032e034424f816d1b2901c62828201078a0562026c06502d207840bc8ceb0106052a01fcd7507c5009616c82e10145007612e8055003a03d40e5801d01ea0154114801d004a09840268075021a00c441e808300aa02ac038803f016208c41168225047a3c14039407180aa098469b807101e501d60508269052501c621d8140803b09840a78055025e007406580f3021a075c41e82a901063594671843b0792011431981e280df291c1768aec80d703cc58f40678d8604ca032c0050175018683b8c60807700ec55c405f83aa0c1a029c0f9054d00ce24281b6803b01540764019834201ac02f8245003203c41ec401981e2006412d8019006602ec062801d0472032a00ec06b02ca020c12a4019803a09140358061105200641229048803301841cc8245023201ac01980c500a61ae405b882f003200b411887970d4e06ac7c440618c66031411681a2809f11044b9403d88822a9a014c2df130d0076019801d06020c0c13380f100d60314131836b0052013c802803d0a2607a411981e2809f01ac06285150122185c5b4841f045a0c6a01ec26306d6099c802850900de0f1c06c401d80d603c4038826300520074120873d099601bc7698780803b01c413180290066018403b806b00be022c07883d707b2019402784cd02260b3410981bf1da6021400e8083088225d44b7893301fa256a014c36b01e201ac02f824d049607ec0fc83e7043a09d401e8227073202b41eb806503c600a4289810280c301c4035805f01e200cc03080a300ce01d404e811304ce098c126825120020b3a03ac0a304c601d403c8b691da501e65bf8425172101d65c18b811da5019e4b982ed15a10186038829d00d6017c0788d1b00ce346c68e826304a6093411d806119ca344c21385e103e207da038c033036a098c038806b049a01d43d384ca80eb01ac0788253045a034a038c033036a03c4035805f00e2346c7418e8b00ea01de041898680eb199c3318e871d1208bc7db8e59041239e2038c033036a01ac0338083130e01c44b98033036a03c42208e8e80e300cc4c389730c7e262a033c26301e20fb468e8d21084a176403083a30f561f24334832880c3019c0308d1304963392036c4d1165d01ae07880ed079208da032c51512f2078a02fc0f100be0ebc076405f80ca01ac02f85e704ea0eec078806c80bf01ac078805f077a08cc036c2f1035d017e035805f01e20f7c089806c80df02341c78597041231ca035c3b300be0ec406280f1015a029c1d78399081a01ac036cf0d105101ae0938ce1075207cc1464065826a141c078822880bf017c078822d045e06b202fc3af009f08bc116813e808b0114026c261028101165828b0b0de62c2201dcabd0df62a72015ca1b0df6291a011c4412039001607c8004802b27cc01189fe800b001407640138552047a008c0d71391002607380c501b10016002802700fa043421a8009036641d40ab83410306150c1178379069e0d9c0658f1107a2004432b8207203a0c841388d6c8023081c19089cd03ca283a004c33d000a0f441dc83c500260444678800902f6046a004c005004e25ac086825b19e2004c08880cb0d860022006c31721a9002632b82a9015e358c6bf849f02dd001600a800d07ba03c41ed800501520be478e9011058a0a5a002c1d9000a051c0b4816506d2058c09b80450012096c1ad4009802a00341ee80f100760f6c0098017073604942c6819301de3faa002c05f00261b0c0ec8015001a0f74078803b07b6004c08687810056064c0c6837706ea004400290d70012055c34f80ef065e184436f400987b61e0400280bf00120582002c0050222058400380770f46103c0a18665018100ae00a801303fa001408880cf01d2056c03b8160801b004c00b801501da00cc1d6802b05f20bdc026818f1e1a013c787800d2166059c7ec8160809f16247938160809b0dd41bb82f705f203b401d81d900263c3400a80791e1e164c2c480ef065e01140b2801103da0582022c099048e01c2015c0131e1a064c0c880e900f20204015815b067a25aa015c365059e0c5c6784015834200ac086818302d2))) (q (q (ReplayFast.packedGroup 6 0x40058441000a133400a80b90062386c3aa872f01c200aa00ac065025a386c62e801a801701ac5928c59047d002630b801c800b00540888029001600140358027009a00f419c800900c20d8c70b81f500890026002804d007a0594059811303ea00240ba8044800b01cc220802300a2001401a8061033a05940b48369067a096c0a48379009e0d6c56f80570076005c04d8d9b1c7a341c00f816d1c85014602580608047008c0fa804500a201ce59186f31649008e07f8005006a020c03986f306c6008c591407384b629e2014c077002b032400a8029037d01c6021802f004e07140204069801e185c036806900e2087c5634071803a0a2c19987bb15ae1d340d3406d80da01aa037c21f005d01b656886fb164900567e981570c2e060c06480150053044c0144015962a00544f981c715f901a614980670df60412033c34b007900765b887b90515004600e801080c700741114061803a029202ec01d130d016e00e82a080b3007402e4057803a02ba000c00103910156000847a80a70004817404f80023d4a026c01d169d012600e8b2e808700745734041803a2a4201fc0010a2d00f600e89c28077007432b402f803a2c12016c00101d500a600080e48013007400084350011009600e89f9165e270c0128b50804f00745a8401b803627a40b8401f8006074200bc0270ff900560e989ba8027007451f400f819219e2006c68b00b1001e07c81a88003001c12d801f024e000407a814c8003001c1308017024e03d4000812303be003400981e10d86003c0678015154e0e7430780f10229004e00680010246001c032800501ea08ac0098f4705ba1ff40af800b0239004e0178012801b00a400680010246005c0038005024e03d4282813d02aa054415f82bb045600fc03f8013005a3b7c7a284bd1052022c4e78a3f145e00e60e18a24805b086c12c4029801a001c002812701ea142c284802902aa054415a82bb06ee0cbc10d801381ea195c00940298002048c0038065000a002c016822b0242057c1dc80010246001c0328005001600b4115812102be00341e283d100fa0ddc07a84fb019e0d7c3588029007227c40528043011d00e60008435002e001c032836303fe40743328b1e805b005c0ef8127000e019407a81e1025600540128aaa801b00040918127000e0194002800b001a00b47c2812104561b0c02683b9019d00b6003800b0246049c032800501ea04f456f803f02b100360918127000e019400280f5001a04f40aa807104563e0a006c007001a048c0938065000a13ec282806900c61fa40208df70772033c2eb86c2804b012401b4001802e001c03280f5000204a4096802d007227e42208025041a18340ab83f88073001c00b812700ca03d47a78025005e032c18481811ad900be12d8006805b03d44f6402588821072007c007000a049c07a817903c1000600b8007000a049c07a81df00020554033803d1b8100060038005024e03d4285850906ca00940008151005a338c66e833d04b63e8c112822d0642003c15a85b0805b001c00280808053049c1024001804a33ac6e080e707da001c00280f501da0ef46df8aff07a60f246a68dc51b7a109c3388000804b03b400380650106006c00281190456048413b8007000a049c07a8d971b1203540a88d48802f005c5a8801f84c2001a00bcb25000e005c220825b000e01942a18a790202291a00bc0f513fd001e07a801713fe001c37d801e800f005c003810d01ea27e200fc0f513c6005e012801701ea001c0868038802f00945928127000e005c012801f135600b427d80291596071c30b861b0cf22bba00fc02d0172001c012850906aa422c3808ec10f2200bc199802116163f4c01d801f157e043c392403b800e00bc0108b0b1fa61c0408680570fce1c92017c127000e005c1a5402d824e001c00b8025021a2ba44e283550666385c5828029800e04341644025804a001c0868b1f0df62b42012c127000e005c08684fb01ba3f4c33c86170052070c0124029960a071c4e140258df62b1a003c01d004a00bc0168127037e03d400381550d860154098803a800f0154027802d005e0d8c0298757106e076c057802d005e0d8c02780530eae20dc09381bf054e1d840ed863d01ba0094014836b000e096418c8f9f03ba3f746af8d690cca0fd4150400780b6013c165800680b7049c0df802d054e04b40128d4c80a700b40178363024e37440df404f804a00b401783630052049c07a85430d62013c03d82d301860e5c074826d059e0dac05782a91aee352c06e82a702d63f4c0738bae809f00bc01683630a86013c09480550382014c3aa863d1dc21c6402d8b1f08662c1400c8a3e80b700bc012802d0df62b4422081c3158e03c46b24055805e00b407a80b9033e1bec58f4053805e1bac0128d6c809f049c0df86b1004a00a407a804f00aa195c05782a900a612ac6bd40559ce2028a029c0f50cae02bc1548d56809f1ac40168029024e06fc05e81231b761ac40968221009e261a012c0f50196092c0128029024e03d40a882d3003a009409380f502a202cc017802d005206fc68c8757106e014c4c3805b081e44046ef4053805a00bc1b181270df60e9c568863f03b5009609380290d8603d40a880cb00aa0dac866801d04fa0b747a381bf004a1ff4042811d070a014c04f405581ea) (ReplayFast.packedGroup 4 0x5fc001800706d20114050825b00ae00ec0298d3e8013000c00381650166002402280050a9a0004026803d0672172412d8056800f01140048007000227f44c6805906720072003c007001301cc0354007800a154400180651c361d5438c80b9001200042198045002606e401284410e5e001a004c0010022002419c804d0c7e2d4a004c0010006004400280651c361d443988b71008a0024001800500ca06e4000863f00260092004c003000a019470d87550e5e02e40138441000f038407f400380ee000c031806d000e005c19b8fd3001e002430b81c700dd001e7e98003000e085c30b806d00c6005c0e3806f158d001e00089dd15122a044cc8041150a02e401040038002032400380030016003400b80151fa601a200bc00100ce26a200ac7d100da0054540833700133f4c0078009158d005603683331fa6003c004806e802704640d0400d8002010c013803d06ae003402487d101e201c2006c043000200f4199800500be1a4c05a805b03d5002e064802c800708d402e4001800a125c066819b0002012c0dd8199000601dc5f6906d20f63b9c0068097007d0006000804700c6000600084cd0212066c002800b002a005c02e802700ee1b4c5f6906d00260124019809700a9004e3678005008602542f68041005e1a8400c8012802f)) (q (ReplayFast.packedGroup 2 0x2bd2004c003000e055c30b8183000200244ff898d1fa6096c4f389d70a5602840c34009801200140018065017200342208e1b0eaa1cbc070803900150036001800702ae185c0c1800500ca000401e8025038e004c017400b8006001c0ab8617000227240e38b0a800f001c004c0c501e200b2003c0010012) (ReplayFast.packedGroup 1 0x14000800300ca001c36c8183001227b44d98b25084200dc3a88b110e621f4454480c71fa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24289 : (runProg 6 (evenMask 217) (s24289,get4 s24289 0) p24289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h84 h86 h88 h100 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R (R Z5332 u84 84) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1945,Z6256,Z1945,Z1945⟩,⟨(R (R Z2653 u36 36) u60 60),(R (R Z7413 u16 16) u80 80),(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R u8 Z147 8),(R Z4252 u127 127),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1337,(R (R Z5605 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2176,Z6504,Z2176,Z2176⟩,⟨(R Z2887 u128 128),Z7688,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z483,Z4667,Z483,Z483⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5808 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z600,Z5047,Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5998,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z7156,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R (R Z6310 u16 16) u80 80),Z1975,Z1975⟩,⟨(R Z2758 u22 22),(R (R Z7442 u16 16) u80 80),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u8 Z262 8),Z4520,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1365,(R (R Z5677 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨Z2979,Z7764,Z2979,Z2979⟩⟩,⟨⟨Z508,(R Z4718 u127 127),Z508,Z508⟩,⟨(R u93 Z1490 93),(R Z5833 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6835,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5140 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1787 u36 36),Z6052,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2521 113),Z7204,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1172 u24 24),(R Z5413 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u8 Z2040 8),(R (R Z6336 u16 16) u80 80),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2796,(R (R Z7468 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z340,(R Z4589 u103 103),Z340,Z340⟩,⟨Z1395,(R Z5717 u103 103),Z1395,Z1395⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z546,Z4933,Z546,Z546⟩,⟨(R u93 Z1530 93),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3434⟩,⟨⟨Z750,(R Z5186 u127 127),Z750,Z750⟩,⟨(R u100 Z1855 100),Z6114,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2553 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4187 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1242 86) 88),(R Z5561 u103 103),(R u88 (R u86 Z1242 86) 88),(R u88 (R u86 Z1242 86) 88)⟩,⟨(R u109 Z2122 109),Z6410,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2842 64),Z7520,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4624 u103 103),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1418,(R (R Z5744 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u100 Z2270 100),Z6732,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3205 u128 128)⟩,⟨⟨Z568,(R (R Z4999 u60 60) u124 124),Z568,Z568⟩,⟨(R u29 Z1568 29),Z5962,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2447 64),(R (R Z7072 u16 16) u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3495⟩,⟨⟨(R Z906 u22 22),(R (R Z5255 u60 60) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1873 45),Z6184,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),Z7364,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,(R Z5345 u84 84),Z992,Z992⟩,⟨Z1949,Z6280,Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1345,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2182,Z6516,Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z7700,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,(R (R Z4683 u60 60) u124 124),Z492,Z492⟩,⟨(R u29 Z1470 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩,⟨⟨Z607,(R (R Z5054 u60 60) u124 124),Z607,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1128 86),(R (R Z5389 u84 84) u127 127),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1987,(R (R Z6314 u16 16) u80 80),Z1987,Z1987⟩,⟨(R u86 Z2769 86),(R (R Z7447 u16 16) u80 80),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u86 Z290 86),Z4535,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1374,(R Z5685 u103 103),Z1374,Z1374⟩,⟨Z2206,Z6580,Z2206,Z2206⟩,⟨(R Z2994 u124 124),Z7821,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,(R (R (R Z4726 u60 60) u124 124) u127 127),Z512,Z512⟩,⟨(R u93 Z1494 93),(R Z5842 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z6863,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3392⟩,⟨⟨(R Z694 u16 16),(R (R Z5145 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u100 Z1800 100),Z6072,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2525 49),Z7213,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1179 88),(R (R Z5417 u84 84) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u8 Z2050 8),(R (R Z6343 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2808,(R (R Z7476 u16 16) u80 80),Z2808,Z2808⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4596,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1403,Z5723,Z1403,Z1403⟩,⟨Z2240,Z6648,Z2240,Z2240⟩,(R Z3051 u127 127)⟩,⟨⟨Z551,(R Z4939 u84 84),Z551,Z551⟩,⟨(R u93 (R u86 Z1534 86) 93),(R (R Z5866 u60 60) u124 124),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u45 Z2385 45),(R (R Z7038 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3454⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1859 100),Z6136,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2557 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4219,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5573,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,Z6418,Z2144,Z2144⟩,⟨(R u64 Z2848 64),Z7527,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4636 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5749 u127 127),Z1425,Z1425⟩,⟨(R u100 Z2277 100),(R (R Z6749 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3209⟩,⟨⟨Z575,(R Z5021 u103 103),Z575,Z575⟩,⟨(R u93 Z1582 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2466,(R (R Z7076 u16 16) u80 80),Z2466,Z2466⟩,Z3503⟩,⟨⟨(R u86 Z927 86),(R Z5287 u103 103),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u109 Z1906 109),Z6204,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R Z5357 u84 84),Z999,Z999⟩,⟨Z1961,(R (R Z6294 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4418 u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1350,(R (R Z5647 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2186,Z6536,Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z7710,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z498,(R (R Z4699 u60 60) u124 124),Z498,Z498⟩,⟨(R u29 Z1476 29),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),Z6800,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩,⟨⟨(R Z616 u80 80),(R Z5081 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1734 u36 36),Z6016,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2511 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1135 86) 88),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z2000,(R (R Z6321 u16 16) u80 80),Z2000,Z2000⟩,⟨(R u86 Z2775 86),(R (R Z7454 u16 16) u80 80),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4542 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1383,(R Z5697 u127 127),Z1383,Z1383⟩,⟨Z2212,Z6596,Z2212,Z2212⟩,Z2999⟩,⟨⟨Z531,(R Z4732 u127 127),Z531,Z531⟩,⟨(R u29 Z1501 29),Z5848,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3397⟩,⟨⟨(R Z719 u80 80),(R Z5167 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u100 Z1847 100),Z6080,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2529 49),Z7260,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1183 88),Z5527,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2070,Z6358,Z2070,Z2070⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7486 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z354 8),Z4608,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1409,Z1409⟩,⟨Z2246,Z6668,Z2246,Z2246⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z559,(R (R Z4951 u84 84) u127 127),Z559,Z559⟩,⟨(R u29 Z1554 29),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z7059,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1863 100),Z6156,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2577 49),Z7310,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4239,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,(R (R Z5578 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R u64 Z2857 64),Z7550,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z455,(R Z4643 u103 103),Z455,Z455⟩,⟨(R Z1439 u60 60),(R Z5791 u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u100 Z2286 100),Z6770,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3237⟩,⟨⟨Z585,(R Z5030 u103 103),Z585,Z585⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7080 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3540⟩,⟨⟨Z941,(R (R Z5295 u60 60) u124 124),Z941,Z941⟩,⟨Z1928,Z6216,Z1928,Z1928⟩,⟨(R u113 Z2615 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R Z5368 u84 84),Z1009,Z1009⟩,⟨Z1969,(R (R Z6300 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2742,(R (R Z7437 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z4487,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,(R Z5652 u127 127),Z1356,Z1356⟩,⟨Z2191,Z6548,Z2191,Z2191⟩,⟨(R Z2967 u60 60),Z7736,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4710 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1486 93),(R Z5828 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6812,Z2329,Z2329⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5124 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u100 Z1750 100),Z6032,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2515 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4092 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1146 86),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2033,(R (R Z6328 u16 16) u80 80),Z2033,Z2033⟩,⟨(R u86 Z2780 86),(R (R Z7459 u16 16) u80 80),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u8 Z309 8),Z4548,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1391,(R (R Z5702 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2225,Z6616,Z2225,Z2225⟩,(R Z3021 u60 60)⟩,⟨⟨Z542,Z4923,Z542,Z542⟩,⟨(R u29 Z1510 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3422⟩,⟨⟨Z724,(R (R Z5175 u60 60) u124 124),Z724,Z724⟩,⟨(R u100 Z1851 100),Z6096,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2549 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4180 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z5540,Z1200,Z1200⟩,⟨(R u45 Z2090 45),Z6378,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7513,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4616,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1413,Z5736,Z1413,Z1413⟩,⟨(R (R Z2266 u36 36) u60 60),Z6696,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3158⟩,⟨⟨Z563,(R (R Z4976 u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1564 29),Z5926,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z7066,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5234 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1867 100),(R (R Z6174 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2587 49),Z7323,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4247,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1327,Z1327⟩,⟨Z2161,Z6440,Z2161,Z2161⟩,⟨(R u88 Z2876 88),Z7579,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z472,Z4655,Z472,Z472⟩,⟨Z1451,(R (R Z5799 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z591 u16 16),Z5037,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5990,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z7138,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩,⟨⟨Z979,(R (R Z5307 u60 60) u124 124),Z979,Z979⟩,⟨Z1937,(R (R Z6234 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z7407 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z986 u84 84),(R Z5335 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1946,Z6268,Z1946,Z1946⟩,⟨(R (R Z2654 u36 36) u60 60),(R (R Z7414 u16 16) u80 80),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨(R u8 Z158 8),(R Z4280 u84 84),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1341,Z5620,Z1341,Z1341⟩,⟨Z2177,Z6508,Z2177,Z2177⟩,⟨Z2893,Z7697,Z2893,Z2893⟩⟩,⟨⟨Z486,Z4668,Z486,Z486⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5810 u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z601,(R (R Z5048 u60 60) u124 124),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2499 49),Z7159,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3850,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1122 86) 88),(R Z5385 u84 84),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1976,(R (R Z6311 u16 16) u80 80),Z1976,Z1976⟩,⟨(R Z2759 u22 22),(R (R Z7444 u16 16) u80 80),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4523 u103 103),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1368,Z5678,Z1368,Z1368⟩,⟨Z2199,Z6572,Z2199,Z2199⟩,⟨Z2990,Z7776,Z2990,Z2990⟩⟩,⟨⟨Z509,(R (R Z4722 u60 60) u124 124),Z509,Z509⟩,⟨(R u93 Z1491 93),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3355⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨(R Z1788 u36 36),Z6060,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2522,Z7205,Z2522,Z2522⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1173 u24 24),(R (R Z5414 u84 84) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2044,(R (R Z6340 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2797,(R (R Z7470 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z343,(R Z4591 u103 103),Z343,Z343⟩,⟨Z1396,Z5718,Z1396,Z1396⟩,⟨Z2237,Z6636,Z2237,Z2237⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z547,(R (R Z4934 u60 60) u124 124),Z547,Z547⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z5863 u60 60) u124 124),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨Z2382,Z6955,Z2382,Z2382⟩,Z3439⟩,⟨⟨Z767,(R (R Z5187 u60 60) u124 124),Z767,Z767⟩,⟨(R u100 Z1856 100),Z6120,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2554 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4188 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z5562 u103 103),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨Z2843,Z7522,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4631 u103 103),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1419,Z5745,Z1419,Z1419⟩,⟨Z2272,(R (R Z6733 u16 16) u80 80),Z2272,Z2272⟩,(R Z3206 u128 128)⟩,⟨⟨Z569,Z5007,Z569,Z569⟩,⟨(R u29 Z1569 29),Z5964,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2449 64),(R (R Z7073 u16 16) u80 80),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3496⟩,⟨⟨Z907,(R (R Z5265 u60 60) u124 124),Z907,Z907⟩,⟨(R u45 Z1879 45),Z6192,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2602 113),Z7377,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5347 u84 84),Z993,Z993⟩,⟨Z1950,Z6284,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1347,(R Z5637 u127 127),Z1347,Z1347⟩,⟨Z2183,Z6520,Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z7701,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R (R Z4684 u60 60) u124 124),Z495,Z495⟩,⟨(R u29 Z1471 29),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨Z611,(R (R (R Z5055 u60 60) u124 124) u127 127),Z611,Z611⟩,⟨Z1729,Z6008,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z7174,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1132 86) 88),(R (R Z5391 u84 84) u103 103),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1996,(R (R Z6316 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u86 Z2770 86),(R (R Z7450 u16 16) u80 80),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z291,Z4538,Z291,Z291⟩,⟨Z1377,(R (R Z5690 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,⟨(R Z2995 u124 124),Z7828,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z518,(R (R (R Z4727 u60 60) u124 124) u127 127),Z518,Z518⟩,⟨(R u93 Z1495 93),Z5843,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3393⟩,⟨⟨(R Z695 u16 16),(R Z5147 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1817 u103 103),Z6074,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z7218,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1180 88),Z5516,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2051 u36 36),(R (R Z6344 u16 16) u80 80),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2810,(R (R Z7477 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4603,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R Z5724 u127 127),Z1406,Z1406⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,Z3105⟩,⟨⟨Z555,(R Z4940 u84 84),Z555,Z555⟩,⟨(R u93 (R u86 Z1535 86) 93),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u45 Z2386 45),Z7049,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3455⟩,⟨⟨(R Z773 u80 80),(R Z5194 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1860 100),Z6144,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4223 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6420,Z2150,Z2150⟩,⟨(R u64 Z2851 64),Z7529,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R (R Z5750 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u100 Z2279 100),(R (R Z6764 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u64 Z3216 64)⟩,⟨⟨Z579,Z5024,Z579,Z579⟩,⟨(R u93 Z1590 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,(R (R Z7077 u16 16) u80 80),Z2472,Z2472⟩,Z3505⟩,⟨⟨(R u86 Z928 86),(R Z5288 u103 103),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R Z1920 u103 103),Z6208,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z5358 u84 84),Z1003,Z1003⟩,⟨Z1962,(R (R Z6295 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4427,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z5648,Z1353,Z1353⟩,⟨Z2187,Z6540,Z2187,Z2187⟩,⟨Z2946,Z7716,Z2946,Z2946⟩⟩,⟨⟨Z499,(R (R Z4700 u60 60) u124 124),Z499,Z499⟩,⟨(R u29 Z1483 29),(R Z5824 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6807,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3326⟩,⟨⟨(R Z617 u80 80),(R Z5083 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1735 u36 36),Z6020,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2512 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1137 86) 88),(R Z5403 u84 84),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z2001,(R (R Z6322 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u86 Z2776 86),(R (R Z7455 u16 16) u80 80),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z300,(R (R Z4543 u60 60) u124 124),Z300,Z300⟩,⟨Z1388,Z5698,Z1388,Z1388⟩,⟨Z2219,Z6604,Z2219,Z2219⟩,Z3011⟩,⟨⟨Z536,(R Z4913 u103 103),Z536,Z536⟩,⟨(R u29 Z1503 29),(R Z5849 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3410⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u100 Z1848 100),Z6084,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2530 49),Z7261,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨(R u88 Z1184 88),(R (R Z5529 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u100 Z2073 100),Z6362,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2835 u127 127),Z7490,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4611 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1410,(R Z5730 u103 103),Z1410,Z1410⟩,⟨Z2249,Z6676,Z2249,Z2249⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z560,(R Z4971 u103 103),Z560,Z560⟩,⟨(R u29 Z1555 29),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),Z7061,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5230,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1864 100),Z6160,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2578 49),Z7313,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4242 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z5580 u127 127),Z1307,Z1307⟩,⟨Z2157,Z6428,Z2157,Z2157⟩,⟨Z2867,Z7553,Z2867,Z2867⟩⟩,⟨⟨Z459,(R Z4644 u103 103),Z459,Z459⟩,⟨Z1440,(R Z5792 u103 103),Z1440,Z1440⟩,⟨(R Z2291 u124 124),Z6776,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5980,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7103,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3543⟩,⟨⟨Z959,(R (R Z5300 u60 60) u124 124),Z959,Z959⟩,⟨Z1930,Z6220,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1971,(R (R Z6306 u16 16) u80 80),Z1971,Z1971⟩,⟨Z2748,(R (R Z7438 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4503 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨Z2193,Z6552,Z2193,Z2193⟩,⟨(R Z2968 u60 60),Z7738,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4711 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1487 93),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6830,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5133,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1763,Z6036,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4111 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R Z5410 u84 84),Z1148,Z1148⟩,⟨(R u8 Z2034 8),(R (R Z6330 u16 16) u80 80),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2781,(R (R Z7463 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z310 8),(R Z4550 u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1392,(R (R Z5705 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2230,Z6620,Z2230,Z2230⟩,(R Z3023 u60 60)⟩,⟨⟨Z543,Z4926,Z543,Z543⟩,⟨(R u93 Z1527 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩,⟨⟨(R Z746 u16 16),(R (R Z5180 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u100 Z1852 100),Z6108,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2550 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1229 86) 88),Z5554,(R u88 (R u86 Z1229 86) 88),(R u88 (R u86 Z1229 86) 88)⟩,⟨(R u109 Z2110 109),Z6380,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7515,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4618 u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1414,(R Z5737 u127 127),Z1414,Z1414⟩,⟨(R (R Z2267 u36 36) u60 60),Z6704,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,(R u64 Z3169 64)⟩,⟨⟨Z564,(R Z4983 u103 103),Z564,Z564⟩,⟨(R u29 Z1565 29),Z5942,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5242,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1868 100),(R (R Z6176 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2588 49),Z7344,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z5593,Z1330,Z1330⟩,⟨Z2165,Z6444,Z2165,Z2165⟩,⟨(R u88 Z2879 88),Z7580,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z475,Z4659,Z475,Z475⟩,⟨(R Z1460 u84 84),Z5800,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3273 64)⟩,⟨⟨Z593,Z5038,Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5992,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z7141,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3568⟩,⟨⟨Z980,(R Z5309 u127 127),Z980,Z980⟩,⟨Z1940,(R (R Z6235 u16 16) u80 80),Z1940,Z1940⟩,⟨(R Z2650 u60 60),(R (R Z7408 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,(R Z5340 u84 84),Z988,Z988⟩,⟨Z1947,Z6272,Z1947,Z1947⟩,⟨(R u100 Z2660 100),(R (R Z7415 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4281 u84 84) u103 103),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1342,(R (R Z5622 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2178,Z6510,Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z7698,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,(R Z4671 u127 127),Z488,Z488⟩,⟨(R u29 Z1468 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z605,(R Z5050 u127 127),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6002,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),Z7163,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1124 86) 88),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z1983,(R (R Z6312 u16 16) u80 80),Z1983,Z1983⟩,⟨(R Z2760 u22 22),(R (R Z7445 u16 16) u80 80),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z282,(R Z4524 u103 103),Z282,Z282⟩,⟨Z1369,(R Z5681 u103 103),Z1369,Z1369⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,⟨Z2991,Z7785,Z2991,Z2991⟩⟩,⟨⟨Z510,(R (R Z4723 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z6849,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨(R Z692 u16 16),Z5143,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1789 u36 36),Z6064,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2523 49),Z7206,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u8 Z2045 8),(R (R Z6341 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2805,(R (R Z7471 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R Z347 u72 72),(R Z4592 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,Z5720,Z1400,Z1400⟩,⟨Z2238,Z6640,Z2238,Z2238⟩,(R Z3049 u124 124)⟩,⟨⟨Z548,(R Z4936 u127 127),Z548,Z548⟩,⟨(R u93 Z1532 93),Z5864,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6967,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3451⟩,⟨⟨Z768,(R Z5189 u127 127),Z768,Z768⟩,⟨(R u100 Z1857 100),Z6128,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2555 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6414,Z2136,Z2136⟩,⟨(R u64 Z2845 64),Z7524,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4634 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1421,(R Z5746 u127 127),Z1421,Z1421⟩,⟨(R u100 Z2273 100),Z6737,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3207 u128 128)⟩,⟨⟨Z573,(R (R Z5009 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1580 93),Z5966,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2452 64),(R (R Z7074 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3498⟩,⟨⟨(R Z908 u22 22),Z5266,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u45 Z1880 45),Z6196,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2603 113),Z7386,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R (R (R Z5349 u60 60) u84 84) u124 124),Z997,Z997⟩,⟨Z1957,Z6288,Z1957,Z1957⟩,⟨(R u113 Z2708 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z4406,Z194,Z194⟩,⟨Z1348,(R (R Z5640 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2184,Z6524,Z2184,Z2184⟩,⟨(R u113 Z2928 113),Z7703,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z496,Z4687,Z496,Z496⟩,⟨(R u29 Z1472 29),(R Z5816 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨(R Z613 u80 80),(R (R Z5070 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1730,Z6012,Z1730,Z1730⟩,⟨(R u113 Z2508 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1133 86) 88),(R (R Z5392 u84 84) u103 103),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1998,(R (R Z6318 u16 16) u80 80),Z1998,Z1998⟩,⟨Z2772,(R (R Z7451 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u86 Z292 86),Z4539,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1380,Z5691,Z1380,Z1380⟩,⟨Z2210,Z6588,Z2210,Z2210⟩,⟨(R Z2996 u124 124),Z7830,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z519,(R (R (R Z4728 u60 60) u124 124) u127 127),Z519,Z519⟩,⟨(R u93 Z1498 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6890,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3394⟩,⟨⟨Z715,Z5160,Z715,Z715⟩,⟨(R u100 Z1845 100),Z6076,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2527 49),Z7239,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1181 88),(R (R Z5518 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u100 Z2067 100),Z6350,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2817,(R (R Z7481 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4606,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,(R Z5725 u103 103),Z1407,Z1407⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z556,(R (R Z4944 u84 84) u103 103),Z556,Z556⟩,⟨(R u93 Z1536 93),(R Z5868 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3458⟩,⟨⟨(R Z774 u80 80),(R (R Z5200 u84 84) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1861 100),Z6146,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2575,Z7307,Z2575,Z2575⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4227,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),(R Z5576 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨Z2852,Z7533,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1430,Z1430⟩,⟨Z2281,Z6766,Z2281,Z2281⟩,Z3228⟩,⟨⟨Z580,(R (R Z5026 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1591 93),Z5974,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u128 128),(R (R Z7078 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3506⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R Z5359 u84 84),Z1004,Z1004⟩,⟨Z1963,(R (R Z6296 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2731,(R (R Z7435 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),(R Z4439 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,(R (R Z5650 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2188,Z6544,Z2188,Z2188⟩,⟨Z2953,Z7728,Z2953,Z2953⟩⟩,⟨⟨Z501,Z4703,Z501,Z501⟩,⟨(R u93 Z1484 93),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5110,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1736 u36 36),Z6022,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2513 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1139 86),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2030,(R (R Z6324 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u86 Z2778 86),(R (R Z7457 u16 16) u80 80),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4544 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1389,(R (R Z5699 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2222,Z6608,Z2222,Z2222⟩,Z3015⟩,⟨⟨Z537,Z4916,Z537,Z537⟩,⟨(R u29 Z1504 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3413⟩,⟨⟨(R Z721 u80 80),Z5173,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u100 Z1849 100),Z6088,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2531 49),Z7288,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4175,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1191,Z5537,Z1191,Z1191⟩,⟨(R (R Z2080 u72 72) u103 103),Z6366,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z7495,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4612 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1411,(R (R Z5731 u103 103) u127 127),Z1411,Z1411⟩,⟨Z2255,Z6680,Z2255,Z2255⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z561,Z4973,Z561,Z561⟩,⟨(R u29 Z1556 29),Z5886,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z7062,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5231,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1865 100),Z6164,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2579 49),Z7314,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4243 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,(R (R Z5581 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2158,Z6432,Z2158,Z2158⟩,⟨(R u88 Z2870 88),Z7555,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z466,(R (R Z4647 u103 103) u127 127),Z466,Z466⟩,⟨Z1442,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z6777,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z588 u16 16),(R Z5034 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u88 Z1637 88),Z5986,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7120,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3563⟩,⟨⟨Z960,(R (R Z5304 u60 60) u124 124),Z960,Z960⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,⟨(R u113 Z2617 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z5371 u84 84),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1972,(R (R Z6308 u16 16) u80 80),Z1972,Z1972⟩,⟨(R Z2756 u22 22),(R (R Z7439 u16 16) u80 80),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z244,(R (R Z4504 u60 60) u124 124),Z244,Z244⟩,⟨Z1360,(R (R Z5660 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2196,Z6556,Z2196,Z2196⟩,⟨(R Z2970 u60 60),Z7739,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z506,(R (R Z4712 u60 60) u124 124),Z506,Z506⟩,⟨(R u93 Z1488 93),(R (R Z5831 u103 103) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6831,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5135 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R (R Z6042 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4112 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R (R Z5411 u84 84) u127 127),Z1167,Z1167⟩,⟨Z2038,(R (R Z6332 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2787,(R (R Z7464 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z316,(R Z4551 u127 127),Z316,Z316⟩,⟨Z1393,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1393,Z1393⟩,⟨Z2233,Z6624,Z2233,Z2233⟩,Z3045⟩,⟨⟨Z544,(R Z4929 u103 103),Z544,Z544⟩,⟨(R u93 (R u86 Z1528 86) 93),(R Z5859 u127 127),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2363 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3430⟩,⟨⟨(R Z747 u16 16),Z5183,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u100 Z1853 100),(R (R Z6110 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2551 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4184,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u86 Z1231 86) 88),(R (R Z5556 u60 60) u124 124),(R u88 (R u86 Z1231 86) 88),(R u88 (R u86 Z1231 86) 88)⟩,⟨(R u109 Z2115 109),Z6406,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z7516,Z2840,Z2840⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4619 u127 127),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1415,(R (R Z5740 u60 60) u124 124),Z1415,Z1415⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6716 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3176⟩,⟨⟨Z565,(R (R Z4988 u60 60) u124 124),Z565,Z565⟩,⟨(R u29 Z1566 29),Z5956,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5244 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1869 100),Z6178,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u49 Z2589 49),Z7346,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3724⟩⟩,⟨⟨⟨Z141,(R Z4250 u127 127),Z141,Z141⟩,⟨Z1335,(R (R Z5595 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2172,Z6496,Z2172,Z2172⟩,⟨(R u88 Z2882 88),Z7582,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z478,(R (R Z4663 u60 60) u124 124),Z478,Z478⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5804 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z594,(R (R Z5039 u60 60) u124 124),Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z7143,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3569⟩,⟨⟨(R Z983 u84 84),(R (R Z5310 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1941,Z6244,Z1941,Z1941⟩,⟨(R Z2651 u36 36),(R (R Z7409 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z991,(R (R Z5344 u84 84) u103 103),Z991,Z991⟩,⟨Z1948,Z6276,Z1948,Z1948⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4300 u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1343,(R Z5627 u103 103),Z1343,Z1343⟩,⟨Z2181,Z6512,Z2181,Z2181⟩,⟨Z2916,Z7699,Z2916,Z2916⟩⟩,⟨⟨Z491,(R (R Z4681 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 Z1469 29),Z5812,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩,⟨⟨Z606,(R (R Z5051 u60 60) u124 124),Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6004,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z7168,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1125 86) 88),(R Z5388 u84 84),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z1984,(R (R Z6313 u16 16) u80 80),Z1984,Z1984⟩,⟨Z2763,(R (R Z7446 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u86 Z283 86),Z4527,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1370,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1370,Z1370⟩,⟨Z2205,Z6578,Z2205,Z2205⟩,⟨(R Z2993 u124 124),Z7794,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z511,(R (R Z4724 u60 60) u124 124),Z511,Z511⟩,⟨(R u93 Z1493 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6850,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨(R Z693 u16 16),Z5144,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u100 Z1799 100),Z6068,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2524 49),Z7209,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1177 88),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u8 Z2046 8),(R (R Z6342 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2807,(R (R Z7472 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4595,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1402,(R (R Z5722 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z550,(R Z4938 u84 84),Z550,Z550⟩,⟨(R u93 Z1533 93),(R Z5865 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z6984,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3452⟩,⟨⟨(R Z771 u80 80),(R (R Z5190 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1858 100),Z6132,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2556 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4211,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z5565 u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2140,Z6416,Z2140,Z2140⟩,⟨Z2846,Z7525,Z2846,Z2846⟩⟩,⟨⟨Z429,(R Z4635 u103 103),Z429,Z429⟩,⟨Z1424,(R (R Z5747 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2275,Z6744,Z2275,Z2275⟩,(R Z3208 u128 128)⟩,⟨⟨Z574,(R Z5011 u127 127),Z574,Z574⟩,⟨(R u93 Z1581 93),Z5968,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),(R (R Z7075 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3500⟩,⟨⟨(R u86 Z926 86),(R (R Z5282 u60 60) u124 124),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u109 Z1905 109),Z6200,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z7395,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R Z5355 u84 84) u103 103),Z998,Z998⟩,⟨Z1960,(R (R Z6293 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4410 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1349,(R (R Z5644 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2185,Z6528,Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z7708,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,(R (R Z4698 u60 60) u124 124),Z497,Z497⟩,⟨(R u29 Z1474 29),(R Z5818 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6795,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3324⟩,⟨⟨(R Z614 u80 80),(R Z5075 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1733 u36 36),Z6014,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2509 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1134 86) 88),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1999,(R (R Z6320 u16 16) u80 80),Z1999,Z1999⟩,⟨Z2774,(R (R Z7453 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4541 u60 60) u124 124),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1381,Z5694,Z1381,Z1381⟩,⟨Z2211,Z6592,Z2211,Z2211⟩,⟨(R Z2998 u124 124),Z7838,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z522,(R Z4731 u127 127),Z522,Z522⟩,⟨(R u93 Z1499 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3395⟩,⟨⟨(R Z718 u80 80),(R (R Z5162 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u100 Z1846 100),Z6078,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2528 49),Z7248,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4163,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1182 88),(R Z5524 u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u100 Z2068 100),Z6352,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2820,(R (R Z7484 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z352 u103 103),Z4607,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R Z5727 u103 103),Z1408,Z1408⟩,⟨Z2243,Z6664,Z2243,Z2243⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z557,(R (R (R Z4949 u60 60) u84 84) u124 124),Z557,Z557⟩,⟨Z1553,(R (R Z5869 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z7057,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨Z776,(R (R (R Z5205 u60 60) u84 84) u124 124),Z776,Z776⟩,⟨(R u100 Z1862 100),Z6148,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2576 49),Z7309,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4238,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5577,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6424,Z2152,Z2152⟩,⟨(R u64 Z2854 64),Z7546,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1437 u60 60),(R Z5752 u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u100 Z2283 100),Z6768,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3229⟩,⟨⟨Z581,(R Z5029 u103 103),Z581,Z581⟩,⟨(R u93 Z1593 93),Z5976,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2483 u80 80),(R (R Z7079 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3538⟩,⟨⟨Z936,(R (R Z5291 u103 103) u127 127),Z936,Z936⟩,⟨Z1925,Z6212,Z1925,Z1925⟩,⟨(R u113 Z2614 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1005,Z1005⟩,⟨Z1966,(R (R Z6298 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2734,(R (R Z7436 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4455,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1355,Z1355⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨Z2965,Z7734,Z2965,Z2965⟩⟩,⟨⟨Z502,(R Z4707 u127 127),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z5827 u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6810,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5122,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u100 Z1749 100),Z6024,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2514 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1140 86),(R Z5408 u84 84),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2032,(R (R Z6326 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u86 Z2779 86),(R (R Z7458 u16 16) u80 80),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u8 Z308 8),Z4547,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1390,(R Z5701 u127 127),Z1390,Z1390⟩,⟨Z2223,Z6612,Z2223,Z2223⟩,Z3018⟩,⟨⟨Z539,(R (R Z4918 u60 60) u124 124),Z539,Z539⟩,⟨(R u29 Z1506 29),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨Z722,Z5174,Z722,Z722⟩,⟨(R u100 Z1850 100),Z6092,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2532 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4179 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R (R Z5539 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6374,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7512,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z366 8),Z4615,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,(R (R Z5735 u60 60) u124 124),Z1412,Z1412⟩,⟨(R (R Z2263 u36 36) u60 60),Z6692,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z562,Z4974,Z562,Z562⟩,⟨(R u29 Z1557 29),Z5922,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z7064,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5232 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1866 100),Z6172,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2586 49),Z7318,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4244 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R (R Z5584 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2159,Z6436,Z2159,Z2159⟩,⟨(R u88 Z2873 88),Z7562,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z471,(R (R Z4648 u103 103) u127 127),Z471,Z471⟩,⟨Z1445,(R (R Z5795 u103 103) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2306 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z590 u16 16),Z5036,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u88 Z1643 88),Z5988,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7124,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3564⟩,⟨⟨Z962,(R Z5306 u127 127),Z962,Z962⟩,⟨Z1936,(R (R Z6233 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2628,(R (R Z7406 u16 16) u80 80),Z2628,Z2628⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R (R Z5372 u84 84) u127 127),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1974,(R (R Z6309 u16 16) u80 80),Z1974,Z1974⟩,⟨(R Z2757 u22 22),(R (R Z7440 u16 16) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z247,Z4519,Z247,Z247⟩,⟨Z1362,Z5675,Z1362,Z1362⟩,⟨Z2197,Z6560,Z2197,Z2197⟩,⟨Z2978,Z7748,Z2978,Z2978⟩⟩,⟨⟨Z507,Z4716,Z507,Z507⟩,⟨(R u93 Z1489 93),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5139,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1786 u36 36),(R (R Z6044 u16 16) u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2518 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5412 u60 60) u84 84) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u8 Z2039 8),(R (R Z6334 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2795,(R (R Z7466 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z320,(R Z4552 u127 127),Z320,Z320⟩,⟨Z1394,(R Z5707 u127 127),Z1394,Z1394⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z545,Z4931,Z545,Z545⟩,⟨(R u93 Z1529 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3432⟩,⟨⟨(R Z748 u16 16),(R (R Z5184 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1854 100),(R (R Z6112 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2552 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4186 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1236 88),(R Z5560 u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2116 109),Z6408,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z7518,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4620 u127 127),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1416,Z5743,Z1416,Z1416⟩,⟨Z2269,Z6720,Z2269,Z2269⟩,Z3202⟩,⟨⟨Z567,Z4997,Z567,Z567⟩,⟨(R u29 Z1567 29),Z5960,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z7071 u16 16) u80 80),Z2435,Z2435⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5254,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1870 100),Z6182,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2590 49),Z7351,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4251 u127 127),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1336,Z5603,Z1336,Z1336⟩,⟨Z2174,Z6500,Z2174,Z2174⟩,⟨(R u88 Z2885 88),Z7588,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z481,(R (R Z4664 u60 60) u124 124),Z481,Z481⟩,⟨(R (R Z1463 u84 84) u124 124),Z5807,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z599,(R (R Z5044 u60 60) u124 124),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z7154,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3572⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5311 u60 60) u124 124) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1943,Z6252,Z1943,Z1943⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7412 u16 16) u80 80),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24289 ok24289)
