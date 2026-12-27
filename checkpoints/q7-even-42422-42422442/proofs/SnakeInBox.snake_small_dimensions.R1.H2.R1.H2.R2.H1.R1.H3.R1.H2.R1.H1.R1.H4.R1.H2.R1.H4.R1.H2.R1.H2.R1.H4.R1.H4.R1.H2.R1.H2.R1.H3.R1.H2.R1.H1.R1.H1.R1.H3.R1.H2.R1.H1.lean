import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 101164197019656) (lf 114912724082885) (lf 114912724082885)) (lf 139104127639757)) (node (node (lf 9731907717) (lf 13087637548) (lf 9731907717) (lf 9731907717)) (node (lf 134702322573477) (lf 131955623329876) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 135249863294996) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 114908697043081) (lf 900827140072210486) (lf 114908697043081) (lf 114908697043081)) (node (lf 516147) (lf 7896071249239915102252) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 8707908139066776682552) (lf 8389402717) (lf 8389402717)) (lf 136905775554745)) (node (node (lf 1302673) (lf 6715425569931664982032) (lf 1302673) (lf 1302673)) (node (lf 55531042086981) (lf 8855337975369133785142) (lf 55531042086981) (lf 55531042086981)) (lf 15906676933) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 12080234548) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 127552476479496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298226494919463764140)) (node (node (lf 909820592747806859) (lf 13691543628) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 134151425392676) (lf 64327135043605) (lf 64327135043605)) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 123158389325902) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 8855301942174068244526) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 9076734941847163109446) (lf 6376054863) (lf 6376054863)) (lf 16980484285)) (node (node (lf 1351717) (lf 9150449830861283524624) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 8855392024062220468288) (lf 47834058006599) (lf 47834058006599)) (lf 15638257863) (lf 3522861))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 138550679928886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434573) (lf 108861046964236) (lf 62127843434573) (lf 62127843434573)) (lf 1080995317913796782)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076626847213796245654) (lf 9150404802561591132190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 127555697705016) (lf 47834326425623) (lf 47834326425623)) (lf 9298276040562678857908)) (node (node (lf 14429642899) (lf 112159850332176) (lf 14429642899) (lf 14429642899)) (node (lf 4228243487) (lf 8855446057362144362542) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 135256305746036) (lf 15101321425) (lf 15101321425)) (lf 138555110064352)) (node (node (lf 10847144907794593103878) (lf 9298113855443775946768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 8855392030659290234956) (lf 57729259986953) (lf 57729259986953)) (lf 15638257865) (lf 3350935))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (node (lf 7717953587) (lf 138551887888456) (lf 7717953587) (lf 7717953587)) (node (lf 62127843385361) (lf 101164599672846) (lf 62127843385361) (lf 62127843385361)) (lf 16175194321)) (node (node (lf 711647915559436422) (lf 107212987547678) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1515703) (lf 1116979577060179998) (lf 1515703) (lf 1515703)) (node (lf 778333) (lf 1949806) (lf 778333) (lf 778333)) (lf 135805995245751)) (node (node (lf 1237129) (lf 9150296708473952649232) (lf 1237129) (lf 1237129)) (node (lf 175926223011896) (lf 9298077846437966217268) (lf 175926223011896) (lf 175926223011896)) (lf 1990891) (lf 3178761)) (node (node (lf 15637733513) (lf 131951999451166) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (lf 1071986469458493610) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 130851011411976) (lf 130305886871693) (lf 130305886871693)) (lf 132507057823949)) (node (node (lf 13490069641) (lf 12080930868) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460773) (lf 131955757547606) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 114359276273686) (lf 5839151123) (lf 5839151123)) (lf 68727597867061)) (node (node (lf 5570224147) (lf 1135007172595253302) (lf 5570224147) (lf 5570224147)) (node (lf 1564861) (lf 9150593961442522431532) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 108864805060676) (lf 15101305045) (lf 15101305045)) (lf 16712114361)) (node (node (lf 1581201) (lf 7822230214356251344912) (lf 1581201) (lf 1581201)) (node (lf 97926681115943859833552900) (lf 9150593966940080570422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 131953475846196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 135249057988616) (lf 44535523106831) (lf 44535523106831)) (lf 7584210991)) (node (node (lf 42334217707533) (lf 1335374) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 7895990176750040891422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 135250937036836) (lf 117112149942421) (lf 117112149942421)) (lf 136905641205973)) (node (node (lf 117110136283269) (lf 1135024766928781398) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980123837) (lf 9298059828740921819182) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 134153707094086) (lf 6375989279) (lf 6375989279)) (lf 210014640521278)) (node (node (lf 10773348927598900822020) (lf 8855337954478412857360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 9150666030031676768320) (lf 127008023044231) (lf 127008023044231)) (lf 16040911015) (lf 3522863))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458746023) (lf 116561118134336) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523123217) (lf 9002947933666353479692) (lf 44535523123217) (lf 44535523123217)) (lf 1974385)) (node (node (lf 43432789811215) (lf 16107724912) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953558581) (lf 7896071241543333707806) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 130855037943876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121147479)) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 12953575599) (lf 7527091336166825705524) (lf 12953575599) (lf 12953575599)) (lf 1843409) (lf 136355549806784)) (node (node (lf 15503581351) (lf 9298275985030361579536) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 9150593979034708475980) (lf 57729796874249) (lf 57729796874249)) (lf 136905372803273) (lf 3473729))) (node (node (node (lf 13355901063) (lf 810737552788455440) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 127552879132686) (lf 132505178579145) (lf 132505178579145)) (lf 16175145169)) (node (node (lf 783713206178758790) (lf 810742501865848876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526453) (lf 9298122870339612098590) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 130857722298476) (lf 680011) (lf 680011)) (lf 1117028513516011702)) (node (node (lf 1515657) (lf 9150359758868735950864) (lf 1515657) (lf 1515657)) (node (lf 1581241) (lf 8265096207105371308084) (lf 1581241) (lf 1581241)) (lf 1990819) (lf 3326223)) (node (node (lf 101166211170440) (lf 98967589650476) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980235) (lf 9298240000213807661152) (lf 13758980235) (lf 13758980235)) (lf 68727060930637) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 123156980039726) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510062301325) (lf 107761266884616) (lf 121510062301325) (lf 121510062301325)) (lf 132507057627309)) (node (node (lf 1006739467) (lf 13087719478) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 136354475212896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 8707745990788493377558) (lf 14295916691) (lf 14295916691)) (lf 68727329169461)) (node (node (lf 14161207443) (lf 109964249645128) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 127556503011396) (lf 16980353237) (lf 16980353237)) (lf 1711436585663037532)) (node (node (lf 303139) (lf 7084369458605781860368) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 918839882334961728) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 109963377180726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 6789041407241773760524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449927759)) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617327796375) (lf 9297942726354516951070) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 135251071254566) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664461493)) (node (node (lf 30238650327047) (lf 1117024662070427760) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564735) (lf 9150503890549486485550) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 130855843250256) (lf 123160269340830) (lf 123160269340830)) (lf 16980582625)) (node (node (lf 15369347237) (lf 9150503874056812068880) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 1008916274136858696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9076870068535266164902) (lf 3359031))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260774) (lf 136352327729216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 135249326424076) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761)) (node (node (lf 43432789794823) (lf 16644595832) (lf 43432789794823) (lf 43432789794823)) (node (lf 1405189058262908980) (lf 918821190637289502) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804653068487) (lf 130855172161606) (lf 135804653068487) (lf 135804653068487)) (lf 7986798679)) (node (node (lf 118208171532435) (lf 6641539514444890226704) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 864790089736650804) (lf 12819226783) (lf 12819226783)) (lf 1925349) (lf 3219847)) (node (node (lf 100617059360903) (lf 100066161770526) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 1080980466318344270) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052579048063176) (lf 3195205))) (node (node (node (lf 1188959098322862084) (lf 1080971122617221136) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 14227767374) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 135249460641806) (lf 132506252353737) (lf 132506252353737)) (lf 7986896979)) (node (node (lf 44531361898505) (lf 1080959575597277230) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622837) (lf 9150666011339979096094) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 114361557975096) (lf 1810635) (lf 1810635)) (lf 66528440393833)) (node (node (lf 1288081174635470870) (lf 7084333429808762830864) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 9150666023434607001652) (lf 614467) (lf 614467)) (lf 7852564549) (lf 3522833)) (node (node (lf 127555698213000) (lf 112161729380396) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928820162629) (lf 76974940848136) (lf 59928820162629) (lf 59928820162629)) (lf 59930162339885) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856010252) (lf 100067638165556) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 114358336749576) (lf 130305886822541) (lf 130305886822541)) (lf 139104127393965)) (node (node (lf 13624254603) (lf 13087801408) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 134150485868566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641320661)) (node (node (lf 46732801122323) (lf 1080976068271767587) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 9003074065242245660740) (lf 6510338135) (lf 6510338135)) (lf 16980549869)) (node (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 954868679756595264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986798631) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644899552838074382) (lf 114358605185036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192090799)) (node (node (lf 774698310208405636) (lf 14362001475) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968320663) (lf 9150395795362336374814) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 134151559610406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040563618513076)) (node (node (lf 10256777044238822162438) (lf 98965710602256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532543) (lf 1116988373153202222) (lf 532543) (lf 532543)) (node (lf 193520556818524) (lf 134155988795496) (lf 193520556818524) (lf 193520556818524)) (lf 16980385985)) (node (node (lf 125906229502117) (lf 1116971880478785552) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 963882476215320652) (lf 57729259987013) (lf 57729259987013)) (lf 132506789404873) (lf 3309881))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 117661166649416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 7674593210272011567118) (lf 53331750395921) (lf 53331750395921)) (lf 1657386792527921232)) (node (node (lf 96216999387271) (lf 774708756708950046) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 954849988058923038) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 130855843250256) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905775538359)) (node (node (lf 118209782145159) (lf 7526983229984559317008) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702584) (lf 9298023803242437673012) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925351) (lf 3482023)) (node (node (lf 12416508069) (lf 10603839518) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 1080987063388209230) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906726091) (lf 3244363))) (node (node (node (lf 1188989885118226436) (lf 10603749406) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64324987297813) (lf 16643981390) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823225868432) (lf 114359142055956) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16577880275)) (node (node (lf 1225023080250851336) (lf 1008905283517022260) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2039993) (lf 810742496161595436) (lf 2039993) (lf 2039993)) (node (lf 122060556353738) (lf 9002947957855609290808) (lf 122060556353738) (lf 122060556353738)) (lf 1693419988264583224)) (node (node (lf 14966579351) (lf 7822203192758487072784) (lf 14966579351) (lf 14966579351)) (node (lf 1663171) (lf 864791189248278582) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 3277079)) (node (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 8707502788712033533960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824881924623227781164) (lf 3391835))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 114358336749576) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639725)) (node (node (lf 1122437) (lf 11678277678) (lf 1122437) (lf 1122437)) (node (lf 134702322573461) (lf 136353669906516) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 90170020102166) (lf 5839167571) (lf 5839167571)) (lf 66528306159669)) (node (node (lf 14026940553) (lf 1008906383028650038) (lf 14026940553) (lf 14026940553)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 8781695115361749106744) (lf 6241820749) (lf 6241820749)) (lf 16712130793)) (node (node (lf 1581215) (lf 7084360451406527102992) (lf 1581215) (lf 1581215)) (node (lf 46734412128261) (lf 8855355989767643299894) (lf 46734412128261) (lf 46734412128261)) (lf 15906676901) (lf 3440927))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 129751499767816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999)) (node (node (lf 1155085) (lf 13690830915) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 9297933719155262193694) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509879364) (lf 108862657576996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104933028069)) (node (node (lf 12147925125) (lf 131954482479182) (lf 12147925125) (lf 12147925125)) (node (lf 8389107757) (lf 9150449847353957941294) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 127556637229126) (lf 778327) (lf 778327)) (lf 1139544861982818492)) (node (node (lf 29140078338053) (lf 9298023783451228373008) (lf 29140078338053) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15638257831) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 109964048269376) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 114358605185036) (lf 44535523155985) (lf 44535523155985)) (lf 131957436268718)) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 130854232637496) (lf 65426781003799) (lf 65426781003799)) (lf 2023543)) (node (node (lf 10671546503) (lf 9664315408) (lf 10671546503) (lf 10671546503)) (node (lf 516143) (lf 9150593962542034059310) (lf 516143) (lf 516143)) (lf 1843423) (lf 138555110064320)) (node (node (lf 10847144912192639614982) (lf 8855401004873196158992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 9298113888429124780108) (lf 57729796874309) (lf 57729796874309)) (lf 16175145189) (lf 3375425))) (node (node (node (lf 11208351879) (lf 734173610343907344) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 13690847308) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 108861181181966) (lf 62128917192721) (lf 62128917192721)) (lf 16175177961)) (node (node (lf 783705509597364358) (lf 1008895937332641822) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622839) (lf 1134993975838097438) (lf 16711622839) (lf 16711622839)) (node (lf 761939) (lf 2015350) (lf 761939) (lf 761939)) (lf 135805189939383)) (node (node (lf 1515671) (lf 9297870661063897497616) (lf 1515671) (lf 1515671)) (node (lf 12953575609) (lf 954862082686828596) (lf 12953575609) (lf 12953575609)) (lf 1925315) (lf 3211529)) (node (node (lf 15637880997) (lf 136350046027806) (lf 15637880997) (lf 15637880997)) (node (lf 5302231115) (lf 9298167936022699835476) (lf 5302231115) (lf 5302231115)) (lf 1941613) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 11677581358) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 134149546344456) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823917)) (node (node (lf 13490069641) (lf 12080144436) (lf 13490069641) (lf 13490069641)) (node (lf 134702322458773) (lf 136353804124246) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 1228822) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 66528306044981)) (node (node (lf 12013707411) (lf 1008911880586788928) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 114362363281476) (lf 15101305037) (lf 15101305037)) (lf 16712016057)) (node (node (lf 1843345) (lf 8855247882485865283600) (lf 1843345) (lf 1843345)) (node (lf 117111747322053) (lf 9298167919530025418806) (lf 117111747322053) (lf 117111747322053)) (lf 9003074085041038983332) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 136351522422836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 8707908112678497615880) (lf 61028331806735) (lf 61028331806735)) (lf 62129856700463)) (node (node (lf 95117487743115) (lf 639043) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407855638) (lf 8264925058224903012382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 101166210285606) (lf 134705007206597) (lf 134705007206597)) (lf 136905641205941)) (node (node (lf 954862087049461892) (lf 1080987066810892384) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 918829986730311726) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 135253218738246) (lf 778271) (lf 778271)) (lf 210014103650366)) (node (node (lf 88255274414894044026257412) (lf 9298059812248247402512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 9298276011418640646208) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577781959) (lf 3375413))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 127552744914956) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281)) (node (node (lf 43433863553039) (lf 16643981347) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524279136309) (lf 9150449838557864919070) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 134153572876356) (lf 135804116164807) (lf 135804116164807)) (lf 8121147447)) (node (node (lf 14429642887) (lf 131951059927056) (lf 14429642887) (lf 14429642887)) (node (lf 12953575583) (lf 819754093462863924) (lf 12953575583) (lf 12953575583)) (lf 876645) (lf 1135043461647171776)) (node (node (lf 12282290311) (lf 94568603549726) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614661) (lf 9298167931624653324364) (lf 114912455614661) (lf 114912455614661)) (lf 16712081641) (lf 3506497))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 129751902421006) (lf 114912724066449) (lf 114912724066449)) (lf 1085498367919587536)) (node (node (lf 1187857) (lf 900815587817930787) (lf 1187857) (lf 1187857)) (node (lf 136902151184565) (lf 8855446048566051340318) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154291384394) (lf 107764488110136) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 1117028512710705334)) (node (node (lf 101165137297544) (lf 9297933711458680799248) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (lf 8929278100447367282850) (lf 3375377)) (node (node (lf 127555698213028) (lf 100067101294636) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772246155) (lf 9298276029010826690656) (lf 15772246155) (lf 15772246155)) (lf 68727060930605) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059428) (lf 131953073193006) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323533) (lf 8707745983091911983112) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605)) (node (node (lf 5033287691) (lf 12885426211) (lf 5033287691) (lf 5033287691)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 114359276273686) (lf 16309215443) (lf 16309215443)) (lf 112434676557187077582389300)) (node (node (lf 14161436819) (lf 1117002671837872200) (lf 14161436819) (lf 14161436819)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 129755526299716) (lf 16980353229) (lf 16980353229)) (lf 1711436585663037500)) (node (node (lf 319523) (lf 8264961079325340647440) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (lf 7986864231) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 7674512144379207122956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449927727)) (node (node (lf 112709673787525) (lf 14228676692) (lf 112709673787525) (lf 112709673787525)) (node (lf 135801968418983) (lf 7527082316872943042590) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 8707745999584586399782) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104664330421)) (node (node (lf 47832447049751) (lf 86871082516496) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 954858784151945262) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 134154378182736) (lf 1843297) (lf 1843297)) (lf 16980582593)) (node (node (lf 12148056197) (lf 9298077826646756917264) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 1080973869248528456) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1908841) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 138551351017536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 7674512145478718750734) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510992464)) (node (node (lf 43433863667727) (lf 16912769148) (lf 43433863667727) (lf 43433863667727)) (node (lf 1405189058732695604) (lf 7822338308443889827870) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 122609976533143) (lf 1704016) (lf 122609976533143) (lf 122609976533143)) (lf 7986667575)) (node (node (lf 118209782145171) (lf 6715326490739862650896) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 7822284277342989189172) (lf 864796144030826654) (lf 864796144030826654)) (lf 1990885) (lf 3293443)) (node (node (lf 127005875364007) (lf 105563719991326) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1117009263874179150) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3293509))) (node (node (node (lf 9740205138888510980100) (lf 1116982327450206224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 14362001486) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178546321) (lf 7674674278363839266836) (lf 132505178546321) (lf 132505178546321)) (lf 16577896691)) (node (node (lf 44531361882121) (lf 1116988373152940067) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581241) (lf 9298239963929923944478) (lf 1581241) (lf 1581241)) (node (lf 1827027) (lf 8560226100085774745656) (lf 1827027) (lf 1827027)) (lf 66528440393785)) (node (node (lf 1288081174635470862) (lf 7379481334988652527632) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 680003) (lf 9298276004821570879540) (lf 680003) (lf 680003)) (lf 7852564517) (lf 3277077)) (node (node (lf 127555698196616) (lf 11543363628) (lf 127555698196616) (lf 127555698196616)) (node (lf 44535388872717) (lf 8707493781512778776584) (lf 44535388872717) (lf 44535388872717)) (lf 68726792233005) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 105565196386356) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 8560226073697495678984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167116)) (node (node (lf 11476787339) (lf 13422362691) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 135249997512726) (lf 1744981) (lf 1744981)) (lf 136905641320629)) (node (node (lf 10182981059645083369476) (lf 116561319460942) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575917) (lf 864786791201767470) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 114362497499206) (lf 6510338127) (lf 6510338127)) (lf 16980549853)) (node (node (lf 1368227) (lf 864770298527350800) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1080969471202017344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6912794663) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852390) (lf 123157516910646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1712209) (lf 1146892) (lf 1712209) (lf 1712209)) (lf 132507192058031)) (node (node (lf 918813498284261508) (lf 14362894422) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 7527091324072197799966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 135251071254566) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9298276040563618382004)) (node (node (lf 10256777044239291965446) (lf 100065222246416) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309039) (lf 1135002771931119662) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 135255500439656) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16712081633)) (node (node (lf 125905692565637) (lf 1134986279256702992) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1080976068271784012) (lf 40136939708425) (lf 40136939708425)) (lf 16175145191) (lf 3359035))) (node (node (node (lf 9597689991) (lf 13086867491) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 114358739402766) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241)) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297269) (lf 963857187447881758) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 134154378182736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905775440087)) (node (node (lf 7896026205551422750854) (lf 711647911196475408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 918833285265195060) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990887) (lf 3514795)) (node (node (lf 11208532105) (lf 116558836432926) (lf 11208532105) (lf 11208532105)) (node (lf 1044945627757707400) (lf 1117015860944044110) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726059) (lf 3293515))) (node (node (node (lf 9731907719) (lf 13087522846) (lf 9731907719) (lf 9731907719)) (node (lf 93091568025198314593337380) (lf 16912449614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069898653840) (lf 127553281785876) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16577880243)) (node (node (lf 1225023080250834952) (lf 1080962874132160564) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516157) (lf 9297969755648862617644) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 127555697705016) (lf 1810525) (lf 1810525)) (lf 1693419988130267192)) (node (node (lf 12819095695) (lf 8855220860888101011472) (lf 12819095695) (lf 12819095695)) (node (lf 1728707) (lf 7822284278442500816950) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3293463)) (node (node (lf 11745468587) (lf 131952938975276) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 81372987424776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091627) (lf 3490139))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 105564793733166) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 1114120) (lf 130305886871749) (lf 130305886871749)) (lf 130307900154029)) (node (node (lf 13490004101) (lf 13087653934) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 138552693194836) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 91269531746326) (lf 5704933395) (lf 5704933395)) (lf 68727329415221)) (node (node (lf 936828446616682632) (lf 1080963973643788342) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 8781713129760258621496) (lf 8389369941) (lf 8389369941)) (lf 16712130745)) (node (node (lf 1843359) (lf 7527082309176361648144) (lf 1843359) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 9150503894947532996662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3473695))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 117659824472116) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 130851011411976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211051)) (node (node (lf 24740152582149) (lf 13691805772) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424633159703) (lf 6715398556030482104350) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 114360215797796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104933028053)) (node (node (lf 14295408773) (lf 1080980471888609364) (lf 14295408773) (lf 14295408773)) (node (lf 12953559221) (lf 9298023799943902789678) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 129755660517446) (lf 6376054815) (lf 6376054815)) (lf 210014640652382)) (node (node (lf 55528894341157) (lf 7527172381168909221904) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 9298113881832055013440) (lf 127008023060679) (lf 127008023060679)) (lf 16577847527) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 112163071557696) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 8707800028486463782924) (lf 53331750412361) (lf 53331750412361)) (lf 131957436235950)) (node (node (lf 17043571204107) (lf 16107462768) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653868811560468630) (lf 864777995108745246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 135252279214136) (lf 65426780905495) (lf 65426780905495)) (lf 8121147507)) (node (node (lf 12282224791) (lf 116557896908816) (lf 12282224791) (lf 12282224791)) (node (lf 516127) (lf 9298167915131978907694) (lf 516127) (lf 516127)) (lf 15101305041) (lf 138555109933248)) (node (node (lf 12282355879) (lf 9150593946049359642640) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 8855401037858544992332) (lf 44535120437257) (lf 44535120437257)) (lf 16712016101) (lf 3408193))) (node (node (node (lf 13355835527) (lf 774708755769425936) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 114358739402766) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507057856721)) (node (node (lf 783713206245908618) (lf 1008913529518686238) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 9150539910550412492830) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 129757942218856) (lf 761931) (lf 761931)) (lf 1117028513516142806)) (node (node (lf 1220745) (lf 6641602564839673528336) (lf 1220745) (lf 1220745)) (node (lf 1581247) (lf 1008905279020580916) (lf 1581247) (lf 1581247)) (lf 1925283) (lf 3293449)) (node (node (lf 15637717129) (lf 138549069316126) (lf 15637717129) (lf 15637717129)) (node (lf 99740291179273090748661770) (lf 9150593984532266614870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68726792478765) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 116559910174766) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 7674674271766769500168) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091597)) (node (node (lf 1646729) (lf 13087703092) (lf 1646729) (lf 1646729)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 135249997512726) (lf 14430150867) (lf 14430150867)) (lf 66528305913909)) (node (node (lf 14161191059) (lf 1080969471201927232) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 7084360467899201519662) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 8560226106682844512324) (lf 16980386013) (lf 16980386013)) (lf 1121531563521933496)) (node (node (lf 1843393) (lf 9150395787665754980368) (lf 1843393) (lf 1843393)) (node (lf 125908377215173) (lf 7527172407557188288576) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 138550545711156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556295) (lf 8781713103371979554824) (lf 61028197556295) (lf 61028197556295)) (lf 7449960527)) (node (node (lf 112709673787531) (lf 1597518) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730988573316399126) (lf 8855220868584682405918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 1359910) (lf 121510330671253) (lf 121510330671253)) (lf 136905641074869)) (node (node (lf 1237015) (lf 1080987068958376032) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 7822338317239982850094) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 127557308317776) (lf 15101321431) (lf 15101321431)) (lf 1720439936224313406)) (node (node (lf 12148121765) (lf 918813494055895056) (lf 12148121765) (lf 12148121765)) (node (lf 963880284776317062) (lf 8265060189303468556360) (lf 963880284776317062) (lf 963880284776317062)) (lf 16577781927) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 123158187999296) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412305) (lf 129751768203276) (lf 53331750412305) (lf 53331750412305)) (lf 62129856946257)) (node (node (lf 25840603750411) (lf 16644333688) (lf 25840603750411) (lf 25840603750411)) (node (lf 66524816023607) (lf 9298023791147809767454) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 114362497499206) (lf 118211661586583) (lf 118211661586583)) (lf 66528440148023)) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (lf 106994141370981130044981282) (lf 3162371)) (node (node (lf 15503646887) (lf 95668115193886) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 9150666036628746534988) (lf 128106595147973) (lf 128106595147973)) (lf 16175145161) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 136353133035596) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 130851414065166) (lf 132506252353741) (lf 132506252353741)) (lf 1990771)) (node (node (lf 9346855575561) (lf 1008901984982138926) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515701) (lf 9150593953745941037086) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 7674737348549831868472) (lf 1827037) (lf 1827037)) (lf 1112522164304265398)) (node (node (lf 1302559) (lf 6641611572038928285712) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 9150593965840568942644) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3457297)) (node (node (lf 127554490237064) (lf 105564659515436) (lf 127554490237064) (lf 127554490237064)) (node (lf 1053954476615417994) (lf 76974940848136) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129722466349) (lf 3195219)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 136351119769646) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 7674737322161552801800) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590573)) (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 136355548954736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 127553416003606) (lf 14430134419) (lf 14430134419)) (lf 112434676543674628493180980)) (node (node (lf 945853788350218387) (lf 112163272900684) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 104466222563498) (lf 9150404811357684154414) (lf 104466222563498) (lf 104466222563498)) (node (lf 1135030266232471756) (lf 134153572876356) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1711436585662906428)) (node (node (lf 352291) (lf 8855256889685120040976) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 8855355995265201438784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 12214452278) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 82472767504396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449731119)) (node (node (lf 112711552868493) (lf 14362001443) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 810734799580200990) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 114360350015526) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 134705544077493)) (node (node (lf 10256632915856606773254) (lf 94567664025616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592303) (lf 1008901980485697582) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 135253889826896) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980517089)) (node (node (lf 15369412773) (lf 954842291477528592) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1135017065582280776) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3178809))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 112163608428616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 82472901722126) (lf 44535388905489) (lf 44535388905489)) (lf 1657386792662171728)) (node (node (lf 81605370723237347941498886) (lf 16912449603) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106115288719541) (lf 9150503881753393463326) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 127557308317776) (lf 135804116066455) (lf 135804116066455)) (lf 113038991888536552793096246)) (node (node (lf 100615985488007) (lf 7084261372214724771856) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (lf 1876163) (lf 3416479)) (node (node (lf 127005875298439) (lf 109961766567966) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1135023662652096590) (lf 128106595131529) (lf 128106595131529)) (lf 7449960523) (lf 3162439))) (node (node (node (lf 1188989884648439812) (lf 1135014318145765392) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864357) (lf 15033172046) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653896) (lf 101165002326036) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443662547)) (node (node (lf 10035389073414974177288) (lf 864790095440904244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16711688377) (lf 9298275992726942973982) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 8707800052675719594040) (lf 1827019) (lf 1827019)) (lf 66528440295481)) (node (node (lf 10551960982613777367054) (lf 7527055287578597376016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 3162391)) (node (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 78074452492296) (lf 59928820162573) (lf 59928820162573)) (lf 110016382146554406048989228) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 109963242962996) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 8707800026287440527368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167084)) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 7527046288075924013086) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 101166076067876) (lf 64327135158341) (lf 64327135158341)) (lf 139104664576213)) (node (node (lf 12147925139) (lf 117660831105102) (lf 12147925139) (lf 12147925139)) (node (lf 8389140541) (lf 7822284274044454305838) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 8560226107782356140102) (lf 794719) (lf 794719)) (lf 16980549821)) (node (node (lf 1400995) (lf 8265006115321614434320) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1116998268757852224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040927463) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 11142328842320922066958) (lf 131953610063926) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523156041) (lf 7674674273965792755724) (lf 44535523156041) (lf 44535523156041)) (lf 131957436268774)) (node (node (lf 918828891648401546) (lf 15033720928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 819741998834958366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 114361557975096) (lf 1761367) (lf 1761367)) (lf 9150688575524852891828)) (node (node (lf 10671546515) (lf 105562780467216) (lf 10671546515) (lf 10671546515)) (node (lf 4228309023) (lf 9150539919346505515054) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818512) (lf 134156257230956) (lf 193520556818512) (lf 193520556818512)) (lf 16712081601)) (node (node (lf 8412526040113556504708) (lf 8855391997673941401616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1117004865827618892) (lf 57729796874311) (lf 57729796874311)) (lf 136904835915977) (lf 3391803))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1163278) (lf 62128917192777) (lf 62128917192777)) (lf 16175194349)) (node (node (lf 96217938911367) (lf 819744752982736926) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526455) (lf 1008893184392675358) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 1900648) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905775440055)) (node (node (lf 1237141) (lf 7822131135164449013776) (lf 1237141) (lf 1237141)) (node (lf 175926223028284) (lf 8855355988668131672116) (lf 175926223028284) (lf 175926223028284)) (lf 1892547) (lf 3547567)) (node (node (lf 15637733541) (lf 117658348077086) (lf 15637733541) (lf 15637733541)) (node (lf 1044949476249747592) (lf 1117024657037197390) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040943819) (lf 3391821))) (node (node (node (lf 1122439) (lf 11544059948) (lf 1122439) (lf 1122439)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898621072) (lf 129752305074196) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16309182643)) (node (node (lf 9731956877) (lf 1135006073083625524) (lf 9731956877) (lf 9731956877)) (node (lf 499763) (lf 7084369473998944649260) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 134152767569976) (lf 6510321749) (lf 6510321749)) (lf 16712130805)) (node (node (lf 14966579343) (lf 9150368766067990708240) (lf 14966579343) (lf 14966579343)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3326231)) (node (node (lf 11611234443) (lf 136350985551916) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 82472499068936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873101) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 127552476479496) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091621)) (node (node (lf 1187977) (lf 12080021539) (lf 1187977) (lf 1187977)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 101165136543766) (lf 7718232147) (lf 7718232147)) (lf 68727597867093)) (node (node (lf 1543675923) (lf 1080971125167358006) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371881738282) (lf 8855446056262632734764) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369933) (lf 7674737355146901635140) (lf 8389369933) (lf 8389369933)) (lf 16712114409)) (node (node (lf 12953313425) (lf 810727102998806544) (lf 12953313425) (lf 12953313425)) (node (lf 97926681115941660810297348) (lf 1116992771199713334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 123157382692916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806791) (lf 134149546344456) (lf 61028331806791) (lf 61028331806791)) (lf 7584211023)) (node (node (lf 42332338626565) (lf 639011) (lf 42332338626565) (lf 42332338626565)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 134151425392676) (lf 134704470319301) (lf 134704470319301)) (lf 139104933028021)) (node (node (lf 14295670933) (lf 1080981571400237142) (lf 14295670933) (lf 14295670933)) (node (lf 12953559213) (lf 900815588220796974) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 130855172161606) (lf 778319) (lf 778319)) (lf 210014640652350)) (node (node (lf 10773348923200854310916) (lf 900799095546380304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 9150593972437638709312) (lf 118210990497927) (lf 118210990497927)) (lf 16040911047) (lf 3506479))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 12885540928) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 8781587004781436207116) (lf 62127843434569) (lf 62127843434569)) (lf 131407344877742)) (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 7822284265248361283614) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1605700) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8121147495)) (node (node (lf 14429708439) (lf 117657408552976) (lf 14429708439) (lf 14429708439)) (node (lf 12953575607) (lf 9150666020136072118318) (lf 12953575607) (lf 12953575607)) (lf 1843421) (lf 138554573062336)) (node (node (lf 11745419399) (lf 9150666003643397701648) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 8855446073854818779212) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481) (lf 3440961))) (node (node (node (lf 11208417415) (lf 878296495001272336) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 117661435084876) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 8781587005880947834894) (lf 123709085556937) (lf 123709085556937)) (lf 16175177937)) (node (node (lf 783713206245908614) (lf 783720904101576748) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12953526453) (lf 9298113863140357341214) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 130857453863016) (lf 778315) (lf 778315)) (lf 1117028513516142774)) (node (node (lf 1515669) (lf 774698305979777040) (lf 1515669) (lf 1515669)) (node (lf 1581245) (lf 1116991671688085556) (lf 1581245) (lf 1581245)) (lf 1990851) (lf 3244303)) (node (node (lf 15637880969) (lf 95669054717996) (lf 15637880969) (lf 15637880969)) (node (lf 15772262603) (lf 9298167937122211463254) (lf 15772262603) (lf 15772262603)) (lf 62129722662957) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 7674728314962298044424) (lf 130306960662733) (lf 130306960662733)) (lf 139104396091565)) (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 101165136543766) (lf 16309199059) (lf 16309199059)) (lf 68727329300533)) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 8707800059272789360708) (lf 14832804045) (lf 14832804045)) (lf 2072701)) (node (node (lf 123158188507280) (lf 9297969740255699828752) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111478853765) (lf 900825483825446976) (lf 117111478853765) (lf 117111478853765)) (lf 7047274567) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3195253) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 78074720927756) (lf 61028197556239) (lf 61028197556239)) (lf 7449960495)) (node (node (lf 112711552835723) (lf 14228414548) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107957927) (lf 9150368773764572102686) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 134151559610406) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461525)) (node (node (lf 47830836371475) (lf 1117024657037197379) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091053) (lf 8855355985369596788782) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 129756331606096) (lf 14967038111) (lf 14967038111)) (lf 16980582641)) (node (node (lf 11611185285) (lf 8855355968876922372112) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 8855355999663247949896) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15503777959) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 131954281152576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434513) (lf 134149814779916) (lf 62127843434513) (lf 62127843434513)) (lf 62129856913489)) (node (node (lf 25840603750407) (lf 16643981379) (lf 25840603750407) (lf 25840603750407)) (node (lf 66524816023605) (lf 9150485867354883948574) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 1622086) (lf 135804116164759) (lf 135804116164759)) (lf 7986896983)) (node (node (lf 100615985488019) (lf 138548129792016) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 7527136372163099492404) (lf 12819292319) (lf 12819292319)) (lf 1892581) (lf 3195139)) (node (node (lf 15503515783) (lf 98966650126366) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 9298239989218691383372) (lf 110514274869385) (lf 110514274869385)) (lf 16712016073) (lf 3547567))) (node (node (node (lf 1122313) (lf 107212048023568) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 138552156323916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178579089) (lf 134149948997646) (lf 132505178579089) (lf 132505178579089)) (lf 7986913395)) (node (node (lf 44531361898509) (lf 1008913530592428078) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 9298167906335885885470) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 108863999754296) (lf 1810643) (lf 1810643)) (lf 2039929)) (node (node (lf 1288081172555022350) (lf 6715398548333900709904) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (lf 7315693605) (lf 3490065)) (node (node (lf 1044936279761125512) (lf 109962706092076) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 6789032397843495747592) (lf 1679437) (lf 1679437)) (lf 68726792429613) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059404) (lf 138550143057966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 108860778528776) (lf 121509793800333) (lf 121509793800333)) (lf 130307497500845)) (node (node (lf 11476770955) (lf 12885450816) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 138554572243056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 129752439291926) (lf 16309182611) (lf 16309182611)) (lf 139104933028083)) (node (node (lf 1220629) (lf 963882483530252364) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8707908145663846449220) (lf 1826911) (lf 1826911)) (lf 1711436585126035516)) (node (node (lf 417827) (lf 9150404794865009737744) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 9298077853035035983936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986798663) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 101164465455116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 110620845065368920025317422)) (node (node (lf 112711552835717) (lf 14362632278) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 129753513033766) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298276040563618513108)) (node (node (lf 10256777044239291965458) (lf 95667175669776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592287) (lf 1080959575597367342) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 129757942218856) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980517057)) (node (node (lf 99517413499013) (lf 1080943082922950672) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 8855446071655795523656) (lf 44535120453701) (lf 44535120453701)) (lf 13282196222757368004680) (lf 3211577))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 13422411848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 9076473702282449567758) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792662138960)) (node (node (lf 96216999387275) (lf 16913031292) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 9298077834343338311710) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 129756331606096) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775538391)) (node (node (lf 118209782210711) (lf 7379409277394614468624) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 9150449850652492824628) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1876131) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 1008923970718318670) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040960235) (lf 3195211))) (node (node (node (lf 1188989885118226438) (lf 10940039198) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 64325255864341) (lf 16107044942) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008921229187940496) (lf 108861583835156) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443662515)) (node (node (lf 1225023080250851340) (lf 98966985883700) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16711688377) (lf 7084360466799689891884) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 8781587028970692018232) (lf 1728715) (lf 1728715)) (lf 66528306077753)) (node (node (lf 10671546511) (lf 783705505234534416) (lf 10671546511) (lf 10671546511)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 3211543)) (node (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 6789041405042750504968) (lf 59928551661581) (lf 59928551661581)) (lf 110016824881924623630434348) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 112162266251316) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 8781587002582412951560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8855504637150434525356)) (node (node (lf 13624500363) (lf 13690830883) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508503) (lf 774706002561171486) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045637) (lf 1343524) (lf 64327672045637) (lf 64327672045637)) (lf 139104664576181)) (node (node (lf 14295408787) (lf 123156241842254) (lf 14295408787) (lf 14295408787)) (node (lf 4094074925) (lf 7896071250339426730030) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 8707800060372300988486) (lf 6510338079) (lf 6510338079)) (lf 16980484317)) (node (node (lf 1466531) (lf 8855301925681393827856) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1135012667535769664) (lf 1630279) (lf 1630279)) (lf 16577798375) (lf 3506477))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 136351656640566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412365) (lf 107761535320076) (lf 53331750412365) (lf 53331750412365)) (lf 1080995317913796782)) (node (node (lf 918828891447050372) (lf 15033172035) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 1507384) (lf 65426781003847) (lf 65426781003847)) (lf 9298262528114529304756)) (node (node (lf 12282159251) (lf 109960827043856) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9150548926545760272430) (lf 516151) (lf 516151)) (node (lf 193520556802128) (lf 135255768875116) (lf 193520556802128) (lf 193520556802128)) (lf 16175079617)) (node (node (lf 1368103) (lf 9150539902853831098384) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1135019264605536332) (lf 44535120453641) (lf 44535120453641)) (lf 16712016103) (lf 3522875))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 7674674275065304383502) (lf 53331750363153) (lf 53331750363153)) (lf 16175194345)) (node (node (lf 6420178585566483398790) (lf 900827138461597726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953526455) (lf 1080950779504345118) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1933420) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905775308983)) (node (node (lf 10134659209) (lf 8855148803294062952464) (lf 10134659209) (lf 10134659209)) (node (lf 175926223028280) (lf 9150503893848021368884) (lf 175926223028280) (lf 175926223028280)) (lf 1892515) (lf 3383707)) (node (node (lf 15637880999) (lf 123155906297886) (lf 15637880999) (lf 15637880999)) (node (lf 1044949476249731208) (lf 1135043453861691470) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040943787) (lf 3457357))) (node (node (node (lf 13490004103) (lf 11543273516) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 134150351650836) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1108019665060905138)) (node (node (lf 9731940489) (lf 864791194952532022) (lf 9731940489) (lf 9731940489)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 135252279214136) (lf 6510321741) (lf 6510321741)) (lf 136905775554793)) (node (node (lf 999903581552427150) (lf 9297942718657935556624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734412161093) (lf 8855301946572114755638) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3359007)) (node (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 8707610875103090622472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873069) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p31840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f461ba80411d1517d62e985f48ec7041c09c40758fa220f43b180749d1710641cc4e89882e101c27c4e818af63a02743c4cb09f13a1601e80ba9d070acc15b8314906b1f0441a4079907a20342a6407780ee000403c4e81879a174273fc36d00520e1a320c5d70c8139f633987190d6d39ee10183148fd71fac3e84e798326166415281c28b37064c2cd81c29cef038c73ac18101d11e46022816a8f1f0a6c37b82770f1e1e4231fc5a51b36158431f44df8c3a158435b44dd89ba13cc26f4dd380d6374a739c48d09b539c633985850ad535c61ba8d708ecb00f472742c38ffa1d92160c2c1061e0b0a737c6b704ce1aea3c8c1931cdd1d9e3c888330ecd39be2c8805703850eae1bb83aa9cdb064c083829b038604e440fc7930ef3207c3bc429780ca0eba094c1b302520a4e14b830b052539ae28e83451cd31ca4733cd5302e139960a38afb8a5e136a57bcafb16b20c8c57b4afb863a0c6418d8afa8d830cdc28f8e2e8d771b042a986ba974b141c0548e250be6085c423879d90561e723d0c6890d1a2e922dbc7cf0f41163e2c785b69cc716240de4e61895213e272fc0950171397633986b89acb19cc2c286b899ef191c3354cf5869a0aea679ccd71a59319e2278c6699b333cc67b864b19e9319e065862b18cd313e6b2823e834f313c37b8c4a80570644015820f034d335e69986f719e11bae04a80de8dd31ba42ad86ea99ab335c66c864b19a9396e0cd81d78b5a075a72cc3491b91395e07181fd012a08ba72ac3750a12142c1ce47bf90b20c1c3e787be9ca70aac41cc8530f6720e43d94e51845208c40fe80ba9c9f025405d4e4d891e19fa417c83d105d392e04a80e09c1f383c66e4e49833a07f40104e47802a15aa34acd410dee33fa0d5c57303561a543c68831903e20c2722c2630629390e3798cfa9c83066c2d4856a8ec335bc3b04e3f80b638d24c4ce3f131e1a1c4c44e3f8d121a344e047eb907a1d8a3eac7d50fd5381e0098e069c7b07ec1274e3b8ad619e427c4e39860e1f0c42787ba90830cd41ac475590821d54422c8010a7120de42286f90eaf1d5c41b47118a021c421c2c36d07091f5641d87d49c6f06440d347b58cea13e23c7c2d10f1e20ec3da4e3583f6026c06f4e3387c613fc1fc4e31828e0306297817e817b02f400480c09c5f387c29c4e2d8a1e0e2c20e4e2b8682034c0b94dfd866a37f2714c6af0d3a15aa713c6c90e49389619185f30e2d388e18e85010a32388629d8e1f86ba0ffe40388090f950fee1fd84e507fd387627e85349c3714443528722899313243f987829c3301141cb4e17892a007c00984db09b216ac1d747518032004c29780e08e9f00143a8874e876701a41d94e158a76384e3958e119aa21ffa1d9c37709aa16ac1d94e0f997e1bd46714e0d8af60e52255c28b0255129e25384ab09f1382e299818e9c13150423e4e0780320382702c26b0629380e28784209c031ab43864dff84c60af26fec31d06b937ee6788d2d0dea34d23c5c78b0f6d37e6196832f037937de1bb814d076537d653680a913f937ce18d8d4c9be30d540c74def86ea066402380209bdb123427c4deb8b0210541ca48158f1620526f4c589008e0e623e9c7fd0fa51e2e41e878a9bcf16846f04de582160c526f1c09d01c10eb61bb83ac9bc30ddc1d74ddf81d6063a6e9c3771ba5377614085870cee1afa6edc1af0041373600c815a8eff37343bf4dd98c4609526ebc7590f0936ce6d9877e8ebf1dfc3af87ff0a79359e28e8627086e1cac3f3cd670fcd37562eb863c9ba716bc1d74dd18336075a6e7c18513a51f963f28dcd909e1ffa6e5c11f024a00826e4c1fb04a9371e28784b29b8b0ddc1d94dc38306277a6e0cdb10a7536fe1bb85af076536f60cd85af03ad36ee42787e48ee7207c3b94819906620626dcc6730d6d36de285841c9b6b20f43e847f1909e1fc23acc7590fcd1e6e421879a9b671d7c3ff853a9b63358440047f590121fd23f9c7570fe536be28984229b5b0c9c6c54dab8b9e0f7a6d4c1fb1b05213634483210e2919566cb86548f5f1ebc41c88448f57213442787aa9b4f07ec1284da58b3e17426d1c1fb0c2e06c41144da18a9e1b9a6cfc55b0ac218f26cec54f0aa218f26cdc5a50dcd366632b8d97909a213c41248298eb220a26cacd51107d364e2938d918c4e1c926c7c2c5062609626c6c19d033e0c526c5c1fb045935363138d4c9b130fa427c4d87865e18643914d858eb21db407b476f9aea0d623adc7cb01ee1d6c3b74d83835a0cac11347ad90861eb26c0c37906f613e26bfc483099135f605b81b7045d35ee1318d769af303242948d5e9aef07ec19583149aeb35843e24d73865606b41174d718b0a0e6a6b7c83b0f1d19166a4835e8c87190c2ac864481cf03246ab40e581ca00440734d6d8f860d626b5c8590f9b0d643aec75d0f991ea63ae87a89ad3149c3954d659aca1caa6b3c82b10a9359642a87a590561e923d1c84f0f45358e24684b4904f195438b88271ac3210c4204d5f866e0d746aec1731ab71f0c6acc84f0efd355e2948627068a1cac6aac1731aa7215c3c3c8090f0d3546427884c9a9f0cac1144d4d8672149c3958d4b86ba3526426884f0f85351e28d851f15c1351622583618a3614ea1afc36105f60d7a6a1c51f066e05c229fc3e7083514f629f84e10a79) (ReplayFast.packedGroup 6 0x3d027d3c5b30e193e962c381bc9f47071c0f4425785c2072c0f4425384ae0c441294fa18c1a106a7cfc1c505813e760e28f9b9d5609427ccc5ed1f2f11047ba4d7f8d9235fa11fc635047d3e566a4872884731e8c11c4f938a0221323fec1f70ff93e4624a81149f1314ac1a286d31f113e3e3148f8d868a14ac395465588ae19523d4c23f0f5210d27c5c5070e2d1efe365825d0f7e1ca27c4c1330e5a354c0ba4dd9818637623d3c23f0f0e1e9a7c3c3fd09ce14d27c2c30504f53e0e31487269f0307141284f7f8f4608fa77fc51d1dfd38962838e249efb1a4413e4f7b837a161c3864f7985f2172c0f94f7787c60ff27bac3390c4e3dce29386549ee3074467a4f6f8c1617fc2b54f3d8a463cf27b6c3390e513cfe2938f3e9ed70c8434887149ed306b4132828c9ebf02c47af4f678a520d1479f4f65835a0a327b1c5a30ba13d86314872a9ebf02ac0104f5d81b2056a7adc1ad03d13d6627a84209eaf16041cd4f558ede1c527a9c52b1e013d461ac8f4f9aea1c5a7a6c6270ca93d2e27b84209e93049c25a4d979b2e194a7a3c1bf055109f6190827d0e291e0e3d987829e8b16141cc4f43892204527a0c0d9049d3cfe313872a9e7b1b243944f3b8a52034c0ba4f399b621c4279bc1ad1e663cd638c82289e6706b41474f31891a1362797c83905513cb603180209e5718a432a4f298fc214d2793c6111e4b02d411646558caa1caa791cdd7086935561a28d550e513c862d583aa9e3f1f9c2184f1d8a4e0f8c78b47af8c6a1caa13ec7af04f93c6e4288f199ac2213278bc72b0fce10d278ac31304513c4e24684b09e230c441144f0f8a0a1a1c38a4f0d8a4e3c02785cd950e293c2637c875710a53c1e3e088568faf1f5c42b4f0586920952781c6d30e513c0619f8eff8d961ca23d4c7a90fd11fd63fa88569dfb16ac7504efb8d861ca277cc7c110913bde1f684f89deb211c3ef83fc9de701143b34ef18ac2186a777c12d0d860afa776c1c5049d20ee03483ac87a70f4c41d47739da609d43b94eeb821609ba641c06319053ba604a80fd01c53b9e0328e9e9dcb1f0c1ae41a98b1206a2771c67704dd3b8616c82be9dbf01041cb4edd89a6371276dc589008e0e7276cc5610aa21af20d4c0470735046e08d81a8908701144214ecd8af63b32769c2751da53b5e2bc87070ba13b560348de69da715cc0d44ed1824e0a42767c3e70bc11e2e13182be8ee71e2c168411b8ee6046a766c3cd0731205601882730351163e01983b9035220542c74ecb84c60d3415f4ec989da136a763c54f1bc13b161958d8a9d8702d420f4ec1824e358a75fc141022926562ce8994875f017c1d747738ee61e32212c54908f9107e20f84f108493af6308866a9907092c2d48dd0974b2e946414ebb869e0afa75cc6ed092e19ec08a4eb78a723ad63de88009d67098c1464eb184d63932757c2030ad53ab637e865d0b1539f6257839c9ce3156430d4097812e081a731c5a71b89070e02b81c29c8714242594e338ce61bf474e4e278a16106a6e7c1210229363e01d8d678af60e625d2c4c51951270e04c80ba932b197c2e848338b3e20ca4c3c9950266270a427c98713720b3c4cd4843895e35c241ec05f075920ee02f8806906719cc37f86e490570fa40504813869a363a408c3130589203e6ac8170901315dc2e847678b020e620c9c0d50ece064a1d8c5af0761201e2d083b0835706440d547fd86462e923fdc44b1acd1fe61ba8e708fef1bc472147ed8a46389a1c4c43f1c650db60c68dce835306440d441c186da0e220c9c19303810e8e1b783a28f9f1bf473e47718f9e1dc23ebc8090fad1f8640488068f8320243f047698f821da23a6c7fd0e991d4e3fe87528ef71ff43bd47df90561f7a3b6c82b0ed91ef642187bc860f210c18347dd90861f72275c84f09d51ec642787b087cb20cc1f2448b907a122a3ccc83d0f31001641d80048a9b204c2a647db902215323ecc80f0a9913ae3fb84ea8faf1fec27547bd8ff213aa245c7ed09150f963ec83e48f331f5c1f2474d8fb60f92183c7bd060d07e63cc81f8800b1d3400247538ea6001226fc7190afe137a2cdc5a70755016602c859a852f0ddc14b456f8332398a015c56f005538ae2948e2a9c330dd470c4df9833237e26f5c3751bd538361ba8e0c840f067410343ed86f20fb20dec19903790e5e1ba8396873b0dd41ce43b186ee0ec2137c19f04dd12661bd849887330dd41cc439586ea0e526dec06b1b7937a61ba8de89b0f144c6c34eab86260c4415e4ea992761b2c4a64ea7891a135a752c13d004108c63a486a50e8d08ae115830d04613a8e1e78de09d43017c6f04e9f8b4e37823e8c5810fa135ee1a68d7a9d3b16943724e9b90021fbe42187ee9cc305b40c74591833607ba086c10d09f10e1e2568e6085730db41c341c3832616440e141d780ce066c15c81d69cfb15fc73e4e9980ca37126dfc06b1b7d3a1e2688e869d2f174c406c6370a9a206c41e880c9cdb015c7364e958a1e12d270ac51d1c293a4e256816a9d230d1c15f481d906620723ddc84f0f760c1a740c5c50ad520d62d08e808f2f19cc372477d8f821df21d7c3770b420f4c1d746d58daa20d43cb44bb8dbe0b0225bc4b709de12ea747c4ed09ad3a3636f84dc87370dd41cd4e8b89ee13d426b477590761dd20e1c29b0385)) (q (ReplayFast.packedGroup 6 0x42ca854c339063a0d743e187c51aa2358485490fd21ff149c53a50fd86720c741ae87c31aa228ec3948f010d862a4487dc5cb0e19437e093826521bd43e60cf909ea1cb0ce48724dd99f1a37647fa4efb869a051453a82bf0a4e3bea7acc4ed1eb143de18e90f5951e43ce6a68a74a1531a048548715152213847808a3aa1e307fc18a50ef865606e4355828ea1db18d453a50bda17a2842845c52b211542f685e90eb93f243a66278a74a1cf188c33550e5907e212c817d02f0f99438e18e8ee49f4f1b0c7d34ea58b921c320a1c1431d4942f6508831d1bfa1f146b090bd024e29fc848850521521c5c2f19014a17b37f43e28d61063a0cac0d690bca1c306e435582929b0b36143c250df827a3d0a86ec449074210ca85ec28d0526406434090bca1b70d5c6ad8170a1b3172c86bc1ad03d50c1612d87ba846b0c1411a82a8a1ab0d040b950d384ca35da859c0dd216543460db8123052541d67128ef920e941b6063834120d9433e03180e2a19b2a441668a3aa19711a475e50c9836e393a11cc3351bfa07dc11c87c2a18f1adc14850c593be41f453a50c38a1e41fa83cc5cd20f13b966ac8ee4a183098c0e2901aa17f0e2c20f50bd8bc61c4a83ac5070be641d285dc32b062609fc11350b9863a277c6bc8a74a16f0c4c1868eaea16b0c4c186828ea167036c01050b187ba102c1ed50af81ba071c12c50ad84ce19fa855c5cf0e1924ae495892d0ad52c162f58b04a1531a0435687150a0a29fa853c717214b41a442550a3835a0a4a850c1fb202f0cac80b509f84ca008284ec32b1aee3634133856aa13705740bf50998a1e0e2c82e84b08f4f38ac1a087a6a12f141c53450959b8a0f72849c3e707d2081a848d09115213abe6c68eaf062942468098a7e9cbf00fc72f4b13866a2c4a847ce350dd6360a589c333162542361338314a117031c0b95053a0a60a52843c3151b1a07fc2b54aaba10e2cd40648aaaa11306e41155087818e032c56e508583fa038a2cace570b2a016c72b508380820e72840c41308f541fe1c5841aa0fb03242948172a0f706dc1155079838a41de04681f0a0eb02a4839c4431eed41c60ff8ecea0df0ccc3b7506d8a4a05ca835c33702e541a63ae835ca0cf0d3c18a5065835a4064146506383fe1782825c5cd20954186163835ea0bf04cc2928170a0bb13dc20d4f8b8bd23e2a82dc38b20b3049c25b505784c6051415f5055871612da829c313045d414613f822e8dbb1b6436e856aa09f01bc07d504d84c63aea825c08d209306b40f95047865606e4822c1fb04513cae31c863b0ad53ab61a18f2a83271c0c756405380a6064a7dbc51b1f6d410e27e84a48b1f15d42c74f6186863d827fbc57b1fed095e03e8256989f149c6274d558a563552799c32b1e65122e1b9848a83f306540fc43e586e20f923ccc3710f311d361b8874ca07314ac81c4f03867e3c0a7b5c5051ed51bc62d38edc8d2b1a5437886f519f940362c1900ca0130a0c8044e7d8b0a39f26c7c3d51b1d0ec603583b08adf011c2b7503f868a35646a8903ea0833d9c7088d44a07f14ac81c81710d8604b426d4f8589fe115c29d42119f0a08427a6c51d08963d3281ecde90fa2089a81dc84b0eba37f281cc3450e5140de096880ea06b0cb409386b3052140ce0e28cf49e07148c781503186360d5a817c52b1ab235440b8829f0e5140b628e8538a0571ab425a5029a04a15ac1338d76a04f09947965025839218ec6d344c9899205c2811c51f0a7638543ff86231ab239640618172a04314e480fce110e513bb61a68eeca03b13b42798f498d5a3d2280dc145069e0aea80cc3130616405e0d682289e5b094412a80951e593c561958f14a02b0cac17781ad1e2b3c547995013863a3c3a808c31106121844116500f8d3615aa806c03f044606f2805c405082a13e23b2c0fd0ec940260858ee29cfb011473e50078bae169c31e5005800e3782801c38b07bd400603080e89c6f058426d4033806615d471b4e47802e391a7ffc0fd1c953ff630d80b70c3920562ba88149ff7370438b4ff9881637a2255c4af0955046e2b9827902353fde1e689948b2b01941ee4193846e165421581929feb14ac0b94ff380c603a27f8c79d0f913fbe7158fed9ab235b27f5c2e51fd3053436f82be9fcf0bb40f44fe5829a05aa7d2c0431f4918862b086209fc7175c7204fe18332066c0f547eb86ea0ddc1ed43858ab21882039c3850fd601ca3b1c51f1f59013602687629fbf0cdc1ad43cf9bc20f3c1e681ec9fbb072c0f84fdb838e07246e24fd9838a3f5e17081f09fab049c176816a9fa70be42e5816b008607ca2fec5fd0c1215aa7e8c52f0dbe055c26d4fcf839216c2153c333054e0d6c7e6c7b30f8d3f2e2ee84f89f9311a43068513091a0e2c7d984b10a7e38a27e3c48d09653e961458fa49f8b080412a4fc386ea0de420d45fb8c0e17ec2b54fc18d3e1ac42b54fbf8a3a3bfc7088538989f07dc0658c4e9f7b156c2a786bc9f770f7c1ec85a11b89313e1a18635189d3ee60e28cf503e20c4c32f82509dff0cfc77f4fb7819211343af81729f6b14f407b87718ee2202a7d9c5b91f630e941eb4faf89ee13d426d4fad82e608663bf8538842b086417f82149a3b11f420f4d0d9a1a306c1dd8d1c9f5707141294fa98bb20fb27bcc0871ef13d061868309038e) (ReplayFast.packedGroup 6 0x29d28acc48d0a1e0e2c258515582aa39a68aa89de8bef35442fb833d1ab235447fa82a3018639a43dd5155951e039c53a4e6983ea09520aac73d22aa277c0648a74829f05540a78020837306e41a481830372277c0e28e68a2af0cf483e42a3867e14ac81c82a302e1455661c8d5513bd37b601e803f052530e654886cb14752fd62878dec97db2fb45fa80ed01e230e23fac7f5098d454e24a84f8a2a335248a7c31b06b943d61a790f49ddf14ac1a28d591aa23bba8a6c28d0b0e0a42833c26320cd3dc60fb8f70a29701bc07c5149818e355289bc5130c1a1c8a898cd51207106e60dc9138a21f048c88741b994220d0c0dc89f903ee060c4ef87b1a1161e143d2823f14e90cee19c835c846b0cec6a887b1046a1eea895c5a31ba108fe1a180cb047d42d6287841aa11f14bc0ab817e9ee318ac3d34f179b361372723c4ed09652fde0798bf69257110c06580f691df1b3424184c98a4a1322472c5271e2d017602d805d049d1d960a48f708e370c4c1408228837344e40dc832b01d60b9c0d6871b069207ec79b8d830452099c30a86190e320a4c3b28e8504aa093c00e8fe28e370cac0dc82e7035a1cdc89887331c8e098c799828d1e6e1a7c358871b033a07fc0ae8c55057e07342b5892b0dca23bc6c083430a5e44ac4724e47837203ac17381ad1c8e186438c90b50526423c6c14e47835a0cac80c82291e2a0a340ff869f0d6205940f481f30b46391c6e8513185ce0cac18783111e6d423e847816503d144b61ce8edb0082089a875c55d0ac618f2807c32b036e44da734c52b068a098c15e8c5506c71b0c0968e68837306e41b1834906a2377a2fbc6231f19104e3648d5486c717dc52681b906c606e41a38311061e0cac075900f21d606b46c18f3304520a342bf81ad1b7a423c3028413083205940f983d90b4637442e8869b1c8d43ae0dc8347201e0c44187832b01d606b46c18229051a1844847ce85002237440b285a303e5403e0dc830f0656403a813c4930dae1a6c856500f835a409c0f44e67868a14ac7338f8c837344e4174908f0372066c460900f0e8207ec19581ad226208a241cc16b05161c32156c72710720ab2847c2e921d530561dc8c1498af0d148964c5584c60aea0dcc2ed037130be1bf8d0a955705840f441b9a27243ac0d681830372098c0e58f330656098c14688c102ba048c093811d057e39243e78228837306b46de8c2f03e6168c6e8806300ce06b419580eb1556277c51d8c551e660a340dc8707024e2a4435b867309ba2a1c09986cd18ad315600380110626099c80c8d830aee02ec3028e46985f36f4075912f00ba423c55589df1476058426e8a87026631525facbf5185e03cc62d41b9865606e25f6cbf517da03bc60151358d6e0a3a875c1ad03d207ac87581ad065601f40468165051a0a4c0cf831304ca406438385791b06198c2e8855d0ab244d28a3c5bb0ad538d671a86eb045945163658d54a287060c07250eb835a0cac01b803521d506e60dc8579051d45062cf86e6a27f14941a28f030266399a89ec341225544ee1a18f3c84ff09fc18a51398bee293289bc035044d44b60fd824f1b4e030c31191291fe9409e0b2828ca01f0d240fd8d83035a409c807912ca04f06b419581fb045207ac6d385c50b7e175c84e500f83f6360c01a81ad065608a40e48165051a403c2eb9026a26b0084057861aa26730ec60280ed18b944c682385ff205144b60f987071e660a4c1338265007a44b4796512f80ba396a896c1ad0b8a16fc383856b0bae3c522fbc3550bed44ae314908b2253354c7c6512784b60a52892c5231ec1411e3059046a1eb1b7c0ab82bea1d7360c189828ca18b0c7438a4f8381863eaa2fcc12d02e117de2fb85f9058e0b6417883391f06441a2fcc5f70bf242a684d90f48bf342a42fb90eb21360ce4397835d0f8635646a885f904c63bec86250eb8bee35ca84dc31b13f135ce8758a108bef17dc17890a90d4e43446c3832d01d635cc0fd81ad1e660c3c1339019044e185430180bb1c9e00747e28e41049d35ce85485f70e5e0bc435390d11b0e0ce40d68f33052642d4187826314762a3c534845b1ae6178c7ba8a749ae72a3c6c38a6908b6284419680eb0e4635cc27680a31c9e44943b580f721362aaa892cd591aa2422c78189df1c622a1a2fbc2ed0bee1d22891c52b13bd43fe5088629151d17de854860f0bee048c08e832d21fe06b412b82291182392287fd0cd197d3e0e3e18d510bf32a4451d86cb21fe1ca22fbd0a9065a3e0c1318f648a9717e42a585f69f073e0c0fd90a9065a06b479acf350525428630790a09f0742a419681ad051a448c51d90cd06720d7c3e18d5114222a4454786cb1f05448e3079018846b08d4393504fa09e05aa890c1c904a1447e35690e1824e0a4a807d0e1201e0a4a88ec6c30c461cb275dc26305b23aea88dc5c907b9446635581b50525445e308822aa22b018402d816aa22713dc26c51118a4a357a887c1b3052544363599054a15342a4549510b811a11da884c1230519441e81889f88f5f149c3d75105808212ca854c2ed215143de19b907ca15342a487b50bd82960e9c26e5027861e0c4c81350a9a17a0c7419c90a904c60d741a687c31ab2354488289df0a563bbe81c8eef02e144163e18d511df5440e0d4910189de13dc21150fd8106))) (q (q (ReplayFast.packedGroup 6 0x369c87590b2821f1cbc0dc835103f603ac2b3892d1b92093c0e4810f0c0618f2153c2c9054d043e0fd8351049e0c5482281af03ba07640ed810f1b0e02ec00c91b384de19ec386410f9dc64024087816a925b03ac2b3835103f60c540dc80c32366369c6cf826f0016393c6c387070e1207c403780a3011a24b407a876b1aa229d45478783147546ce06d81b906a207ec18a801f1b1a03ac0e48f2f208a186430186150ad60fb433e90ed8e3e43b22b3c3511b1a07ec18a81c505c63bb41348da70ace42cc39790ea9873055411a881706a207ec4608c391b16089c0cc81af0e8e40947b78eab216643fe32e8dc89873055411a8817118203ac3a38c390332464c3089044987307ec61c8351037243fc6e4824f0cba19840e39045036206bc0ec8f2b1d560c54010867b0cee02bc7188ea51fb633b65138a4d14ea29a451d8a8714b6110c16483a119d943fe1a881fb01d6036c06e90ff036206bc7978021224b369c7558f2aa1ff036c2e580eb208a18448d490fe9e5f037406d835103f606c40d780bb00423aac79750ff85f207ca876c17d09f13cbe0fd81c9049615ac3028ece9d5709b418a4c3986a207ec0e28eed1b4e036c4608eab1b16089c2eb8199036206bc61c4eab83f63bb406d8351038a369c17180eb0ace393c3a38da30b9618e47f08c3985c630e22b3c1af006a07a200fc567003e09ba734c019001602ea61cc6dd029e3e7a40bc23502aa06e41a48183102e289c4ef8a911f360d1462b8a3b187206fc12e82cb1e5e40e25ebcd591aa2376240bc73d1cd11e8e291852717ad1dd618c8d72846b08d4508834313be422c3c388570f4504ee12e8eaa826f205c3ba80038276000c09b42359422060c1a182350372289c5268a91063235cc3e18d510f471ebc53a4235846a284211ec6a51b0d08d611e81b90f4608d439790ec846b06e45138a9314760c846fe825d05921f0c3e28d511ac23c0c7b58a8714fe123473286c3046943b65138a8f063243ca847c2c917151e8e0c18a4c847b284487682e3069e060c0dc83430e5e2934892908f02ae12ec06181bf144e0c641ae87c30f4643fc11e51258372289c1a1831906ba1f0c6a88a8f224a2a1a876c18314220d0c87651b1835e020c0f950eda1da2a4c0a281b9144e29346fe87c30f8a35446b0872b0e4e3dac28b8523150e1b0c7398a7ea35f0f8c2218434a35b06bc05b822a966b189c59a51a9806a02ea8cbc269057d3aae36582349ae70ce43dfc2cf06b505560aa89f88d171b2c3df415581d61a2c0c7868b0372289c18f8d7302aa293445e88c106720d743e18d5114ea35342938a8f1eda1cbc7558c38a2fb0b241668b6c97130b3c5c450fd889e10c2755c34d038a0514170901b1d563ee27a3c08d02d51d6e3ad835e9b87402c258468b9ae605540dc83490e66289c548831f0d1628ec61c8dc30f7f0cfc165825d0a5640e46aa87bf10a6030c0fa87b31e8e093a345cf9b1b851a0e33986e68a9b1a0c345854ca007173480150e9800e038a85cc34f211d2c0e3398fbd0dcd1ec60e2881282ab2a4c58190e902aa42e4526415593f21ec44ef8f9b02a91ec64ef8a11068207dc3d850e9960639a2848c5cf03e13e6e1a681c505ba42443c3885720723e3436186231f35424616e83450a562ec40b880c3025a3bee776831320652c0e5818a929d570c4c13490fd049d2c0e0c181b9232e289c5268b0315220b3c1af87c30f8a35446b09091109a138452683391e023db479e8a3b0d862a1c29781571ce52c0e52689f90372289c58182c7059228ec2e58a4d117a230419c917d1aa243a45088efb23523f62581ca4d0372289c1af833916061f146b08f6b14fe3aac51d8f03150e123453a85271eda1b0c7324eab8372289c4fc8a4d06be1f146b08f6b14fe172c17190e9142207140f581f11d5615bc0b286fd096d46ae1349032a353020c189826921663bb28d3c3352061465e0c18a8f232e0c848798a4ca34b0ccc81851a3837e08ea755c1c51d563e7c0bb8eec9ca70cfc3698e531e0546861348314a33f05941ef42419ab2354477783131bb108f61208303047942fe23490bea33b45c427b8e2c8b170e442c5519b8f5a09ea883c03902d52c0e42c8d510eba45f48838b029bb30d146ec505f867a417a8cccf1b1ea51e0e19f8f3e855704cc29282ab0f0605c28cbc1b9144d46562bc86b88d531aa42b551938036003405d519186f60dd42585131807e00f41464be58d961b4c5f24c3da2621f0a606cc3d181a03b462f518f86723cfa109c31b042546360e4863ca3171b2c78451898636085a8c3c3330d96149c8c2cf9506bd430617690c0a307319462180ed1831010e1488043051d460601b81e8a2ff05f46c090b2801f007400780b8a21306cc884516d8a560d140b84ff5865a1acc288872297630d147fa492d925a2f642308bb0925b113c8b64921925a189c490517d86461f0c19d8a4c978f17cc5e3517b874a0f728bcc42b0e5545de1998356841b083438951398afa15e414941b9a2720ba40dc51758c46030c1295173891a45c61c58dc6a2df20cc7ec516d88922eda8b5c3a1199945a60648d54a2cf35ac3955165833a066c128516384aa09440318e4aa2c3016c725515f8b0618728aec1c904a506e60dc9138a2ab188c39241b98372060c8aa4f738c4e113c7b9515b8c4e) (ReplayFast.packedGroup 6 0x420a929c2050bc147868f08396a4a34894913cc11244e3082927c4f709e212d2926c32d0e453ca67948856a03f407c29d524b8a3a3db2924c30f06120a3a923c51d06723882922c53d24870ffc1af524186863852915c199245543261958229219208b291fc3391c2937b66f68e4ea47b3bfc520523b8a02253a91cc50114c148de6de81f0a46b116422f8a549b9f12446e7523389fe2502726c2671c9948c61e38d0aa45f183c7fa522d80820e6a38dc32b036e434438d828ca44b489468883bb1a4548ae0ce8228a453489460892278772305a912c3c1078e34225c9c4ff09fa2e4a596c4ff09fa2cb2911c31d067548860d4841e9d7f125475f521f829a315290ecde9072a38642c28292a43716ec6e852198af215f414752178af60e6a90ac31b13f9484e19c90a4a42336c438a520f868e0d246de520d89fe13f453251e1808e4782905c6cb14711c6e195871aa41309940ad5207865a3f0439150218a3a4082902c513083518862a98620a4071c2414a4591833216428f9c19923e5480628f8db302dd47fe05980209b9f09946e74ebf84ca3afa1c2c54f070947f619b835ca3f71ad414751f98a0213fc5374e4d8d4239328fbc50109fe26ca5c6c4591719421e1959086a3eb140427e8a84a3e7066c0f451f19a3634b41e08c18a3df16041ca50838b02420a8f6c51f1b8147ae18d831d13fd47a63bf81708433147c10c8170a3cf02a44eb4d5d866e35728f2c17702d5478e2c286b6a3c30cac020804520a5477e132811d022947760a384d8a3b701840318c5495af140427f8ad6972f140427f8b96a13f363484f8314a1af0bb486b4237846e33828ecc55b0a9e1ada89ac199033e44d2852c31d214a43127f3c1ad1fcd44d62b485572269475e809831d0edd083e66f8c3b041e327a8eac51f066e474e29d877f02e53fb67f68172a3a30d043b151cf995a0a6c6454aa3866a37f48a78aa29787140427f84fd17853eb628f83371f59431e1488673229a431a8e6c7e10a7925ae18d831d12d5472628c84c69bb335446ac81fb069a3762354c2e5010e16fc8e440138026001c09546998d321aa28e5c3391ad63cf20a4c14903a20b02157c315055e093a8e4c1cd03e1471e24a91b897130c746af4b6996d22e245b74b698d122da28e2c5830379470e2b781bd0b06106a847d08f16dd44661779118a1d3002487451c18012001c07040df8032004c06f4e3b9b0238ea8dfc5850d7d46f61378314821f07ac08781e8a3770bb40d9808303d146e633d826e85570cf41554bc78a4e032c5e3519ba33621428d5c13f235546de3568ed09ca704cc72951b586323532845c343211546be6eb91aea31b14bc7394241869a09025b4c68716d12c1e1348b06a2ff0c641ae517d863a1c5a8b3c49309f1451e36b86db1edd2fa62d58e3a979707dc18f8306978f18d48d74b0785c640ca1b1cd611f150af61a681c5068a14ac819836305792c165828bcb161617b45f44b05960e17a45824b07978e2c1a7e6c25d066645dc7e682a896ab06bc5aa51258c4604f287fcd5b22ed43b619783149f870714170901a9efb0b8c15e4f2f836208aa5d3c50f08462e9c2104ced836207aa61ec5c3228d30e617c85cb03e12f9604e83ec97c7006400980e2974f0e2c23e4b898d1a2f8a5bec6770d712d5605b8226925b19f424a826e902f45dc3b5c6cb1879007e40b801f1bbd159e2b38b5522fa2d322b3c56722fa2e222b3cba705962df2156c26b057909ee0e2834d18ad055612e827a827b07141a68da6803f205c0aa801f065e04f43a242358672459a09ec2f90279089624b867e827b055400f832f102e1d140aa801f044a087c0d78221033208d40fd82ad06160d4440b81b90b961dac2b38dc9049e071c0ed8e311fb604f40bf84ed09ea19841ee842119d904f671881b91182066409e802101420fa433083dd19d9159e0aa8235003e0c2c1568225033206bc2e581b106a224b46d381f1118242cc09e81650acd24b611a81b902aa205c00f830b065e08940cc81af0ed6076c51d88c102ee037406d816b022e372c513825d149a2a4c53f82c90a0a3df2153c25d054d1dae0fd8eed2066036c460814e844b055400f832f102e08943a245678ace3caa112c23506a20554156801f102e089411590ff02aa0ab411a8817003e089411585cb03e63f841a890250616020c0bb816511823dbc2b3d0b3092e0452112c5cb03d607140e381f31fc20c2c1a882250ace37243308e31011a3f6c71881b9118200d40b0816502fe13cc08a8021015e33b22b3c1f3006a028c03781eb038a3f8407580c30496393c33590cb0876104407a876b1aa228ec781803502fa05dc8bf8e17150d0ab60aa801f065e205c3a3410f811a174200fc235102e0554087801f1b1630e43078744803f043c11a835102aa07ec0dc80eb125a0c546c6825b1872183c82281b1035e3cbc00f85671b92093c3118f2b037e19dc39184ed02fe04b47188a3b067e2f941564567835e06c41a881fb0acd3cbe307835103f6071477682691b4e393c85986610a263f0a61cc10f102e1d22496c10f102e1d122b3cf2f224a42ca087c23506a205540fd8c39062a36340878d8b044e183c30181af0ace24b46e4918d049d24b60dc835103f60c5400f86030c32363406d90b307da044c876456786a207ec0e28eed04d2)) (q (ReplayFast.packedGroup 6 0x245e2d983da91234b24464487591223c0c45d48719002216e6b08f6a90634aec460466580564afc44e459788b214ea2b9c6c32495127e1bb837508e6477224ec37906ea3e8223ac37706ea02341ec440f805622721b5c52d09ad05be6ca90128203322c66740598a5a1362019c3491c7900ae1ba836b08ea05bc24e81e703c20dac65f8cad00561e246b7805902c2473a015c37502de127466381e5193e103c66f80330056082461d8101001d12761b58375093d103e24e840f0cca3372207c16f02060de42b9840f06f6165c27c478d98a2131461a4597876a382224ec36b06ea12722b9c16f02060ed433392c708fd127e66e849d8772331a23accd3076e331a216ccc70776333a013c0271da615cc13a878d10621a4a0b7c16f06d60eec1ba8cc686d70ddc667416fa59605bc334837706ea489a0b7c3b50aba0ddc1ba816f24523b5c610416f86ee305c0b7836b074210b48c8891a885b0ed496592cf08e90dae613887109422fec1da85550aba0dd41bb9229184217440b7870318520ddc60b84c502ba2ff20b7c16f124e158c2ae891d0c7a4b320b7c8750aba0ddc965843b184e305c43892cf0ac60dec48b83ef125230a426b84dd0a2e14bc096863d184a24840b7891b0c4e24920b7c66f0b2e15c424e849f02de248c2168eb51c3905be1b586270c4a387442d88e10fb61ffc6ac84eb02de024c3a6492986ea0ddc9148c21076a15542ae92b4922f0ed423a48758aaa15741da837506ee48a461085d10ac60dec8c884b109da144430d8c2310ea1c0c26b4875922e249c2f4892890e30dd4608486790e221d42f58866a59f4b1c96552cd8c4e3092965c37706ea4b2c6088c17076e3062965c37706ea4b2c1df83c51a114b2e1bb83751a160eec68d52c9889622b2963c37906f615142a084f8982b0f1c60a4f6584c60cac7b2521f85b2487a962c195032e0c1a94ec34125394b0e0648bb0a58306b411551918a1e464295fc37706ea173c04683daa57b113448a52bb8a86151c6c051dd81120f62671c52f23b9070625081c09917338c2628c8aa573175c2ed8254a56f153c2ac861ea56b1c0c2e8407181da01c2723c48d1c8e3cc2959c6b31da14ac619185eb0a021c5a7a2c4b31e8a12d2957c5ab0ff14ab61d284d68beb19342fa52ab8686140481052a9885a13aa7f4c5011fd139fe03280e292270bb42b7490192261b2c4804be986ee2fa203ac0751cfd12ae02384aa976f2edc5d9843f175d4a9e2c29232a54b115c2f48ffaa5471bfc72e4fa7867214047d352a189fa40b294fc6291c294a7623180c7252d4a6e19b851f1c413dc60698f70a5330c8c2f58ffaa52f147c28091d2a2ef0b348bb4c7384f231ca7cac3390a463e5491152958a3a3ca47b652938a3e14ec708903889e313dc27884b0a52313b425852878a5a3cc293dd27b135211444d7527b88be11645d7501f8a3a407a91dc50f0961269622e8463134948ce2848d62a0a70cac0d690529fd3147418e83390a761ffc400880b1aa235843ae8f6d0e2a0d6c3618681058e1c327d3c31d205a4084400880b1ac21d7486286f306b53b4613182d91da120de41b90c49e9f0c742f58f4f229d3df6353924c9b2320a440245f989c248cc91d84fd128a4a1c2fc893d067236444a686a51b0e24d418d872f129649ec1638f7d0bc60d743e187c91aa220a47b68fa70cb13df693d82c7247648cc27e89451b2225343528d87126a17e449e872f12960c6c19c84e11fea386c49c830b06120b2449d8fe91efa251a93dd23b246613f44a28d91129a1a946c389350bf224f4397894b06360ce41ac87c31aa23cfc4a14d918bf224f419c923b246636442f1860d12963d344a14d918bf224f494384fd128a48ec7fa89391ad70c649464afb867235ac79f45f9a47613f44a28733129a3644246927b0d861b2c49d85f91266055c57d45f9a4761cdc6c8894b1286189c93d86c3250e13842728f6710aa1d64218839f0bf2137293dd23b0e6e252c93d8d93128549ee42b87e124761cdc93d894a9b2348ec399894d0e6e252c94384e1128e1b244a1928b1b2147368e687ca9efb352c7b08f031eda24dc49d86c3038a3df2947c5a107554a3629e83ff1ae54a2e708853ca513112c4a15287928610ec27e894510ba218491d923309f6112c222894b127e3f241c5860d240a13dc20f8099128e4a1c19780b9007a1c7425c52878c1a3fd449c8e1b0e6e4a164a6893d23970c6416791caa507180476752818c261abc391527f868a3cf23dfc3190f7d49f60698f22a4f7250c225853c8bf3215c3c383450a3a17e293cc5190a7149de1a19020a15f0d44857510d824e443286cc2ef21b141e61709078a3570b848d547a38a3a1e8a887c2ed221d425e28090968f5f0d0c3d7422584da0892378c0690de149d60138ca4a0470d148114f2da2ca3cb2108c31f04213cde1958f369ff714047fd4fd381063f4a7dcc34d1f7149ce19f8b10a4e340ec7124e138a3a384c29c526fa44a47c4936cc1107863082935c28f10860a3211bc237195949a67df8a40a4cf0c8c38a52658a02235a931c14d1d1949868728e24a4bf38944f6511f85e2447a92ec011000e02fa75fc11d1d7d48b62bd922ca3a3031c8e8525b962244fc58f50d5818e435292cc8010a75495e0088007017147a68f4853aa4ab01041cc50838832) (q (ReplayFast.packedGroup 6 0x38a448a85a50b3a00cc07e8e4f0c321c34464516584aa459471c51ff8022001c05d51e98f9a37a488f51dd824e48ca8cac26305b20a428a3c3371dca435287fc52108920e8421b50f984064a0a875c45f0a7942de27f8337216717cc74d50a79ab638aa84fc5791b711dfe96187718efe0d8207cc77101f1427628c8f5ea10f028c07a4151892a054426d50298a3e435274dc31d214d1d5628e84fd0eaa3daa29bc4830a6e3a6c25243f383f60fca7f1c1fb1b920fce1278d8b07e6089a5c0c38b17013f266ac8e2a9f8349f4715421d843a088418a4cb18b3e19ec2b54c85853e0a6c658429d991a0a746424073810a01fc010404f80520f14027807280e301941d64025809600940384f6f863a47f27afc4fd0a713a9e2968ea69e5b147c8f44f2b8082420c1ce8ecb8b0a1c8a757c5d901320fb2007c00f210d3a8e00792069d03003c87c4e49801e427a34cc00f0d31053e007814e8287003c0a14e41801e451a71cc00f216538a6007909c9bb7003c7574dcb801e42da6e0c00f1e59365600790289b03003c7f14d27801e3dba690c00f1e551b7600786dc98db003c6e545fb801e17ea61ec00f1f9117f600785fc974f003c7e04931801e3d7a48dc00f1c9124560078e409223003c714456b801e15aa010c00f0041241e6f0855907d9109e2138c6d0852349a213c4270856318a480c05f1d452386280851d204214e417d921090df140428e886e91bf00ec1cb48d78dfa1aec6b284b291a3003c8f98c3c9177003c8f988ba919306343a048c18e0e465245dc5bf1d0122ce71c8358915b0be43a148918b3e1b92433c54f0dc90d8622683608ccb37f46ad908a893f118c710449d801e08b411480951bb50fde189830d05190fd600780ad23fd0fce00785831fc50dde1bb83f318860fc461f43f387ea0fdc68543779a5e31341f98d12860327e42f68a8e85fb0bf41ad402b866e0862007c00f10ce0ce495d88c1060223847b6902110ae1f8429e9265093a2242007c00f0cca1b0c1bb802b12010dde24f8377029a1372452c7af1aa638aa44ec3192535226616c8eca893f003c18088df10ce0ce495d88c10602238424f8f6d1aaa214c42b87f30fc222ec810853d09c6472421488ac893f22ec33286c911a1003e44c92bb0602003c24f818e91334aec00786650e912236172824090630ce48a74301860220c243ac3391c5d0dee222928c86030dec433866511a23e9c46b85111b0214bc45d91cb060222321bdc867030a0dec19c88c10a3a22cc81690210ffe202c3618d510eba22ec43a8881069e051446882e50f1645fc446437b86ee0dec671488587423482440c6c91ed921ee291848309fa14d43ff8d510fe21c9495484c690cf003c44c449da05a127429e4861867214743f5c50120b11876231853c8ac735646a88d4312363db22aec6351c25155618e86c085ab0d1c16a44b98a3a3d82207c463003b0d0c94f40178692369a007c00f0312060c43d8861110a422c3c388570f5e22b2007c189001e12e400b801d114a39621bcc51d0b2d0dd67948efe860f38443f642d585aa1e2a12dc36903e5003e1b2800e840f3704426400f8312003c0c1801d0ac6081c207843b031a23041b3831504b60dd443d851f110a220446b81f7064614041a0830724b10dd639b8861110a232489e887a801f0624207818d0fd6155439981830876230429e8669118211ec40288290ffe354433485b3002e003c21d84b906f20dd400e8daf01c2178c12981c50cb2241a2aac7eb081e19a40c4800f0876063446085630aba155400b8379003a187433285d1011a245423d8ba711662274400891110ce2294899489d831a2304459853a8fd700ac3f5889c920f24c477f8906922b0634460818311c1244646b8d610e2e0c8c440490f868618d406588e4914b060c070486f8eaa1c5a436cd951c4912e64188623097221b4452923f113221b425c862321fd21b625c886d10de2454228891090df10fc222890e90db21b424f90ea90db12e48ee886d087e21ba8eec4b908b24af287fc18321fd473e311923e99bf0cfc70a465b8a6611da25cd0eb0cb6198425c465b8cb6188c46b85011c2a0ce41a28899030621ea32dd0eb06f20dd421d84b90cb6106c66f84fb0a3a235c31191cf1132384c1a2818710f5473e19c872b1a92488a32dd0eb0cb610ec1bb8375115a11141eb889ca3230cdc8a74475868a384a207c475081d43fe4528e15068a21ea7c5c31d1f15416618e8e2ea0af0b2418c90ff20bd3e861718f9e9eab14047aa436386c61f12459c4fd1165269693d84571349303e1e08c0e91bf00ac46f47df8fbe20127bbc3a1086120de16786890d8620da7aac31d25353c661ff835a9da70cd41ae449d887613ec24e88a49d6b146c71ec43f0a75382678c88008fd702343f54d6f95560aea470c51b0a3e238266fc861089a22b2452c4ff114932fe1a790568f9b1ab482c44b98a261272180c127097109f61678689063a213413e884b06021f323d3c1f701a61e9a656c4411eed322e307904498a335d47ef4925864a249261dc6a7065a0a4225cc37506f61acc28884b898531a1c61242ab84ba0b2c36682aa984b0c747aa4bfd86421dbc7b54bfb898a3262494c5110965249e80c8f32924b098c16a829092470bbc85149218686384a48ec3392041246e09686c309b9) (ReplayFast.packedGroup 6 0x13a2b4c6451f1d0d5e28d8e20845f0cbc645420b84160cbc6c683650662082c197819d033216741a8834f06ae21dc3328569045e178c46288830b23147475645698b3a0d44198834f10ee0d5c332820b065e15a407580a3111e464c28986191b0e2174384859100de03ec3b688050a79223e2b4874890ef082c197860f24550d5e2b48903037223e4485831905920d5c3e18d5110ed222606391d490fb0c6424f4877923e1ebc476485d8e461c1c3a44499896e12622cecddf0ad31cd40c28877118a22a46ae8d56879f140474d42e785ca4842162c2d70b390a563e18d591aa2236200ac3cf002a0b1444788d305ce21743818295010e164214ac87d115e0bc414a888885cf15a445e801511b60bc446982c5111e0f3c43e88af0a0a0ccc0cf8199214a3a6c340828f06560b9a2b4c8d3058a223c00a83cf10fa22bc2828333063a0d743e587e10ad121f63618333063a066488f88db111222f416483590f8620de6a8924a8ccb118c46243cf802a0b141e7888e8ad30d844544565903618da1e7c565033615a417c8fe11176058414e434b85920c748378714852b0ccc1648bfc802b0b1444788cd052a1b2c00a4295858a157c2b486e6802b0054162888f119a0b3467f401591a62334162888f063a00548bb87c51ac20bb4444925905560d2a00ac16311a60b1400a88bd0a02199428088cd111e067c0cc83cf0d021a1c4578127052a0cac43e848d111e0ccc74a90b311410f3e18e83cf05550056469855f0aae00542b4852d106e141428388dd115e228435c8127091a48a47984837858a223c46682cd11a60ccc33288370d02309241bd1dd185222ba332c2c5111e2334469831d111221341e7c84b0eba45da162c8d30aae15a41e788cd058a22dc0a6883710ee0cdc47786b911120b3c92c8873117a199461288dd8a0a22bc0b392328ccb234c1e788cd106e21dc16288b7029a23bc4448873117a066c0cf8cf51106199446e48ef8336067c0cc82d918aa0c2489a48738a020c741678c51109920de46983cf0336067c80d8185058e0b6445e88890a020ce492c8c24858b234c1e788cd0336067c4398877203606140a2834f05b222f416288890a0220da439c2e110e523a66d8927890e7149425e88d3079e0c744399148879f234c0cd82e5242222dc0cf901b10ee149418e83cf10e704b419b88639dca05c21e7c19b05821b0c7ca42e797121cec46242ab8a024312006c00d10c62332006c2e7001a155c2b486ef05560bb435c42ab801a0b841e7887305560032471c13311dd0aae43b888f116e0bb41558888879f1bbc17383cf001923665d891751f190f3e2af8557033600542b4819905c20bb40b181670d7a144424684b3079e157c2b486e709b90b9e17388738416060442e42e7990a218c105800d058e0b841768167119a236443988dd05ce222446c888f10ee0aac45e88b70a3e0d6c3e587e11ebe22bc2888d6290e721cc46ec18b10b9236619b833311b921ce17388d306b61f146b088891f2622f2434c5010a7121960b980c30209218e17c800c85cf0c6418d88e88417003417c820a85431404852420b85ce2254466800d04160b1c150888f10fa22f48d288f70f8635648ab88a88697223c44488bd116e0aac47b42a1801a082c163835f0f86354477f888e84170b84006c19b033e06648f9834b02ca23d40b08c85001a406c6b782c122920c24361828d04162364198914f0f86354481c924b11ee238a105c87310ca218c434831b207235246b9400d90fa233418d816103360664006888f06660b346439031193a32ac61b82a10f86082c3dd4cc5866e32368e6914e990b0b9c44a434b9fc21c0c8f9819b02c20b04447829d8696321414e8c86990b0a946428caa869733146428c8c85cf0d2c00d8309033e0664173828d02ca47ca5e5c3230bd611747fd434b80360d2c43b927b00360d1c444888f0312006c198825d17961e04845926510c92f2e00d8331179621f293dc01b0692220a7c4c63501a63e22932c25d17961e04845818910b941fe234907ea26b0a34093913481ff1cac326853a80370d9c6c6400d801a006c07f80b8a4b3234c34488cca3130c9c18a48478c320cbc915479d908e212c3ce875d23120c0c1ac48419a9221025c4c8d30bd621f247ac08723e51c06284848d1ac61c0426d48db831621740c688db112a23d447b48fd85920d7a47ac33711ea45fa47bc18510ed23d63e18d5920fa22a246dc18b0e6221a447e818d030a23d446d88f7019214a45c45229a2e23782855c2e32155489e0c68894974b2e946515211829a12ea903c6a51ac545262af819b0ad21b94160480f8f86138440750199bc213726aec8a9019221da473cd5d06bd2366361819b033e406c46c814d19ea45244734ffd86120aea760c083035e07a26ffc6b31d8136a66bb89a90896269a6bbc45f08ba11144db459d838a37fa141c3491aee40641a48325050636a4111829303f642342bf92011ffa16740c18ffe9ffb025411182930afe1c640fd85d70cba3ff488a8e48a40309546c0824ea17704cc49d4e298c321d02567c463089a2b7a4acc44d08b2298a464c95b087e25622d2d20d19e64804567459d9cb2018c00b428383f60c941a4828321760c52141c1fb202e0a0c2bb816520910a0e1a48d77050607ec192908d007a434c6e0865d0bae))))) (q (q (q (ReplayFast.packedGroup 6 0xaf2482c31d08573c046a4917681ff061c295834506320d743e18d510e561ca42c98d5917620a841e780ff1eaa1a14347842a91e303fc911442b88563a5a46ac73d031d233e1748282918f0c4477748bf825a0b5245cc0c31c6122c60d68f7891571a0475248a38d5a249244dc6db0dae066a44bc201029d222e24990ac90ff18543914879810646ac03e802090bf1ab482d47e587162f821bdc4591fd10dce340892486e310e46eb817286df12343528dc31c35061e455818711e222fc873850111aa11341b788970e6e231c3f2890486df061c47888bf089a439c28088d509fa22c427f88a31e3e14f4463880b0c1a1cbc3ae90f4830f23c445f90e70a02235427e88b109fe228c1b988b906de21e41b8818686df23c445f90e70a02235427e88b109fe228c1b988b9068a0dbc44b837190fe22ac78f88c70c1a15ac3978ff51136233c1bd888a86df23c445f90e70a02235439b88c711e222fc28e836f06e23c9439588550eb222ac2258430830f217c0c38896a1cf23c445f851d21cd442618e91768fcb1f9429e50fd8a3610ca1b9c8f1117e14641b990e68feb1f2c3f0902c86e70dcc44b88f1117e1fd44638f1f11550dce1b9818910bd0dce47888bf0a02235487e88970e6e231c231837306de44248e487f3100614f2884c8f1117e140446a87330d92233a87ec8f1117e1fd4463861d10161d7427e88b109fe228c28088d510fe0cea3fac8f1117e140446a84bd0e5e1fd446750f59fea233c3ba888a90ff0c6418d888b20fe21fa78fc44b1e3d23a628088e91099439e1b983711d6d43767c6842b1761433e1f3819a8feb1fd445c50b5a4ae0eb2859c52d1ce5429e2fe8021072612ca83fc6b31b0d41c60208d709e3f149c1b783711e3d41be1d583ad0a9e001c1cc50698732242a80dc75d0ee93fee2d582969fc70e5c1ca80071d8d1dbe3b78e249fc300241cc4fcd871e3f1a3fac33906e60dbc29186c90fea3cf26afc26321e923c60c288f110f124be16691d691cb1104472490d8d021c5c2f19098920b149c1b783710c4e43f247dc53f033923c67e68d5f0e6a1cc439c834506e222ac0648fdf121a24bc452907d1aaa23c46ac86c30d961f0c4828775069a0b1447d4fdf8c4e113c4724fcd8316217a78fd18f0c4e3c7a792c6271155357e46a8f25063a062c7e6885f1abe03244554fcd8a5222aa7e4c75d1edd3dfe044816a8d9b0fa42fe44c98d9a0cf409984c89e4b063444b4f1b8a5e3cc278cc3251c893c4e78980cb018e2b7a789cb3701922ab2785c5ab12013b960d885c303e51ea60658335089a146c3d48e2106c20bfc7bf87fe82ff22540bf499d83722672757c9b3087e26ea459c33903ee0c6c4594c5198a2273a487cd9709ca243a751c50706f139e61a68f9c9ca7143c35284f1096242d4720c48f17d718040cd4be18b9211a41ef4b6d8a1a1c8a5b4cb6916da2f843488bea9c77092c04a90ce9c73140478d8efe9b330d1c8198f9f038a0c4c361915504a1365e1a1844d1b2b18d470a4d8d8c2236b2693c3351c41348627f837898db0c6c92340ff8f961f843e18d510672147428080ff079d30f6220918f0c4e365a614c5e91b292fa679f844f1b312e9e2cf92b4960f15fc2ec819a801b00345834931801a30a2039c00d00e51276006849c87eb00341fa4911801a4aba484c00d1d45240e0068e3a8d33003434c48f5801a2fa20a7c00d029d050e006814291b700347204895801a38e2435c00d11b51fe60068d268f4f003469046dd801a1b722fec00d18d917ee00685fa8ad7003461e455f801a17f22abc00d174d0a760068930841700343fc419d801a24420cdc00d0ad50086006802080af015c73c41998bc6439a087cc1509ee45c200dc6350f4d0056222916a801b006c0068015065e225200acd8d03320034915801b002a066c198810f02d20be40f686630e91043e2f1801b002a157c2ab819b033207ac0f488f50cc60584087870305820a74481886b0416067200dc365003523fe27f88478632491a0cec8ff079e242200ac199033a003400a832f044e211c0c591929c2314b46e24ddfa14e37f2413c5eb104d372e225862b01a61ea48ea4827889614044134d958a0e3a6a6b9c3ff06c135be28e8caa9abb032429488e6802b00549134895802a2252658c50106c132ae2319298993b3c2c93f4c8b83624112643c5130e452c1e06e80db0042053c58342b58b9600e60f8803903d50ac615a82b106291b661348f9080eb1b6413582be805300a403a4c85843e086c741480f866e453c4078f4e98a327947b589da98530d340fd824f03a20cbc61491a1126130a6197834d03f638147f14c2585e230ea469c31911a53056287907e91c70cf447148818a3a22020e0c03103812e261e18c14833f067c658491f8a22481a0a8c52f02a1242e2848f1291f30cb495948f78a264a02477c579254523b61888dca8813102475748dd8c0a41c246dd0471b290abe1a682ae91a70b247e6471b82461c6a466d1ef23c10a9e18c82a6918b0b348c348bd8a42437245dc2f1236d22de1769108915f111429e467f84d619fa454c53d1c2249fa450c2410f85223e399818e8f530cd427084e5086a1ea43f482ff20d1220e78c853890ef3f243ff485d865e18647924665816a445a2cec50722f90a5614a8fde8aeb0974729404f8aea) (ReplayFast.packedGroup 6 0x25cc00e89a8a5b342e437352d789264ad243fc32f0d4621fa96ac78f196916f619785bd0e0e48443914fc99f9202bc01049b7936e112c21f89ae936f26dc22b89aca0970bb48255227996a0a6c67851d39926137469a82a51ba632d262dc3370f7d307e4b091d712c5306e22b899897cb147c8e94bab9b7a07ba325cc1b183e192c60e4ba384da3e425abccd51e26316a5a9c5dd17c92b969138ae4967705640a9802095632cec0648ab08f431e845ab8bab0d222e8a3d0c7a116b21a1c5a952d388c611645ca52d18eea2542967c9b70c5225da966c9ad1d2e26ba965c0a307114b26931902f9ba60b9a4e0c3390ffe40bc40549ab938226cc4d5837f08a2342a6afc2db1abd25fe78f897e9b2b26644cd927312e210fc6ca52c78e1a17243a34ec989de3b2295fc9c90d22263295ec5e103354aee4ae895512c2404c4b150518626414295ac6170c0a066a7e4cfc900414ace3538d86801f098c371800ea55f3ebc2f040f981f214f2252c68709492eee231844d08b22eea2cac39d1db615ec2c08594a5530e942e083d69a1b1bf438282909a0f199c1164c0f81423ebc1f5889a96232c8c77f8b10971334345c48c0f1a0d4a8e19c9273868649ca901c2270626480c1fb417f86a205fa94fc49309b54a5e1d383d70e06137273fc52f091a463478d869d09f216ac373819d21720fac73f4ee7a31a3b9c70d528d920e13e2941cfcb11b94a062468699113649f61c8923a9f93246c4154f358c522eea773c6150c06226a5c6c45f17192e7e6e98ee71b4d0de61bc8f35121a2e7c5cc4b79973a3bfc5bc4fa3829a22625c3c2ed035a01f47d1484b9f92212a5a5cb4b16ce23f45c34b4b86721efc77f8b4aa35f052c8d752138d22484a5e1c60f1b152e7e7b58b9e964b09a48764b0d873e13721bccbc3164a2c3458e8379163115661f685610ab21b9a923c31d248d49ee0fd8226a4cb113422c8b9095a713f427f8ad2a4b3113422c8bbc86f33dac6d88378a457053416a5229891a143c7a452278d221a1c55c51af828200828a4c3a707b13c2677f86cb05963c2278ec9710682266c069897113323c744cd50bf80ca008279acb4f161a2f1c5a84e3383060ff26d9c77107fa251c39b8a89030627740738a729af338cc0a4849c9aa70fdc79a4a25838a0b8415643fd8ee20ff439a8a891496251c512833914e6189c6a9481383a2204a5dcc0c90a524b0c31391ae944b06141fec3fd150d222612f88b28fbf1f7c1fd43fd87fa292c19c894713ee453c3e587e10b6e29ca2f3d0bf182a043c92b86cc8b6f113429e43fd8b6e1dc41fe89470bce063c40ccd87045e161c0fd835121da409433b87a70fc723740cd45e7941e243453943fd9496251c1fe922714ce116463689f687fb292c19c85b70ee2251c197860f244e2ee48a4923f0ffe188c6ac83fd045e07ec6c5803f1c9e09541a8881887fb489c1fe872f0a3a14ec92387ff1016179c6a8875d24960d7c3618db3058e32fa1fecbb907f916de5438a890ee2251c52585b713ee0c6c6a68a728b6f118c19785b70a2618643a48e1b1efa179c92384fd14f9179e18c8a248b6f489c74b8a72834b179c0d282148347068c0d2875287fb489c507888913b90c0e18d8d78842f0c6c23184ff015217b41818f8509ce0ff43f1875d0b6e085a181c31b1002202c3cd875d042f085c181914e842f02a42f68216a44f13fc53352118c2a180c0cd520b863243d2376c5ad0dd9481e0e3807d187147ce2e582f9236147b62f191b7a1ca45f23b8c7711519165e8148d590ffe147c27f85968ee31dc40c691b6a3c347fc72551dd9b3e46f28edc393096d08460518210a36f1dc44a3818514960c745398d7913b90fe61bf83f88ee346dc1aa8770a36f2a1c5258947063a1404539844d248d445e3f08360a10b170c43c8fd8916b476c84247718ee2292c54391b7128e445c8ee89470c9208cc0c1851d13ba27dc45a85e4a22f46dc4a3911723bb113453951178e7a233c0c1850113ba47b488b51b7950e251c8db91dc8ea71d4c3ed51dd94e6146c5448dc313ed46de2808183151244d44ee4e099c120d828d2c5010a7636c471247719496060c5438947141e1404539877113b936ce9058a8a8ee31dc48144d858a3e36cc8144d69888603246c2481d8c6e20743ec4d539032354c6b48a72a343149c11a481993ba41f4539478990321f62002c0050f1115363d78a72830f061c2a64005830e00123ecc1870fb11f6e0c387da80f3061c03c4753830e1d4a3a7c1870e9d3b161a88611065607ec8238ec5211a02dc3d390d322c936166c28bb0a327184485f47a98c561ea28c3c623046945d627f8c6ca2d7172c7004bc7978e1f9c3d748278646209a5dcc44d08b22ee288bd1171515455619092a4a293147429d490d889a243a406c90d0e2917960c38323068a140429d8e150ffe20046ac8d511ac24b0c81c92670e2e19bc2c9856d0bca203289ac4632045445e4268a249e3b18d421f8f1c9e47147421f83e31c56034c31a8f22a1eb0ce46a58f60a1cf08c46c3505b87fe1dd27aac3390636352c3d749258a022492175cf0f1b623d7a141c2eb05053c963d382549e3f10fc31a923e9d2f112c6ebc627247d370e225929897c30d0422580d3252d21a63ff8868924b38946d88e3c85470d146ac8d5105461eea15ec26305ae)) (q (ReplayFast.packedGroup 6 0x29442a5851109f20f8441b8a4509fe38f43ff8d511b763bfc3f48a2e906f45642b58230826f146c226852f091a26a47e88a53026e28bc65883210ffe20046a88dbb1ac21c543409159148a0f8c487833f19be2814394862303f60d44361825509ae030c5bc475b86de291a21bc36f086e291c52489d309fa1dfa21bc43706de291c22685330a96243c502875b0e9110de1b787f5148e146c2268003149213f41b087ff100235446dd8d611ed6294c21b8a2f0f061cbc52747f586de286a3f4d0b902ae030c5bc8f1a86df000c1b787e9089a118c22c8a79144229dc53187750f8a1fd46b08a711f2615ac53d47f589fa1fd23f4c533031e0dbc0018533109622e45a587e9065e14440a387490c1e1d6c73f87228fd3123428d8ce31cca0e7c2d586c3196a42e4061883709ca14042198a9920361fa265ac6c30d0645648fc883786c220dc3ff4b4b9172212c1b78b4b196a35dc27e836110161d7448787750eb628526bbcb4b121e1d6c5064cb586de2f8e2998748969747d41b08801101635843ae92db1ed61dd454c48b9909614bc1b78a2b1f4e28b45a58a23091a144427c83e10672243c50083510eb628a445c8fde96f30e7c87e4b4b90960dbc5158fa7145a13f44878e9714021d6c514484b86de29e46b58a2086df000c1b7843b089a118c22c8b4b1442276453b8a6306321cbc53d8501109620347b58a7096971164231844d0876288453b8a63169629c439791f5242629ea5a5c6110a5e123484c838b0a1e4a0c7d9869886df14cc1b7818e93530cbc0a38ee686df14bc4d4831900062d2c5bc84fb09fe13f409b832f1a9a2f8c397836f14d52f8e3978a80826f13ec29791f523f212348ac9283026e4ab434c4b79908e26a221bc6df069e42e40ab8fd11d1a030c7d78ec909260e7c1d28feb10fe10dc908819b0626188c2f04b4b8a5e211c27d850109fe13f453d8a63169629c24d4c533031e14bc4d484fb0a0213fc27e8a2d143e288c5a5c32f06dd26a6510800306c21ffc6a889a906723cfc3978a2893530d84405875d100235843ff8d510a3614cc51690c50d020ce483087290d864b1a001c003127a000c58889a892af255c222895a962324fc2228942935314cc7308003135224e46b5894c9353000c2fc89391266250c28d853b10161d7447e893b0dbe42e481792e08a97286c5298a510a96291a46dcae1121e2aba40fc9e5139e278c4ec854b9f2636c465844818a02294a208c4fd1491000e2998003031d100e0638b1a86f304dc8c640038006471c29984030e8a000c246852f028e3fec7328f1b0db63bf46f08011000e0de4299847701762fb2201c60f0a220cbc3978723028e1d6c73f43798a1e4a0c09bc6db2501000e0c9800281f32de44878b1080071044001853d148620143b691c706f21d6c0a3832f0c1e19240b684811b0e3ef476c81370cd2207c1058b030dc24b640618ffb052e03e49129086826f0fbc3878209097a324c69784030a960a6409b441186f2471c208875b865e0d4440c822f17862e3471844118a66471c0018379065e183c20884771b0e3ef440f8b030dc24b6435e80c31ff62f8c874858701f204ac72b80a3222a0b1c3ad481f9f7a051c73284dd09260a5c35e8e310b0e3c42208d1c700060de40a3832f0c1e104485c8ffb09de124c39186bd1f7a3b6432392de8823100c906853d0ffe202c6a8875d108e2d2c4878a008807361c2898b031f5e4814838842086f3000c0e1c5330e89000e0018193889a117c52b4003a38e1cbc8fa91c7000614cc23b81930a3a14ec3ff8d51080618440e1849501f202bc05b802106f214740a392730e521b0c26e8dd300be30e2201c1470c2214bc1a88e311ff6385c07c80b702fd064e0a386110a5e070c0c980f886f3072c17341c3828e14bc73284d90db61c1477e8de10377004c0b541938146100c05b841122a604ac29e880510161db43ae9061209d03e6881822a8007471c397814701f2000c0a391c70a5e38c47fd84ef09ee12540c991f302fd064e06191f50a3a14ec4008d6106f2184421080a31f6903e68fa851d0a761ffc6a8816d06621ca4361877a8007000c1a790b91fd635dc9314003a38e051c29780031ff6124c24a80f906a205fc5cf92e111b61c0c33591ad0f4e06ec95f819281f33fec24a80c3028e43a4095853d10161d74830816b00de03e2001c9a9028e05b471883510006137438286fd0e06324c69691f119e234cc0b2912f25aa31e2001c4bd1ba6172c29e8c93196a34b4405875d20c233c491381c3103e000a8e3c533238e1d227fdc1470a5e39947fd84d8a5c715f42e849a9a3ea26a229fc39b0a7d471e299847d17664b8c97291c70c8634c45028635148d2c5e5c7890f162d4b962998746a5c72ecc299847d02da14f43ff81471aa215cc3bdcc93097a34d426e91d31ba6000c65a877b0f2a015a8e3c1470a5e07ec1a88e3121da35dc9709263238e13626bbcdd305ce0a5c2ad86db02a209ba5d9c44d1aee118c5d952e182ee137296fc5c30cd54b7628e8874a5b72a144268a82971b00fc7274481971a14f440087ef143648345248a51140a290c522868d24ee0dfc25186c3090239924d4c847143926264c489a8a57f3b7c11551bf88b236124dfc1471cca3b243868493237e106a4dec03b0ecd26a695f89be92f326f400e897892e7) (ReplayFast.packedGroup 6 0x2dd2201c6db08062b1236dc0c901962a9a1ebc5330e92055c1eb899f12e217e400185330e8e00749598c1a87af14cc3a480030a663afc0c781470a5e0cac81387e905e21d1c95986a70ef625e423d86db0e0648444df8e311bda0f5a3bdc157000614cc3a392b325a61a9c0c78d5f028e05b423f8b1705e206b43bd82930e0605945d591f09aef0cac6be4d0d84a607743354cb589de4172617c15902a63f225bcc943126e38ac49949b386660cd44b749ab87d63a1a45ac1ff03350bbe177916a85570f741ed86671db608ac0208e5082af14cc0c781570006051c75f852f02fe0aac05b81fb00060cac0a38ebf0a5e05fc0db822682af22d436181571365003e1a7800e9173184437e9014916b0aac4d58533000622e40c781471cca3b247d784dd09262d2c29f83a987521d1229fc1471d923ebc3088469217a108445a8b788753361c35886110a7e0ea45bc90e901c60e6c0578dae96f33afc1958e311f920c446be4b4b828e13747d78ec91cca184475f8b4b16f211a485e8421116a3f225bcc4930c223afc5bc854f07520e6c7e480e3015e44025bcc2f1052e14fc718830f21dd2d2e19581b7016e048c901453f8c22066c6f088dd000e198429f49ab93560aaa4d9c5f9123926ae00185330e924acc3a349a98c86237245ac0af01c50aae155853311691646195906485570aac001904b0b2125fe7648faf09ba1d1492683a520c6155a2c8c65b0556000c825859092e716ac2cf83dc8b23055c2fc8591119b1b0c48e4595872a1614466459182ae14cc0c7814702da2c443bd42ab85562f8a1ebd0e90656493427784d9074e395c48d827f20a50aae299818f028e000c75f852f05e225cc2c8872f0a66055c2fc82ab087611dc2e48fe9137625fc4d942ab800614cc0c782f10b221cbc28a81570bf226a41eb92c713561a0475782ab10921f844a18eb512810f5e2e4814705e23afc297832b0dfa43444df8e310b2a4a5c1eb80210996027427c49bf8dfa0bc418792491a1a3b6c8cf49ab8a66000c39782f1031e409c0a381570bf213749638faf074a1aac3fc819b03fe473c2f049a980060bc42c8872f02ae48744d58b1113521c0c7f449a9800614cc0c7814709ba374c86c45918a66000c178818f028e3afc297859112e707ec1a8817f1c62048c80791e48b2314cc23d800305e2055c2fc89b7259a25cc299800305e2063c81381471d7e0cac3a386a721a226a47188ded0b2a4a5c48d831512f21b6c908859092f33b241f0497392f248746178972935314cc3a386a705e20c3c799490f891a135c0348e729173143c246818f0a5e4a0c2468127028e39946e38e9512223c6a45ac8b5031d212e246884a82af14cc0c78157116b1234001884b828e399478d88379faa023477e47e9891a049c3e682f1028e399478d8f0b02d5164682890528ae72b64571901315c1152e2d084dc8697118c2c841578a66063c1a58157000615cc762854b106e13f41b087ff101635443ae87e8906f2434506454b9d8a4acc8fa854a8ae714cc3a480030ae60d2c0ab844d256647d41b088050eda0dea2b9cbe30696055c00192b323ea0d84405875d1d2e15ca1a5c533031e0d2c0ab920d06c220046b087ff1aa2000c1958be3106e07ec1a89047211a1e9c12882552192178c30787f922fa2a640e9923c906f055c90683610696202c3ae87ff1aa2000c3f4c35f06560b1c3f4890d249628543658a028feb2a641668a408fd3419c1a788b521710d2e299818f0006055c9068361100a1db4226834b0e5e0dec906854b86c2202c3ae890d0a950d2e1b088050eda1134001834b06f70d4475f82f1028e38c444a80c30246452c0b5434b9b2e3a5c50941578a66063c0ab837b0696202c3ae88011ac2000c5388a79202629ec1af8d870d621a7c16382cd146a051c131834f001e0afa0abc53302ae063a3adc9d12052280a2deca152052278a0abd20d06f60d2c3ff8d51000629e49258fbf0d8628d4131834f02ae3b821bdc34b00060dec95991f500064acc405875d100235841958a7b1bfa45f450585e3035a41122b9ca971bfa284a1bdc53306f6063a1f0c5bd0e190dee1f085730b921cbc531837b14f515ce001834b1abe0f84405875d0ffe35445318a77146a0ccc1af8c29058e29ec2e786a70ae61c3221bc9e12052284a1f0c34b10161d74001853314e20f8439784370a96411c52b8a6308ee48d41ca8c2e8a97488c50b44378e5e37f41af8a6114de0b1c1bf921d198d0f8629989a508fe0d7c163921d14ae30bc531436f8a2624221a5d2a114e104de34390a4800704dc49e85330006063a13ec51b07c610fc219400386de10dc00183e1026e0d2c4a6827d129e416c28d85f91a8a38f44a5856b128109f628d85f9109a09f442481170fc245cc2a5434b86de10dc28d800307c2123409b85f913523f444a7893b069623f434087cb22b21f842a5ce3d128110de09b894287c304dc4a1851b06de0f844a68945059e490c7af43e18a66063c001836f026e250c2fc8e971296172439785f9128a3a5c4a5894f0d223fa41a5843b087e24ec0a389410dbe0b947d78611137d0dbe49c813780060dbc21b8137148e274c1f0854b0efe14cc27f883714890f861f087ff1ab24b0a1f0c361196213fc529823d148904de3ad851b089a14bc0018437091a1fd41b78533026e))) (q (q (ReplayFast.packedGroup 6 0x46b436c80af235e0d94193816b0326412c2e6812b171e096a0c9c19319a509b630891ad015e46bc4df808d00fa05947e48f91062609b411481e50cd63a7c78b49bfa35a02bc8d7816b173e004c0d690491fce3c546de909f09b91b665f6822b083e02340d440f58006042c1b2841b064e2dd407a814d046e02348d481fd0132381491a853d0ffe14746a8863f09ba1b0c3718e830e4a1fe429f8623257918fe6e98efd058108de4df86630446096a07acb75000647fc051810b0e6e0d9420d80df064e18fc037808d02c205948d48979003207f429f83151cde48d429e88050eda03d411b84dd214646e211bc979011a3bf474f8de71bf608dc8e98b148c7f2dd4085841b0c7e173491b86d896eb2fb4046863fa46a334a085c00306ca106c06f832716ea2dec5c680b7015e02348d7863f0216306e1d381cb00d9042e31f808d015e02dc8d7816b1f92042c87882bf057625cc370819b190a171c0f9463f811a02bc05b91af02d62e7c1d390bd00260f644b9863f035a420c46e820b1e292e7e05b8fc912f207a45c7c21b1bc92e365ba808d17d92dee5dd8cd28db30f641ee80410b8e0e720a9c1530db12dd65d98cd29697361c3a04b179ba22ab256fcaad0b4207c2558c1650db23f2233fc6e10cfd2ab60f892e303d126fe193814d02d600f47428e51003206b4095457d83e207a42be899491af235c25a49a59b5a2e34114497f862a22e48dc84da90ef11342318a76886f3b5426b440b80c6016c0f840df8006037c205843705eb1bac1a481fb064e0bd42e78da3011a07c412581c911ba066c44d83150cee1c3221bc4370dd70d240fd873d064e396401982f5044a367c1f980b7015e46bc0e3808d0d7f05ac6f28fc88b1b21dc556440b81be000c299818301ca173c17a808d03e606c40f8904923621ccc39e83270c86102c1d38dbd241e1b7c0a68feb215601d40b582690d7e12bc7e4847b1b55102e1ed83dd08f6103446e840b113608b426e90bd0282246a25dc54f1ce1106e1b4800281bf000c39e82f501be0d2420d8183086e12ec05b80af1c0e46bc0fd8dc100422e7c71d807d09ba1c0c0f844bb864e368c0c1834903f60bd46d6927b0c0a0c5444d8e0705070a0c964826f1dc6367c38681dd002d10de1a4828303f60bd4399873d064e10dc8ff8e4f001646c4760849d0b8a071430d856104de39ea21bc34903f60c9c6d6927b0b06186c18a85610bae04f400b826f1dd6076c0a0816a88370d240fd82f5064e396401985a9038e089420d80b7015e3f248d78de51d5605ac95a81db2089106e0fd927b07e620ac0d78eab004108960fd8eed00660d2414182f50e661cf4193841b086e17140ee8225208910de8d880bb062a006477191b288370d240fd83271b5a160c112d2b90c35037e00182f5064e25fc112841b00b6060c06f8e3f1c6a1bac2c18d83044e18140f281db11360b9c3868ee306ca0c5220dc22512fe020c03e8fc90282106c38185bf2031106e20d8225010625fc03e8fc902821254001818305ea1cf42998165022a09a44bc81eb0446190c23e8bb316ad106e1128165044a020c4bf807d1f92050424a800303060bd4399873d064e12f42998115062609b4134822d0b0625e42f18605256a226c2c6870d09b6190c23e8bb30d02145c64484371e26106c2808a7b01ce279220dc53b1e72106a21bcc5f18a639b462c441b9e262ac46338d8515c50896001914312fe000c17a873d0a66269438387030b8a16fc25d80b7015e46bc0b58ec909ba3ebc23e91af0006060c399873d044a17f4739806b0a2e0b9c3218bb30836140450b8a7b18ce2a5a20dc53b0ffe35646a8875b086e3d843c18a0a844b0e6c20d92b5204e089409549a585ea0c9c82481f303e246c40d889a5015e086c8d7816b06ca37947e481cb00d6165426e49a58e7a12ea3b9ccf10ee634ca4bfc0030a661cf423f89a519a525e66de8e5b09b9160e1168583044d12ee23e8bec83a33aac95a415983a2056425d492d83f6392c113822d0b06186c2eb8f9c917324b418a4877921a2b7a36dc46308b22cba2cac89b237243c22aec15312360ac229fc5c319d90f5e06580c715c10ea61908a5286f70e9c1ee41578d0e2942039c0d317c9003e22b801c8007055c49e800f000614cc039837b1d8a063a1bdc00f00e6000c299837b21421d121bdc15724ca000c00785330a7a20143b6837b031d03e6297814702fd01ce299874900061d1c353800f1c1614bc1a890d305e2051c868817e801f000c00783d7245e14cc3a281ad223d003e0ab800f0bf225c44cd83430ab9003e1eb853310ee1d1430780030b2a144c6c3869f0d6203e40c784691d7e14fc00786830b5625cc671807309ee02bc21040f982ae22e443b853d0ffe35442998745000616546c386b10d3e0f5c0c783a9001e03e21d4c1470e8a361c34f851309ba3ebc1d4459587ae14cc43b87450c1e055c001920d24ca165429e87ff1aa2281436d80f924ee0534361897e8db7499431192408b2b055c93280030b2a28142998477241a342c0c786db0d8649da36dc14723a63aec36d48b9889a117c5c7487787ae055c001887712f225c44cd88a512aa22e45a5487787ae000c39791f502ae21dc4bcc3d70e5e055c8fa8a051b2e291a43bcf1d1b2a357c4aa47e990ee35123bdc5111bfd1b6e5bd8b7706fe) (ReplayFast.packedGroup 6 0x2dc136c1fb1b46071c13687a68557396401988cf03f60c9c3a08d9d03ae367c6c38dad04521af45aa82f3038e02bc0ed85fd04fb46bc0b5426d9d563f220cfc00300260d240fd80df064e14cc0cf82df029a381401e826d04b648443fc874084db004c0cf81bb83f63bb20cfc003064e004c46781fb069222e40c180df06d211fc061825b03761cdc32e860b0cc6199c8fc801700c647847038de3044e08740ed902516fa46e4136819f07ba33cc1cf8d470a761ffc5eb827d07a109b68fc85e303f648d481e8de117123a3c27c85170a7620046b08a610e22297c3448a1c8377000c009847f04b6030c1b488cf03060d240fd80df064e14cc3a090ed0e32478423d8bbb1c0e089c13791b90ab6367c00b806303ba076c0dd83dd19e60e7c13682ab1aae0dea0ddc1fb207a37845c484dd025a05740dd85a488ff000c1b4801303f6037c1938e59006611fc330865f0cba086c6d6822903b61b6433d819f19a511fe00980031cb2233c1a481fb01be0c9c299874121da367c1378e6907e5106e778826e807b074c01e427d95ae0d843ff8d511b7609f456a8f0d15750f465708ab515c638e455e437b95820cfc3fd42ab979a2bc427f877e84db2ef457084ff2045096e0fd8327134908de38f86031ded086e1a481fb2311075e3088e288377123449441b1874a167c26e41af8926402a0c9c5531b4102ee2808a168027000c8a18012807b1b8c160403789261b9a009c03d011a00dc01e8013091a106c00180df01761cdc30891ad00fa05840b281b11f9225e474a85911f2214fc5be40bb806e00f4009848d0006037c19385330306020c03e816102ca3f246e38e951d7e3e441c8831316fa11f45d986190c8608a40f28b56806f00f4009841b006e02340b0848d0106059405d84ed1e8902ee31f8f30806f00f4009841b01be02ec01b40f5921a288205dc48d011a020c03e816102ca25e429f8399096612dc7238ec900db16ac3414037802601b4288803d091a00dc0468165096612d43578398806f00ec01b84b280db037c033c5330e8100f6009800306ca106c06f83270a6600f4033806d0c223b948d68c2f0eb61b8437182bf033608b446e80af0cbe05ac7ee85fc80db1d046c38619235a30bc3ad86e313520672033c013007a143c246841b0006037c29980670e6e3b940dd806d0cd207c48248dbd2266103405791af0962397426e406d8006106c29980df002600f403381bb17da02bc8d7816b0bfa064c2e6837a80cf12341b2832700ce2fb423e9159071645c480490f10e8206741d285c107b5019e05b80af235e05ac2fe8067074e2b7a033c4dd00da16b43418b4a807b004c00183650836037c193853300ce00f439b8ee50176173412d81f1035e07340e5855d01ea199c33082bf1c0a3a0c957819a81eb42e406f8bed190a47e40cf8dfb01ea28520cfce0f24b103d66fd8d8511b502ee05d847717d902ee0a68ee5017607346e984dd0dc222d474140bb9dca315416081f103d215f415d8e5d0cc637a410d819f09e2178201ec365064e03d43a0847b0a220c9c5f6814d007a190c60d816b023e02ec48d80991c0a075c4b983a50b8207342d841d78a22484439185e1033903d63a0814d04da137428886e10dc6484455687231d0607fc0ce403d891a010401e84b280cf004c001841b01be14cc07a82370e6e3b942e681f1209236f41ee843b00ce3cc426e8f1b0a2e1b0c8fc853b0ffe354481c881e80cf36f424681d700ce135c6e884ed0ab6057435c84b4846f0d94193847b17da1d042888643046e3a148ff8b7b003207f40d68223062a3b8c39142378a22123425a84b30e3208dc1ee85c1033a1a0c0ff8e8b0bc108de6de883503e103d62998477083603d4772800303760e64009848d06ca0c9c5f68b5b23fe02ec331801903fa405c18a91b91bce3b8c94884d68377001c0d7825b243607a207ac0030836037c299847f162e2fb2009c237002603d40d8c14d01062ac207ac013046e03d400183650836037c29981bb08d21d043218619235a2374617875b0dc21b8c0cd85c7036106ee009823701ea000c1b2841b0a66053423e86110cd2198477291ad03e223743ad81cd171d004e009808d01ea10ec00180df0a66060c23e873723ea16f2009c23701ea000c1b2841b01be06ec23482ab02d6196c6c385130c32190c46e801320921704484401380262c0c4bc84dd07a207c232dc00301be0c9c2999133210226fa155c14b02822dec0d78fc8837708dc07a800306ca106c06f832705561cdc334904903e218448d689bf1a0e07f48d781bb12f10aae07a853308f908de07a8003083614cc32d910b029a0d94193847708f619a477282ab046e341c1d282bf862607fc15f8b8f8dc2066a33fc4930cfd196e07a85332216000c07a841b064e14cc32d847b0cd248dc155465b8cb603d25c6c1d709b12dee12d81e90b8237423adc2c10eb60afa0d8c1b104b51d6e13481cb1f9116f629e87ff1ab21d6c2de4b75835a354a56fcdbd15bd1d6e7df875a96b747fc0f886d90ab6374258bd1ff06ca2c5c2ad86d90b463b040f48fe70e8202ec10d90ed003209ba36cc365064e46c412d90490176086c00c91bc84db374c56f410b889a11645ad40f580060d9420d80df064e042c39b80f50c2246b436c80af235e09b45ba8ab180fa2ac25bac0030c22)) (q (ReplayFast.packedGroup 6 0x43d26afc1c5235606ec17080d901ae3b04010419783f6065a6adc11d024600820cbcb8704b506560ca81970f75327634483211939221636488848983130421c4d539e0e0fe2252c4830949338e0db802090db21b479e416f867205bc79e47b387c6338a219c3e3087a0e843d984330c463e0a472c3e30c4e23921fcc50307c610f41fc4ce38a061f5a420cf8f06320b3c42047b38a420f8c21e8f7685fb142425a42a98a560cdc36582cd1aaa3db4061885310b2094c3d9875d037e0bf415443ab99c60eaa3ebc4830fae3cf26a2c31b24c1341e3b5877499db0e640048007120d338e0388cde964b07ec1a68b2499bf169c644cdd304a532161ef85a107b131ce36d897498cf356c8d348db8a360ffc46d4afda0be2bf255dc43f157501ce21f8072912f08045bc404384c60d3c87681fd065643c402142e386260c3414842b59d2e2882006c2e3038a0ad40068eed112e3bea16dd2b71ba9053e364887a80870b6c35390ef00861b740a7878a98bf291c25fc3e30c4e364c21884bf0f79316621f822495833c0c552913b1581314e78189d0985f2c8c3d78b9c983744ec502454da27615325e1c6271ccd16562ca91769767112c5314b9f863627c25cac1b303e50b7616e8d98971b0a7437f4b8988b246925bdc63b22b92de61a68e4496b7146c5714b5581ae03640104811838a20447764b4b85c60714045909096370c744f24b17a32227a2581c31b1395209e82089f281fb24c407e86fe8c5718ac41347c189fe1f843e08f8695c3462c77f4adf8a3a3ca43924abd88ae11644bd4abb88ae29da4d3c451087e11644d34ab588a210fc52b4ab18a362abe19182ea944b18d479a436989fe0da24dfc0a9139526de806866a9353182c84449a5971a135a4bcc9cd1ece282a4b9c5572159259e2888fcc925b410459c492b8a36236a02ed26500b924a627f8f1e91b713fc71e47018a5a1c0229bc5190a6d23265d98da8916b182c96f4287977626da13fc28704fd207e1a68a248fcf0cac7b4479d824a476a3a9c51b1b851c161a38f1887530c641d446ff865e2f0a375c0031b651b6637f909e858b0d3416241c18ae2070235fc31b0f3914de27e85368cef0cdc86d45638a3a158a08dc35122c900be017811a8c2f48bc50f45a9865e183c39145959a923bfa2c1c0d30ec5139e050802088370c74537440b949e112c52343f387e62e5421f8b9a87e7112c22b8b9087a313fc5044383a0822c6a1c0c38307021d4a039c34100e50dd68e6835c86d3469471285f309ce3bd217ac6cb203d0ab619a914e8557463c5094283815224aa136d25f14a5096e14e8d82844b3ca43d7421d8a3a0dd20ccc501248d02de27f901e80eb26b42f9896680bb266421f899a807b066411a403387d6494a00bd1eb07522bda009c70509b5000e00187e7002e004c0c18d8d03f60d248b1865f0066392c125805c8067363405b8327069209b4019401380061f9c00b834903f60c9c00982df029a381401e87f90449004e0098003002e1cdc8fb87e703061474467873d069207ec19380750186381c18a8ee305e6096c3318667043a14ec67987ff17ae258210ec8c91d52355210dc6cb127501d600187e7002e004c39b91f70e7a07ec1938e590066188c32e86610cbe086c6d6822903b60bcc36c867700ea075e4a18159887e250203accdf19e6265a00bc0030fce0d240fd8013064e14cc0c188cf002e0b7c0a6803d0bf2087428e80750556381c3a081d71b0e071409e8da31f3e127420582ad0c7a2e9c35e85dd218610ec1e8407585be053401e81830692056403a92c9256a1bac7ff8dac843b1f9c001801705be053401e834903f60c9c2998e05043a1d04908822584b63bb210ec2df03060d24193873302b21b7c4968224802f1f9c0018533002e0a0c17b821c8507233c0c181d70556381c1f9421d83060da470388cf069207ec19383f30c2e16548ee9163044e087417a828287e70d240fd83271b5a47748b14369869207ec1938e590066367c2d492b507e646b411480af03b646bc0e386be802f000c3f388cf03060d240fd8013064e14cc1b4847b136e106c3a085830186096c70391e1116a1c6411390ed04de367c00b81dd19e5160e72c80331b3a367c6c0881e8837233c0c1834903f60c9c399822504b6381c8f085830836089a45cc1db02d522d64e389611aae26e240fc34903f60c9c6d68e6923791fee32d89368fcf000c009818308ff14742fc847e8eb7168426b471f8d2a34e2388c97d01a626e2373c97d1c5626e223fc47f0a71196e45289428b7b00ec1ce45b189fe003a2d2c6291241157639991f6855b1b84156453fa08225da23fc7ff1ab22de220dc41b043910d662e80f118090f5e6b28fc6806f00dc26e437b87ae2ce40648aae833f170c0cd40df868e3812031c27518e5004e001801303f60d240c1819f00c636348b1819f0006004c0318d8d03f614cc06f837b03060d24125865f1c96017602e82f303e1018e299800301be004c0cf837b030610d400b80631c96075c6d644358a66000c06f8013033e0dec06188cf03060d240fd83270c46092c3a081d71b0e36b4114858716aa0bcc05791af1b3e392c35e807d00ca12342be84d909ba0e2c1ec85171b3610ec1e884e518ae276421a87e71b310f4629d87ff1aa236621bdc349064e396401982ab1b1a) (q (ReplayFast.packedGroup 6 0x252c00789408d2f127c37583cf0d2e280439792b300861b6c1e8833911a2280a34bc92701ea0cd4375872f2566010c5358bbb147a13fc468449f893e259449b89350d2e0ab24b2c49f079e249c4f3831b1a9a282a493c7a914420d541a5449f893e0f3c397894a91a31b4c80f449f879e127c3978a12893f127c1e748ab8fc242723f5cf0313d5127e397890d14ed0f3e1e7849f0fd61bac49c8a0108c60cd47118a2c8fd70f3c24f87eb12ca263c4b692b11aea0ab23f5c3cf093e280419a87a9145a14047a78af8893f22ac1a788d1093e24dc18e86eb0a3214049448d26893f0c7428086eb0a32118c24f8d270fd52346468894e91d7112c4dd48d1942e1ea453d48ab915623c450b48aba3d60cd41ae86978f86354425c43cf8d2e0f3c500434f86560bc41a78263197e43bc87886dc879f284c1e789368fd70ccc50143cf942e0bc419c851d0a0242941e7922303321a042b687c308be11346a8872b2496174c36185930cde18dc752881b11d601e234bc7eb0d2e253c2fc8335063a1ecc37547eb8d2e1bac28c83350f571fac4868a7a8d2f1a5c3d547b38a3238ba3d5c33512d60d743e18d510f5e250a34bc69714520d5457b8ed30f86354419a8a2d0a0242940cc924b0d02117c3618a1d05f23a92384d1eb23ea38ba34bc3550a661d1c3848771121a14748f58ed30f863544781924b0d860bc465f86970a02290234bc2f1066a388422f86968e130bc4297814723d63b4c3e18d5124961b0c73986a3a3d6147419a91f51c42117c76987c31aa2492c361890d0d2f29ec52b88ab21490d2e3248533081e0d2c27d85e317b114de18d90f4860b14641fe428d835a0cac1468f33022e1a0429b425d860a3bba074c55f01d108361a08f3a82ab097418f87c5041a1eb40aa45a788e60f7a180c47307b90afe28790a6841b1f0c3e287bb1ac208320fac62d0c6201e209dc13f232d03a620f8e030722433a005c00b000e056a058d26d1831022e022839880c302c483d401b80360cbc045860f03ea361c3328f2708de07fc7618061245e155c0d485b92196169c04483dc80c3022c00d81f50c1e11bc05a832f1e4e07f46c587370e5e021c08281811fe603a403082bb0ace04ec52642bb86220c4c17082ba83eb0624526818113be006c04581f515d635ec39786ff014608bc9178edb057e3afc5c6807b152228ec365903914d229fc53a8d5314b501ee03d847322910afe00d808b03ea1cbc9178a910a560ce45348a7f150e1ecc53a41d586220b640a68ebf243e0afc0ea891a8477183c80b808705da234449341f581161cbc00d808b15d608bc0d080fd0ace06040fa8511149a022c00d85a90d020c0455f8aed15ba2adc293823a860328ec513852b0116006c2d48681152208ee18c86cb02aa1eac7b641f580362bac0c0808b01fa159c11781a1149a277c5138a91063214ac51d8a7f0d960974346919b1ed9073e37486830b563c6a09dc13b144d022e21c83010036361c3518697065e02d430c8d8b0c8623740cd86fd0e0e1ccc3848e1b010e07c40f986a9037e36f40e78181003621740fe81f5065e02d430c8d8b01d2022c0d48daf1d161e8c54792a3166a1cac42a87a50476284221cc1890e910c060c48300803727e40c08d810e6e293421c8d81065a006c89b869f0d62144c3068f7d154228ec5db89df152228443d382a8954310e44ef8d9b18ce2a845084d9b8672360421c801b0a2618347be89df15222a1c79e88590eba0ab415e8a109b33120c26345dd8bba245221ccd810e5e10e200dc189149a062400d8a68887310e44fc4d97a4ba02fc2fe91049b2b035c7e2430b86163ff2134c269023e3d0a21cc189144e060452684391476277c6838a90976f2edc51d4439944e060421c8a4d15220ce44ef8a11059e0c7c17088a08873060421c8a4c90230d146ac8d51176245b4061812d1f5644744084d8d87ea2c4a6c0c189215229326bec46b2131022e045846b02092cd63148b349adb32140ce44398872277a5eccf7d0e912c4e20f842107260fa4010488b8d3e222a357c6af24f92c26309836e842707dc1568ff1042520461a6881095ff095c0fe8d5a91a341240ff869f11a12bae5088aa115d504ee589831914762844548813b1ad92a864528a74902f0c3c281c31304ce480200dc01b0e5e0c0200dc5030036205c57f8b0921362a84166852b230e0aa240bc50315d628ec18d90cd102e2a42281c3010036140c3ebc0870b963f62281c01b03020ce44ef8a910a562f6451388f914fe140c6338a870fae0f8c53a4c6785b2098c0a69032914322841ad4bd98302277c84d82cf038a0a5200dc01b1421259e01085fd12cd2ede54890cd0d96469c3e18d5120722baa00dc01b15d706044ef401b93f2006c53a4aa183022a823f3c087187110e65488a75059e319c7154301860229a20cbc2ed032e04743f34301949a10e45478bb70601248e3538b87032e2bac4914bb79abe06044ef8a3b0a5644fc5438b41144e0c64164915b04692d0675f819695d700646ad4301951e0c047cb8a748873021c0c08d7d0e9236045758b4117b214a4715863507c6034c3c28fc10eb210ec21e8bb70872173c1cf83dc9b03360450848c78626231a6c0c0870302277c29583390c5243d47c7856905fe0c6442a82c7144e1e948d18f5a9afb2844547909b2246) (ReplayFast.packedGroup 6 0xe9495a407b81aa01ec05340d5801e2732053c02b001e029c06a8a16822f0cdc70f40d5a5660f444e680d525660f44397811681ab1cbc1c18b20814f36bc007812f142e021c7ea812d0ef623e405380d524b5029e55380a715350b562e48300825f00ac0978a16845b0bc436f814d010e172c41c8f78825f1cbc502828d022f25ac50940d59a8635643e18d52814f0ce45548aa522a23c0a015ca1501aa0624007802b01aa27340978117064a1bac28092790ffe356482f88011ac224dc5018ed10d021c5417d80a6822f1bac00182e90a0249e440087ef0a3e0c943878a0d197e08b425282fb04c6045c10c90c7117d04be007802b01aa279c4e6812f139a147c28089370a720c9428087ff100235646b092670d023b445019157141504be4f3851f06462f1a07ac5010d810356007802b139a01ee2808555140900ae007802b139a285c39b8189142a01ec5078a13126e118c45440a79f6e282a03dc77b051a01ec4968b4680f71dec146851f0a721ffc6ac83451f7e40848b686c3025a0b54501402b8056003c03d89cd142e14cc07a83f9167e029c27f84fd1662053c59e40a791e60cdc28f86490a723eb410c880100a204bc09987dd0fde2c5447c8b3d2042384c24186d10d9e3adc04985d5085e18dc40d88230f321d3c03c8769070203542518459014e15b41fd43f98a660fe41e8814f05190fe607a83370506283a116c8e3141d03d62998b23163e03d43ff9279213a13fc58e814f163103d66a8927e80f700ac00789cd142e28543bd851f140a0a3429c87ff10021f7407a8fbf093e183c3bd832d1d7e283450182d9118e3c9c1168d4f1412028c14e8edb141601ec1fc8a06893f0cdc3bd828d0a3e14e4405875d229e279a07ac28d000603d2146c4fd141903d628f8da90a7100ae00780f5139a285c5098daf140a36c41e8802b093e283c0998a091406115c13182d911f20a345064db19b42127e5078db1141e23e46a9849f141936c66a987c31ab2417c5014daf801e382a471ca0d11c6280a1ffc3ff232103d600789cd01ea285a596c2d9029a1b8c16085af09b903d650980f50ef62cb4007851f0a721ffc6d1cd5112f103d6299877b0d2e284c6d18a150a3e03d46d4c80b0eba354a6d1c4110705368630c80b52581366e794927e9b030c741754d75863613f43604d53a322279a065c5010aa9003e065800f0306281265fca15178f0bac50640cb8196003c0c18a1a84df19f41374bb7945a27a46558a28807307ac01c91c4976727cc94c8a7a971b293c52989ed1492292c9588db121392ac65298a4713da29445588a4896ff06d48fd4b3793d635bc51e462b929e24d44a1862b1295032e0c080ca966b320c3354add948e1114521485f89723c0c5bf40cb801e032a1a7d2271925032e0c180ca86971ebc56e40cb927a032c5228bc7148d032e065851d14a224f4299834b0006292c89d88570fc20d3c0a78a49148e113470e434f94a2292c36492ab14a50d2e57c893c819724f4065872f0696293a065c93d14a62be4001834f149628bc78188570fc2032c7518a4481970d3c5178f0310aa1d643698a470c6a1134065887b21fe292442f8a4295f327b46278a4695ef20345244aeb82ee373a570ca791e0228d256ec4b914ed2afe4a5894f256224d2550c34309723cf454a45358a36111429a49b39ac22032007c181001d263e22b929492eb1b2456f496f859a2d2232ac51d0c5217b432a496d816a1844910866481eb1bbc1aa853301ea3d7c506814f865a053a4b5ce97141504866e7812102223a524b2cabb1765249e531927113e523468fc91eb066a29bc53d8357887e0d5a462c1ad0cc922ae1668ae0909729ec7aa89fe8d2f144c30c8bd8893f22ac3e540438a3a0cd402190f51e9a127a021c9fb1eaa29da007c043001e28020a7c6b3226e1d22007c00f008624da007c043001e212c46286eb142a053c46886970a79053e9178a0b141a11340a748c5918a2852468c46311a123164f38a0b089a23146368a0309fa23e450648d1889a2cda425c043001e285407acfa7142d010e0218939008603d23d4c5011459010e021800f0f521eaa402c51b0896349a3d5c3350a3a0c123d4c94d06aa000c1fe85190bf214e434bc7ff1aa22202182c5f91c5e0c6c49a42838d924082021c0430dd60cd40078283060a21dc34b430594f21ea454a4283866a0a0c18286978a7a1ffc6a88f3c860b117c226904b14ad0a0e4868a788087010c0078697060a0a0c3d5449f863627ca141c8f912b2491429e82cd100a28d451989eb0eda0a0a182c33506aa485492c86db093e38843bd83048db713fc53646978086003c34b86db0f571eac27e890d14e11eae19a851d1c5e0c6c48689f28db70cb429988f90d663fd488691370bc6232423e853d248a336c40282cd0dee20a432c8a3c8d2f0cb490a8ed30f961f8424f86b3221a44dc464853c893f48541e78ed30f961f841b08a78879f13f45414043801e010c4a7831d0bf20d5419a835d0f961f844a6813724f20ff4425894480870cd402186eb0a321eaa021c335001e47ac1ae87cb0fc2010c2808cb114f204dc5388355066a47ac1ae87cb0fc2010c280927910960ff2021c5b714f5003e1e7849f0dd61a5c007896d0e5e4acc02185f912ea26cc4b78abd11a1003e34b849f079e24e439792b30bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x847408e49039239ec476849712e513d63a989d889db153c2a88b08816713d427680b30b6d25ae2f48cac92bf2bac44a495b839216fc0f84957877e348a484c69b0512242221ac43519a524b62778f4a810302045ca49218c4e2e6248acb37148124266ee8dda91a3324c2628d1a8d6b253c2268a7a894b07242af84a48b170c945bd88d10abe23cc12782550c72245435a81b50b1523ce1898b7f11d92346192865f1e0a094c18982030b4648640cd46b1865a183489b85130d621a7c3d390f90cd616ec48448cd8b82171c0cd48bf836646041fb47fd86a239ec2ab82908fd335843f492670ca91fa69348a988f33037406d835103e607c412181b31c9100de01b84d88b6f041401d841c870308044154357816a464a021c357044a010c39b85b686af010c1c0800f01aa08941ab89dc8b6f06243b84357951227dc7b88a72844b010c11285b703120d5a32ac9eb1f7e27f21abc00f01aa0d5c32a47418b9a0f7232ac18900061cdc32a45b781aa089427f85b7237e01cc0218189128516de021822501aa003c0c480030b6d195649989cb0ffa27922dbc9cb13c20d0c32a4225808606242db80d5044a010c39e851f0ff643543c388570f5e40e457086c3245518ae4a7862b128916de02181890b6d1c264528a768b6f089406a85b70e1247e43bd920c8e131c244d787e913591c265dd8d848b6f035411285330e1216dc91487408b6f000c2db4709844a03543bd87ab0a3518ae49a8aaf129916de8fa862b10ee36122b9c3410a3e05cc3b1878709fa215c7c78a808a370d048e8876301a64b3c23a4225808603540078224894b3b3c0cd422d88be255a112c18900c224ca0ffc9e11ade24ca0fec51d088a0892053c5a513c1018648689d88087010c06a800f00c2277427f807314e50186021806114cd010e030804301aa003c05381fd045a096c0ff88b1000507fe39781fe86af13fc03991bf1285096e49489d883fb08b44e984ff03f908b64eb81d5914a298a0dbc2f10d5a47a409385c9011211cc7bf8ea509aa0f72053c0a7036e03540308043045a0d5c25286eb09fe01cc28d82d904c60cac75f81ad010e3b9445b825703aa096a28dc4ff0a3e14e4405875d14f228d48848a7a894b13fc03989f324e223421abc8bf09fe1e62116c0a701aa01841ab822c87f736f44d2422da3f208b21abc77b241a08b61a0876301a6298a0dbc061036e1dec5cb80a7148a03540fec073148d06de03080d5014e2e4c2db40a7801e0354021806107f606dc0538ad703fa0c7419a835713b107f6030800f13ad06de4f280a78ef6029c569851d0a721ffc4058d510eba08ec0fe40a795a623ca030c043036e01840538a4b0e5e1292053c061036e010c06a80a7094a14cc1fe814f04761eac3cc4061814e15cc81380430e5e06dc06a8ebf245201840ffd1eb03fe08b428d8ddf13e607dc15687c3054628d228dc8a514f507fe28f91eb228e07fc6ef894283ff22944dd40a781aa15540db406186561bac3088f27016a01844d4891b08de07fc0a5851b1136029a2b9c573036e010c06a85330e8a14cc0a787ab0e1122fe11d86ea8f5713f44528a708e1347447d680c30e1211bc3cc80b50a36022408247998a3e14e4405875d055a3eb438dc0d313e51c2600187aa8d470c6c3604573836e035433283410a66053c35184fd0ae51a8e4528b988ccb12042dbc3410ae71d8c0698a46850b0c441848f270dd506de02180d5001e06dc1428ac90e5e2ba46fe87c31aa21ebc56d4285801e035402181b72452010c00780d5050a06da28dc96d0dd50a1600780d513a61cbc142846f1d7e0bc42db851b0ae516de3e18d510f5e27622b9c2ad1395146e19586111e4e02d44d4896d0e36246c0ff889b21790a160018aa30f8635443d782f10d46256a0fec2ad0f5e2a7a0dbc9dd03fa12344e981b7024e3a543408285118a1baa142c285054314044f24285866a0a845ad88e283fb06dc4e9828508de3afc3cc851b06561844793866512da3b0c0fe8def119a42f228dc3350e121e6419a851b15b22b8c09b8d46850b000c55187c50f9635843f092bb0b6e15ca0dbc8bf0c1a3fd4463832d226e18347fa88f308de14744908f270cca25b40fe828b036e0a1413ec08904f9248619a88e291e70cd4001851d11c72c0c71748c789fa276a45fc60d1fea2b1c27e89210c6a2b1241cc5011519208e55d8a6a90373c8c53b47698ed21f0a00ec96500391e6628084fd15cd15564528a468947118c6c240438946010c54444a581962a32021c0d50086128c5258dcb14e5128e06a8043094612942aa851f152e21a43b4cd591c5629da2aacdcb019629ea252ca4f01aa294c5f08a468947010c06a84a3094a15523afc4fd1501155653b855501a629ac27f8fac8aab29dc71580d31ab23eb43e184fd055a2a0483f89fa894b03546e584a50ef629c2252c4fd0b49128e527804301aa1dec20887e9148d127e715844b0ebd010e00789dd001e035402189d313c227644f2851b0896140418e8d268087003c06a8daf07f627843bd849f1b4227843bd8043093f2b4c2d240438a2614cc5ec85e300850fee00789d287f32b3c4af844b12b50356500807b8056003c06a807a8707098c45d438183121baa06ac0d5139a062428089370efe282a097cabd18e503563998a16814f3ebc76484dd0842) (ReplayFast.packedGroup 6 0x3efc10c86c3145e04b444c415781ba074c4e581d302ae47d423b8935031227b48f58fa713fa0bc481687ff138209044f544c995fa2c0223bc9ff03a7055c06e847713ca24cc0c481d2894b147419c88e288ef055c8fa851f0a7220046b08477094a0c8c93387171c4a1a042b684c90312138c17886c10a3e14e43ff8d511ab20d14810916d01262364361812d149613747528dd289c70c8c28f84e314a20bac52444e386461b02264d1f50a3e055c23b84a5064618ac39e86c1127912964a781890d46294a23bd1f50a3e14e4405875d100235840ab8477157e06248c88a5288ef47d428f8539100235840ab832325622afc0c486c1149d0da64a5875312850bee6e9856282af055c17d91f507ed055e17d851f23ea14e4405875d01d6055c8c883690e7a1dfc523436985f6147c8fa853910161d748c887ff1ab203ac0ab82f106d21dc45c6905f069224541318eee86d30bec075815706d2147c8fa85390ffe356448a9157083b21dc5d98a7687ef1dfc4f943e58efe29da17dc0eb05f50da636f8fa285f7055c06e89e5139607fc39e81d390c2274a0abd1f502ae0d241b4851f0a721ffc17d81d315320af419185f7147d074e0ab83690a3e47d429c87ff1aa220041a4927f0ee20dbc93487e91ea6074a1b7c1c5243d0bee8fa83690a3e14e44008d6113fe27d44fe8f0f05f63edc4f9436981ba272c4f289db13c60c8c28e82ea82af47d41b4851f0a7220044058d610eba0dbc8c8815714a50dbe28f89ed23d627fc4fa82eb13f90da606e851d13b6278c4f28d8113a5016e02d8ffe862714f429c84630ebd0b4e34082a113ca499c424911713b10a2e28089fe85133edc53d425193c63efc4e841d38d0e28da0abc9ed24ce055c52441c3937e479c54e41c188b20da20bcc33d026613242718218824711340648be4822b098c3b288971ab503760c090c105da037408a818306a214cc091808d02ca070c0bc91e922320a4c171851503ca076c386824f04a21d1c0be863b16a618e448141798306037408a812302c2023404181c1038601f41d683fd0a6611dc1a886ab0d5a16f44d386ad0d361aac377853304e21d1c37e87070f4e19ac1c28909174a34b4685858f1a35048e08a812303a6443c0e082ed01ba060c1a885330e8e30e490385cb1fb607cc14580bd06a24794171816b04aa050c33080a107ba493c90e8288822b074c17880dd03060d44299811506de443c0bc816102ca0a4c0f281db0e1a1d1c1718251049e18ec75c889482f3443c1b782f106a214cc3a38c39240e172c7ed870d03e61bb433c8179051709fc1008d5a82f314cc3a3835102d647940bc81431f8a0e043308e8922360a269378435127d04560c181d30d5a1a6c35582f101ba14cc091816100fa02340b280831ae204541fb87470e0e07ac3d384a4822b1ab41a882891bba0c5473d82010172008408a84ef09ee440420e866722bd048e0c181d30d5a0bc406e812305161c1c0f9428b86a20a246ee828b0fb1048e34d86ab05e20d44299812303660fdc8f28f250e8d074e06e81830385070675f80f88253140454c411d9e0624ea042c38b22e2467427992571f760584042817e81bb0cb406e8263028a0b643b2906719ea08040e98d5b0ff903760c180dd02521a9c1b783fd0a3215c449e40dd838204a406e872f050d03760e080bd02521a9c1b782f10a661cbc23d811d01ba47a208ec53d10161d743ff8d51038202f409486a7221e0dbc17881830a6611ec06e921d05a64adc6ea8313023a059444a918286271a9c8878c2522320c4c132861f215e22542ec84e685a702f4353836f07fa0ddc1698b9f06750b4e7818b7681bb02342e783dd23061c342d580dd1b89070609486a7221e060c1b783fd05e20cb489b8c8707ca0b4c0e088c90bf2146427685388383060c09486a706de0ff428c82d30bf214ec887832d190e0f9489b82f10a6613b423e81c10ae30ce418244ed8ffe1fc404685cf0e1a42c4361839f2392120c4a242d3865a04a4353913710ee0b4a1f2d0df203a1f344af817f08320e040a142d3865a04a43538c87221e0b4c86f901d223e1f34886895f02fe10647fc816123050b4e29e87ff0fe236ec6a8832d02521a9c643913703060dbc1fe82f10a660f9423e8cd2838309c4353910f065a321c7ab860109da0fbc17886ef0e1e34cc6788d0b05a615c43db8db5105e07043498c79145e19b40ae8973069d0f9628c808d0b9e1c3485886c3073e4724274848314e210c4925892117410dbe178852f028e3afc0bf8123220e0a4a094c18313520f941fe86e90a320dbc094920d0d3e14e44ac89ac8d3f060c4d483e50dd204a41b7920d07fa146429d869f135904a617683511fea1acc0948e4d206a181c4af831324011a7e29989a907ca1ba41b780bd19a60bb41968477011a17343cc913286df0cb489b84ed0c1a1ac434f87a708d219a487c83ab1f9e0dba4d6c7ff1aa224f47818881132d269e4d39235128126a60c18be28fb30c54100814302d50f9629781471d7e05fc09182ed010605aa049c5390ffe356440083451c2640845d8916d258a174c2c986cf09861f6475b842f01260f920a7c737029d0b1616289d08d0f1a1c51f48eb88c623aa27ac4f513c9269689f8a3692e707240cd40ad8402035c1f480ad014116de2358e2c810307c40e3808103e2)) (q (ReplayFast.packedGroup 6 0x217a0a7cf611781048e28c853910161d7415685a5149d036613880671b5e032e3998081810209c4033800f13c609c4033804300f6003c06580810542048c93c40cb81b213fc0658ff50bc602041388067001e14cc4f189d7221a053c4ea89e108ba16d429e8d910cb10376033800f139503661388067001e020406588f90086146429c87ff1aa22b02040c0dd0a02020406c827100ce01ec240828b055a1f0c6ac8e2b14f5037613880670086146429c880b0eba01ec1a0876301a6020406c89f3055a1992040c27101b2019c03d8081031214041a082890bf102060c4827100ce010c28c85391002358403d83410ec6034c8e88325019603640408ed10d0224d493389ba81b309c406580d91fea178c47c86b3065a019c03d8341024e010c25e84c901ba07dc156831b04261f0c3dd81a1224d03764f5817913f903660c4827101961cdc47c806700f6010c06c85f920da1e1c42b8aa081b30d0425e91d1043216944c340cb84e2019c00780430a32037406589db13c6272c55789e4819703748fa80d904e2019c03d80dd0086146429c8801101635843ae81c31532032c52841c383860ab455841c393fe27d480989ec81b3062413880dd23ea03620e0c07b0a72202c3ae82ad13a5037613880670086003c06e807b13b6278c84e81238ffe354489d40dd84e2019c03d80dd024613f420889f5055a1f0c6ac81579c5629c2091c27100ce010c06e807b068214643b1853901a6202c3ae8121055a291a090c27100ce01ec1a0871b0ec503760c4827100ce01ec06e85f90e6e031c2b940dd84e20366033807b06821d8c8e880d3128502061a0821923a242ea033c53301ba048c033808105e21ab40e181c10312145404380d701b2274c0ab89cb054227944e8815b066604847a791e913c2173c8488fdb0601070629980dd024602040e18067111e1dc40e0873d05de1b0c4e98f9513c9070606e8123010214cc44781c30ee2146403381c08387071c174415785e2049c47c877b111e30ec28a80d924110206033812301ba02044e589e30636055c7d389e482af278c47c859513a1020603380dd010206244e9408180ce037404081570ee2274c0338123024e037415089e513c61b24128837311c107064e581b593ca2784655893282af0bb409181270d663fd481a82e3061e099c0ab85fb0cba44820abc123010236cc06e80670a660fe40ab910d08fa23e44f189d913aa1ba41d5888482af0bb435990e1036a0fe40d08ff50bc6272c30f85d702ae255456180a90f821e7c10a415785da1acc09382e311f23c144e889e113b2275c061833f11c902060338123024e0374246877b1396020474a82d31265020606e812300ce272c3bd89e51266275c0e181c080cf048c09380dd0a66147c033808105e21ab488f851502c206d406b812d12b603640ab8d431ab21ffc0e3833d02b604848fc91e90a76173c21d9094838f06243bd9229036e1d1a0abc0670246020406b911f036a145435682f10312049c06e815709f612046b1833c82af048c033808101b2145409680d705e21ab40c480dd02ae056c09091e90b9e38043618e6a81b30bc409386ad05c603640e38f41049e0c3c45d433d9fea30ec18782651eba140a0abc515025a147c19e81570a750cf691481b707e5020603380d70246019c040833d0aae0c6c28f8515025a350c33b8d5910d21fd2040c0670872048c3bd80808aaf048c21c833d13fa155c7d389fe8aaf3fd447c865d055227aa28ac0871fa90cf609180670312049c176808701ae28bc264833d0ef605ac240812d0431020606b808705da0cb47fa90350cba198c30386e9061e365404044ed88ba112c52b44c994a228bc0bc8a4a8873019c299843881af0bb413181c523561d948dd802101ae080477641578a3e1ffc6ac8d4302e20cf4517406780ce037429988d50246019c0ab81270d5a14f40e4c28720aa23220abc0dd0a6637c415e81570a660374091806705d21dc43ff8d5920be2004178812709da072426442e985e2049c91491e90b9e02340c78e0102d61cf426a847b07b9019e0ab80670ee20ba428082bd025344fc520406781ba14cc0c78c670246123403382ed02ae049c1a482e909f6140409491f9096a290436586a11aaa030c2c542e985d2147c29c42e98ffe0bb4091812701ba14cc0c781c986920c946a88d5917ae23640e482e889db358452092b11479019e0ab806685d323cc35082e282af0374299815703a71cdc0c741578246074c0ab853c83a7048c3ff82ed0d66049c1719035061e2f5a0abc157221a23220abc2870a79048e06e81231396055c174872f03a50dbe1a2828285d3048c162c9f513f613f441341d3824627f44fa84fd068a408414186550d863e8c4fb412381ba048c46381d313a6037425241d38246037446381570e660d24174832d01ba278c7df89d1058a04548ca889706de21e48b7412382ae048c397812303a60c6c2768a830b2a0af451b44ed824635d40e9c1570e5e1cdc20881d28247048c6ba84e3950237cc5384123824629245408189128a080e0738a708247055c27e820309c6293c0c483451296048c53b44e389fa138c0c484e7a082291a271c0dd0a66223a23bd0411285080e27e851f02ae074c17483491ebe1ffc6a88d5917ae236410082030392071c2ab8d5b05c5074e52883452042) (ReplayFast.packedGroup 6 0x12c4092811f0ade03e4652800f19b6004c13a8cbc8183060c0998181000204a429983fd0e8a1234297814709b239cc2d58bf507ce06748ac923b1ff6402c0608309190d04d629781471ce6123426c85111d0e04d485c82691ff6019404e8966826b14bc0a38e73091a136428881cf096a12c4092811f0ade3c2c0bf8ecd07f6059c0f741299c66042e287852f028e123426c8e7306f20f9c7434085821602145a78b5120ea2d62042cc6d033213fc5b04001810a00044ac8181010a075c000c001010a27c427f818300ce27a442389ec8003060c10a8181010a02f428c8133093605b40338129060e0b6c14c8145042e29144498a5109fe02a469086c90ffe200493b8adf1b761f745028a4707c641cc1c4862d0c6213ac2f88487091207d43ed87770fa610cc15c8001026a30d210bd1cb0db631b210ac183042d081e6368a528253287c8ba8a1a810b081c0428129042a11344f9421580ce27a415591cb13fa1cbc0cc89fe840f060c042812900ce081c2268a21089a291c8e58a7902661cbc18f844d08be10ec0c08339229e1f146b086b50a02203452b4207825214640338215042e0ba4280820718da2942174c21702660604094808500ce085428c82db0696294c528860d0d9214f42f387ff148635446dd87f10fda0c943118a470742131c2748f8311790b6e128928b042509468e581c3147d085e0c081290a32085c2808c6d0a761ffc6a88213001a0ba210bc72f0696294a10aca1b0672453c71187c3145a35443978881145502160c089350252085410b8183030212f40998067127a0c1c0e1893b028a09a4128843b16221f940b28084842f06040338938842b060c03381810a3217e429d880b0eba1ffc6a8893d060e085494a82ad05ca05143618f9f126d04a60948181050e14cc23d80bd03060dcc16d821714d645d44fd421780ce085c4f488ff13e1085e6f9821714c50dce0c1818106790b6e52289ed149e291c2f680a90c4e311416d8c46860f4a1449c4143850626e2094c1830302019c19e88770252050c1838a29152a472c527430780ce0c1c19689e9239627f2183ca4714a2189c183853c865b37cc51081c9a39629e2094c00f05d20c6419c835d0f8635440944143826606040a18183065a051413482e5067a21dc0e489fb0696293a0e4c51903920dcc14589ed1d2e27ca1b9ccab14f637cc52941c9826621dc0c080670a661a943ce817f09e61abc91d81bd071611f465281c9069627a48da89f286970ce464641c98392286a19ec94b126a250c6f9893c865b27ac51e8a2f1be628d20a1c9a903060604099832d0286070c1744143830614cc3a3813303020cb403386a50f3a050c19e84f3092205fa19ec1330d4a1e740c0832d0a1e019c29986af1d2a12c40de8167071611f44648ca503930cf467841438f3a05dc0b1815d02860e0425b81c90ade1034652806380c60cf467c42e985d224f219ec2751a650cb6033893913d22884514833f1ee6178c2f58a2d0e66386c50d83171a990c9660d8a50861f02243f243058d4a02246be838b08d632143098e5286034b3c31a862712f50bbe4bb844b12f50aae0c189ec84db0b840b54133826606044fa894504da060c5248339229e1f0c3e58d511b761f8492586c30556051c4a283511c6229c4061844d06c21394169cb0d21f909b6099826d03062922136c13314fa06044a289f500ce288c19c81c3229e28dc3e18d51249609b4155ca0d189e29c2136c1450d860b4a099c2ab02660604136818305d32be4502426d830624f2128c93512863d5449b413389fa06040338351030609441fe81471c62036c099826d055624f452383610ffe200c6a8875705a61b0c36f8d9314a2293c34686f9058e21e47dc42d385c23e7a155c067030213f40c1813306324b72136c06709fa060c099826d145e24f4523833f06c2113470a901f1002189c3658d61149e29447b5872f14a509b627e826d126a27ac4f98d7311f909b628e88310f961f847af42518306060484e87ff101635443ae8215028a094449e8a47089a21ec36186c91f422942128c067030213f40c181330632146443a41338266286a10ac7eb1062084a099c13313d1084e7818a2e838f3c0c50c4133826631b20e1cf031a9223f20e0c2c9059e28fa0d0ca4b141e27dc7aa8a7282f3253c50b8c4f14f505c64758a96826724e42268a2082530d2c1558a0a8247259441141219e7e276206ed2b710110366005925d1b9a02fa065c8ed0bc10206231821d13a1019e06c80cb010209c403380430a32003c03d82a10e661cbc4e589d30a6e278206cc27101ba036406580670086146400781c081bb09c403380cb0102003c03d873d014d0366065827101b9032e065827100ce01ec1a080810086146406c850123ea0a2c0938121090247ac1569147060a1f0c81b85148243228c09440d98242032c138806700f6010c06c85190a7220044058d610eba0ab4529826d064621bc2f7809281b3020403380d9068e098c13882f10086146429c8eef0ffd0366138806700f60d0402191d1043204cc0c4893a8197020413880670086146403d80cb01b2048c27e872f02f205c447c84110a6e1d7a0bcc9f511f244fc4f5412381021cbc09080cb04e2019c021812300f505c6138806700f60d040218519134a145409681711ab21e1c3e18857055a))) (q (q (ReplayFast.packedGroup 6 0x8462aa8a04839f35646a890dc81ff03d409a80c1015a033428e806714360d1407f8a5103ea07dc0e78a5311d2292a0fbc46f01120e2c642850f0c1a23ec6be41f594a22b7429e87ff1aa220440abceff145d03fe03380cd026a0304237872f061e120456e81571c2903d600089d3019b03fc00a80c1019a03d42e4872f03ea061c8fc80731416249c53d407380e610fc7f48a1683eb00040fb40f5800203d20d1c4ff00e624ac82d8a148343275c12d89cc819b03fc00a800100ce068400b91f90a3a07d40c380cd08a24a6a0d0c0ff00020054060872f01eb019c0bf81490632061c27f80f4830f0754504414981aa229451040ff8182052409a80150002019c0d180ff02fe068415f8187125629ec7d38a78830f29bc7d38a6c81ff068c00081f70a3e08cc0c380ff042224ac53d90b713e508463ff888d055503fe537889f01fd07de28e81f59396275c4ec892513c9068e2398089020a144439781a10632019c000817f0a3e0afc0d1892b14f207245398d07059e123451a82351b2e0d343118d9483470c64536859523960b3c5198a67046a0d3424686231f8a365a0d0c067000205fc0338a2113d2287c1ff892a82ff273c4eb89d913c6236c3ba41498182005410b81490e5e47e40bf418780ce27a450f8a21124a28b20a4c149030e13fc36d8a5505b6298a0c3c13b02930cdc03389e9143e288450e831b09fe2474709843f05463cb43618623025a1ec207ac3370a3e14e444187ff059e356453c8e2b142903365038a571bbe298200ac149002a03040668134819f07d406a40cd88de033c18780cd01aa285443991cb142e15ac0d040cf81ea033413c8a06819b019c28f8339114a27cc53c8a21114e0c6c0fb82ad10e6472c16787c30f8a239c53d81a10cee222411a88b30f361eb406780cd0c1a123410a86330c5e098481f877d030e068c1088f5884f3035450582db142903d63978067002e09e407a884a84f3218450b4149802a05220abc62302ad052600089cb139a3d544ec4015826a030423780150112400a00ac1350182019c0a4846f04f2005416289ef143a296452f831b05710b160a482c506320ba415f853d088a29e415cc775059e0ae215fc337057e202a174ca7315160b6e2228d6a858b019c4f48a21088a331200ac067097a0eac00a8a1d2396297a00ac067058a00540e442c5944228ac22288a8857f1d743df919113f909e609a80c100ce0524237872f002e09e215cc7c305f60a52155c80b0eba0ae2151c51f1442286422289c10a7509e613c82a30a0220e453d92c91482270445792388547147c033853910161d7415192c905560ae647e919113d50aae1ff89e8854746444fb4279897a0eac13c85012472005453d4279897a0eac28f853910161d7413c8015232227ba13cd19113e5052600089d90002019c4e780ad02920a8439789e31ad6472c22289dd039e275208bc4ff09cd030608b840b022e0004060425f925629da0e7c089071611ac8b983d9074e17f208bc1cf00ce085c12f84ff143e045c091853c84bf05fc10bc001029207be27f89d6839f073c0eb833703de284c4fd8769229d07be19b800103de0c641ae87c31aa23e3c4bc41f5941e472c50a41ef80ce035424f8a20839f04d403381d7066e05fc28081cf13f628a454b83ff0a7a10ec0f78a5d01120e2c1828c8507be2a542d982cf0f7e1f1c3ab86fb0d0235f491d86131c8107be2228a76839f073c0f781170a7a112c4f941178632045a0f7c17f0a02019c1ff853d066e453c3e18d511f1a188c225843b09da29ec044838b060a43e4642832d033a456453941cf80ce2c5c3e587e103de14f20bfc51f0a72202c3ae813b039d056600089ca82af05640994135826a292409a815703ea147c2088539100235843ff8d5900ce286c7b58a5302fe147c20885390ffe1cbc5288fbf102228ba0fac00113a5055e09a80010822274c2738a4e826b04d40fa8157241a085c033813b13d1085e0ab831b241a1b02103ca57169628d20abc33700ce055c4f489f5042e1f0c41f8206842f0cdc28f8d591aa205cc4fa84fd042e14ec8bc89f2842f019c4f48801101635843ae82079ed61efc4ff872f13f9055e19b82070d4613f48fa81570f861efc39783ce82af35640ab8d591a8604b46a8860d08de0cdc28f872f1506472c395872911b229f431186c30ac63ebc3358dd3079a48120abc1571419085615187bb04be04e2103c0671aea288a0fac135058a138c6ba813483df112c51041d78002272c4f08df313b1073e19b8067229e27a20bfca051c56291a0accf790b9626da0a4c0010949051e3eb89d082770c6436041358002231c2524133810e0412060c53d0ffe3544060412994423cfc514410d821a04aa07cc2e502920d3409d80208183291c5278f6713a502166198279189101d663c82791a6501766fa894c8027143c27c83e9057d00060c18133000206041fe852f028e39cc060801300ba25648fc86c30a3a019c29d929500ea200436f8d6114a227b40428f93040d01d694a901f067e28ba02ec0c1026600040c083fd002647e403380170a5e051c73986c301f23abc02e924b10a2358438b815900e903e60608133000206041fe80130a5e051c73986c323f24a5449e4013826600040c083fd091a051c29780c100ce14cc28881350e5e1a9448f847b050e) (ReplayFast.packedGroup 6 0x6da0acc50f162504fe2878d8c827311bc4b64137897a0892015c2710055044e06a8b0e80530824014404384e2010a07bc11304dd01ee138807a81030ecc41b405186562dd2025c505026d00563138be8800300a400a828b009624d44f9802900021dfc4e54015805227cc0148015009624d439b89fb0002039c4e540298052012c09f80510a02147c0408b89113e25640c840818a3e2504492894280a30144040813908d204fc1918501101a21243f0883f009600542f386090e1e03dc014851f00ce14ec93c877122b22df46a8851f039e40e4570814d0d860b7c748413f809604e407b8029002a019c39b8a2d15320c7c4a78a7b0d6a05e496188a906921a2c6ac877114821ffc09f4139809603dc014813912962a5453b8877115203249618a891aaa356436587ff147a04fe0a6813e8273005402580f70052019c09c80e7227a29e45108a0b063e0d247cd868b146904e62fc8476823328540528a0e81ef005439e802901ee147c08c850119560f9207bc0150e7a0054399804b06d2253a040c04b00ce020407b893f143a04e452f8f9310921f846588a5681ef0204280870f009600a428f800100ce04e407b88011ac2056422f825b109a232c0c841a5819229e20acc939109a253207bc53b08be2c42040c0f7002a020439b8a60810303dc0258029002a04e4040894f1532117c29e87ff1ab235448148a171dfe3e6c5204139802a1cf407bc04b0052147c09c80f70272140402580290a3e2f2c4a588c3042d04e600a804b0052019c09c8a1d14ba24fc530831f0e66297c89e8a0706923e6c3458a308273005402580290002046409c81591296117c29e87ff1ab235448148a131dfe09a20acc45d0a7a1ffc6a8851f1ece3d8477f8da31f3628d209cca95129a039c53c4119802a00a40258733129e2a5c0738a7a81ef2974655893e814f188c6e04029814e012c01480150002019c08c82f30b9a02340f9856f07be11a44f2893313b241d44eb40a78002275403380010096273c07b80a70233005439b8028814f0a844f2884d014e212207bc00113c6005439e8028814f000415087e10a3a08b429d402980022784014800109e900a600089e100020054028804b1266118c03389cf0e66278c05383b50936147404680f713ba0464428885510ae1e6c3b6875910521f84014853b13ae13941c589d90c4e10c432b839f122d046628e8f611dfe27344e8814d05b903de49984630d9214f43ff8d511b262762053c04b000207fc00a800113aa2784179845d0e66278c29e87ff1aa2147477f8f6113a2029c4e681c515560b72053c001002a01444ea89e108ba1ccc4f1853d0a3a1ffc6a88eff13a20bcc033856f014e071416e815d02c2053425b8fd90afa20cc73c40a78002012c4ea89e108ba03dc05389cc81ef019c2b78051002a0ca4000853303de273447b8ead037a178c01f8d1c80a303dc02889f481ef014407b804b09fa0fdc49a40f780a20562052c51f1b35014608c8051002a019c05280f70e6e47d45418a23150a38245384119802a1cf407bc051014a00044ed820315010296028804b128901460da805101ee1d5405240f78002019c07b8323139e147c1758a2a81ef019c51640a580a213f40258001129e27943bf8a7a80a30144040c7370029014613c84fd000201441f289e080a3019c000801501ee09e415684fd08c6020428f853b0ffe20043cd87ef055604646a88d5908c60c7c1a2929308ea08748b68bb124fe065436286c70c4a014406281390eee1d3c03c80a503490aae13c84fd010203dc3bf8a78810309e4000801501ee13f44f182ab09fa118c28e8e1d01021ffc6a887f105ba04b40a68d7f13b90ab651484fd139e28ac15684a301a90ab67df8f9b143109e6025894b00960ab428f82791ebd0ab6025800112650aae20789cc84f31ffc6a88f67128507fe0ff89e484d33e6c51e42618eaa279212dca2d1272287444389cf042f117c0c841b5836a1cf400a421598a627720dac4fd0096000407b851d0a7206d44008d61157e1dfc20e41f799d633f42508c7483432edc49c40f78e660052025c189002900a622c80a90bda068407d80f7034a012c01441198d1a121408c904283eb15fc35c41d78b92169a0d0c4570fbe3e120c8c51f195636142f240c18a3a03020a3c5d50c6e1d34410413f868a0324226907d06c235543c284e50d861d64169403196ce3dac5e94005806206440028814826b0b2433b410990e24272060c3391105005600a80011c150056000801513a60d140848a4509fe03040618a47087e2f92084c001002a274c06080c317621e1c42b83450212147c0338a1b13da0c7c52387af140a04d456e81f517ca1cbc2404135976235643ff87811ac211bc28f81350902294c7b58af6826b07dc7af8a4882130054060800113a6293c0618d57148d034609f8268802b0004299818f01a20054000806702fe000400a81d713ae06840008067139e2764495880b0eba23f40a340158002005470540ff914a27ca07aca411ed628da068c51f0182030c19b81731ab21f0c033917f162d030600085330182063a066c0e7148d030607a80c101fe033428e813513da2914523834509fe126c495843f07c624943ff8be5203e13ac5298d591aa20344338916d09860424245872f0eee294477f813881ff000406680ff13a6)) (q (ReplayFast.packedGroup 6 0x11cc07e8a7914da045c21f831d23aa48fc54c80c30c46183c686822e807b01cc09c801d014a11cc0448001007a052605a81052022173483c8c5719063af201ec31900e604e400e80a508e60ed428e80fd0002045c09185c9007a05245378fe9039e1f0c47e8d5f146500f618c801d14f6055c51a82c9007a06da0abc299040d052621f892b1fd21ffc4e08dd91481045e53c8a6d12561ffc4e0823480e70074052800100e6412c08b4073827200740528473011200040398187016a04142e680c31d7a2ec4311912880e70c6409c8339003a029423980fd0292048c2e48073141629ec81d917d0bc619ac3118d4b1f1905260d18a78827303f40c089e3024621844f240a5814a055c28084ff09f6007400081b5026e184405a846f0272380c27b820303f61bfc0a441b5867202940ab85010a3a03f4000801d063206d40fd81c1016a11bc42e81331abe290406182c91fd907068fc872f0db506d618c8339014a055c27f851d0302007400081870c2202d423781391c0604cc1f480c31fe640047f68d550fce0b1c36182c10381055e07e818113c6048c15040a582ae007400081ff014a085c0fd81b51e4e184480b8d5f062e0a8c50e41b583fe029410b851d01fa06240c0801d000208445368123036908460ff80a5042e055c19b851d156a14ec8ea923f203e1ffc06186230d8635641298d431ba604b4108831d0432048c26e8a8c8433085c07e800115162d0451542118422000210bc043022d02960ff81570a3a000400e80a50c2202d423781391c06143c27b817f040703f408b80d51e92229453c40a583fe055c28e800102fe061c0c0801d0002080c05288b1022d084629d91d5247e1ffc4e080c30c46376412982fb147107fe18c86c102ad05fe89f8337123a1d8c10c85391c26130c3ff8eb71bb210bc51a415781fa06044f189d513b2048c222819913c904de27f91f90c2e483207ec1890302000400e851d01fa291c4e988a5140a07ec09b87ff1ebe24ac5248a4506ae217452184810a6904de6a88dd902ad03f60c0801d000207fc0bf80fd09fe14040ea8137047607ec0a441d5844a07ba07ec001003a06040ff817f042e04dc8258fa7066e2884516823b01fa10fc17a8a18826f0cdc0bf81d5042204dc08b4217a096273a0bfc01d03fe11cc044851d0dde0604000827106320b3c10b84ff02fe0cdc7f680c3020a02d40c391cb045905fe0bf822586ae231a10bc2cf063203020ffc181000200740ff822503f6085c11884ff0a02052411dc1fb10ba08bc0d68a1e84633e9c000801d030207fc1128217205a3efc3ff8dd924d208ec50c4217a396085c27f822d866e1efc3e181fb1a0e2f5c6ec82851465085e19b82cf0632085a112c001003a06040ff83370a3a07546ac821102e612f40618043022e0b3c11284ff030e02d42378132844b0c6419b82178a3a220a0eac337003a00043e187ff0f7e045c06a804324f213fc46281d484231bbc6a8854d042107fe00089d513b2111429e8d6b0ffe35443d78eff04622732052c0a503fe0892052c45109fe147410b822d14f2276405280431ad6045a11acdd9147d08c64e88d7b139d07fe27f818903fd08b627f8c58844b0624502421781aa35ac50a4211942a3cf45074203940e295c4ea8f2314a907fe0fe8a46836f0c748db41b583f605242808a1f148a106c5318a5513ae35ec22281ff0a7505265168a6f06563c9a091c72f0039045e0c08149139d00760c4801c80571a0434687230a22292200ec01d0302274c527802b042200040fd885d022e2912015c48109cd0076015818113c200740db8a970406140428f8319000206d429d812314ee10ec2808445039e297441f880d1ed62a020dbc02b0302278400e8001036e080e3848a12836f0c640fd885d14d6097c0dac7ff1382376451e402b803a00ac8da81b68057007401581b50632000410184fd09fe147c29982171b0e08c43d58a0c840700040fd885d09fe147c53181fb10ba0c646ab8627018608d449882c9146506d60da83190406000419b851f016a227421d844b09da29ec04490e310c9087621d880c8407048c94d41b58a3e0c640da8e970405085e87a8a08840743d450541b5800207ec42e851f0246475429d80c3101624c43ae88fd03233a5c51a402b805606440c082a0832300ac27f8191000214cc6c381810462231a015c01d00560c640c089cd100a27620c8c18113ad00ae00081fb030200ac0f7885d054100ae0c08190803b06d400e820314d6085c00e8001145235ec51e820314d606d419b802b152e0c744e0825e840700740da833700562a5c2808a290002080c06a8ddf14ed080e05a831d065607ec6c585e322fa2de48728a3c805728a4000802b14d6080c10bc81b01a9080e0008d7b147a44fc5a08a8880570cac05a8619256641fc6c5802b0ebe160c53b401d803a4b920ffc9c1146506de4788a7a803b06d40ff820301aa13fc00081b70039080e0da83370a3e07fc7c287ff0406354409442038a661d24491800083ff00040db8a1f03fe03546e58a6283ff00046bd8a33227e2d0453341b7865e02d430c8d8b01aa372c9608a20836b06044f089cf036a010c03d8519066a06dc150905913c906de0da807b000236842d889d6836b06d447889e4836b00040fd885d03de064674b89d8822b0b6408a4179a452) (q (ReplayFast.packedGroup 6 0x147429c87ff1aa200a478180d5241a147429c8029014a1ffc6a88001014f003c1a681fb164a1cdc37f872f045e294401f80a70fd90296906851d0a721ffc6a88f03014a0356517800f000207ec906851d0a721ffc1a48bd71aa205e405dc18304290296052920d0a3a14e43ff8d51001e000416f81830e66090400789e3224a1fb2052d20d0a3a14e440087ff1b76354449e8a4f25a6317c522403d96e2039c5b3400f801e00a6000801d0dd5003e01481830176007425e80d5021e029401e8029001e282c50b844d0a02211a052c03d0e5e0292087c03d126d02ee014801d0176046401e800f0002024c06a810f007a0bbc4bd85f9025d02ee01e83d1050e02ec4b8897b025f375c4bb4119807a0a3450283390052003c18c87b2821f285c50985010189035601e8a04817700f41e880ba818b147419c887c8177147401e8029001e281419c887d142501ee43b853c8087379c335403d808600f448680eb0052003c00086eb01760c6403d87c50f9635843f08d2121d642740628501033229c4531821d14ad031607580010dd600a4007807b0f961f84690851d06861f0c6a8872b23960c6487a890d018a035428e831921ea0004375814903921cbc53d40d5977e28943978bbc818b03ac375909d17a22f4c3978bd481772434523403d80c200a400783190002007437580bb018a04244a285f90686250c31a87af03fa3854428803d127d0316014800f003a000437591cb0a3a0c6487a894b129a1cbc4a740bb803a250c4948940812714cc8734061803a24f2021c18300530074014403d887626ca014c03d0052273201ec02900c211fa014c0930086147c014864900021bac3fd803d01aa0d1450b850106421dfc06280bb1ac23484875853b087628244068b26807b1fec00086eb0126010c01490290b2e35643c387ff10ae43ac452927f007a14048e8403d800229bc3088bdf021e00f2062c51f108902ee190851f0ffe20046a881951ac21cac394886f0e2a1b4436785d30d1e2072049c029012604e43978737097a0292049c0010086147c01486eb0e6e1cbc91780932052031c3c38d5510ae1b246179147063228aa049c6eb0e5e22941a085f90285010e049804302fe04e2021c043012647d48e84043926e22944da8093005200048fa86eb00864274405875d129e37f439e893c812700a429981d280870d04141894c805300a4021858d008600a44e68463251612e203dc3191da5010e49980298a3e00a4033832b00f6010c1a08093017640a42cb8d590f0e1ffc42b909d21d644fc79e80c502322a5445d87cd04c62e0208cd0291ab21ffc84e8a80818b019c1958b83029e0e0c5e640bb9296024e014807b025e01ec1a0804300ce0cac049913f0bf20a0c49d83831299024e021807b0a3e3d8442b87e1213a2512014c13b0052284a03cc3450a3e13f4241877f20421d8c7098eb70da203140a340298272024c09d807902320fbc05d802908c622a489f80e7068a035428f853b203e2f9443e8e150ffe03143128d5922da130c275874d03f2285c50a8a03140a0c8417b834704b9046608c8093027601e423188a901ce000411e8b388233024c09d811902ff035450b810914190466073811909fa2cca08cc463068a035428f887d097a28143998118827701e404990290f0e215c486913d0a3604ec280814980021bac550823d152d04ee27e8bd0825f40a46ac87ff0c39024e32d897b0bf214fa03cc51f02f205240bf80d5025e04ec387850106421dc429d88011ac21c5438b868f0d0a0d143bf901f1c2a4b142c985d3012601e48aa8564827704ec59780e7165504ee0bc8a0f01aa04ec5028187142d04ee27f813a830f13fc1a282830e6628520bfc1792052165c06387810f0e358442b817f0e1e140494e87711b0a2d7448c8d551f1a0c8401486cf0da218bc38a87170d1e1e242fa417fa0521e1c42b8d590ffe031c2cb851f227a35545e78bc50d861b4c364909d21d600045c18bcd029e2ebc17286a50a223ac41f04149926e061c0d181b502fe15742d28148836b147c0da8985241626ba0dac4ff0b6204ec4c541a3938e16c44d8418782f2251c0c3812f1151061e2fc834102f20a0c4a3417f933e26642d88970822b0cac16c8897022a098c759876519c505e6001800082af23a4528414994d6252c509859713c104e63758000821f1f9460a810f00fe1b32099c0c9018e2ce2091c4191055045e6f49250810b021465240fd8b6e0e2c1f3869909e1033e2748430814b033c50240898c2202d42378d5f0fce172c59a813280e722945ce403d965222945da401d81fa06240c08001003a00f45238a5113a622940918345140a1204052808908e6075c2e4837d00e6291405a8117219501ce21f892b00e62f92052c189007a03f45288123090206044e98a47114a28141a2851d00022b7429d8be5203e38543ff80c30d86188c6ac8d511bb2094c8b682131ba604b426e8a4a807b03f40c08001003a029401e81d5027207ec0e0885d06ae47d209cc4ff030e0d5c3d5828c822f041412587e680e7200406187dd2596041201ec01d014a11cc0448001027201cc0a4803d00e604e400e80a50a3a000408b812302ae412c50f4157803a172404481d7000205fc0ab843f1fd2412c516415783f62884539832b208e05e48964117800201cc09c801d014a) (ReplayFast.packedGroup 6 0x21543f98759019e131a07ac1ad0656360c57f8eb281e7000451d406780022934006c001001a062c00d80f301ea2dbc5f383190672148c0c08aef21ea019c5a282e504821f0c8a78d5f161503d60c5800d00020c74879400d8002062c00d8a930302062c19c800d01e6035400087a3150e29d44ef8a7f20ae3dac51d883f05ca35443958f6d0f5e188c3618e79142103160008a5a801b00040c58a8f018a062c0c0853101e6021c7bc87e70b9636fc16a80f9001a00040c580f301ea2a1c0e18a3a801b11bc06886a9001a04fc2af848f002503e60008117175903d6000818116ca2adc07a88a50fae044a033c00116de019c2ba8b8a81eb00045b58ab7227e2d32062c0010316006c0798a27150e2a4c54781810386277c51d87d7142229d4283852507c61ebc428885510ae1ef43ac8787018903ce000818b01aa2a4400091cb150d03560008a26818b148c106863501a61302060c0010316006a05dc38b21861c6425840b78a5641aa018c33706ba1f0c3e28d591ac243dc0188bde81631c7c34087f70d2a34ea053cf3f10b21d7481840a5881a3b7a049c0b1012634b41e28d1081270f24918407b980232f40798c3680f30a5c64440678002423a030cae515e900fe2839198803f000400f402b86660c840aa8358805317cc05486bf1c49007600081b8801f00044ce400d80fa072c61c4001801a003c1a8800100ce00a40fd8ec5003a0cac84690470f4e095486485ff10d500a60158861005200fc78188570fc214f40308001003a019c00788cf0a662eec34b8170807f00ac0008067001e07ec006803f119e14cc51e8a410d2e28cc27f819080c300ac0008067001e07ec00e800d007e00a446785330bf2253c4a5893b0d2e1b4c4c7894080570184280800100ce003c0fd801d001a00fc01488cf145e293c015893c80c30004033800f03f60074006803f0052233c2998a53145e293c49e8697067e1b4c23180b7148900fe1959066801b000400e8067001e233c7054003964a0452000c01d000600a400680010e6e060c3d4873d139e0dbc5154001801a000c50d800110c228b2000c00d14360ce40148001001e1cbc515828309f613f409b85a91446029c34088ab1431000e006803f0002003c0c180030a0224e45149135139d00fe001800d145223c450d4003801a28b400680030e6628ac49c8a2908c614f43ff8d51001a00a493f803e8007003450d8a29000600040498a1f09fe0ad2001c0030a021c3c28e800d001e24e451481a108c6218450d9023007f060c4e74003801a28b428e800d144613f449c8a2908c614ec3ff8d51001e00040148003038e00fc0848a1b067204a201fc00d0a3a13f449c8a2908c614ec3ff8d51005220046dd8a1f097e2882015c33f0da6118c80f400d803a00ac00680290a32003c00081fb007e0d2403085010a721ffc6a88bd71e06060c4e84061830601e201fc0290a320ea401f850111d214e43ff88011aa2358478182130e2a24ec51f80c1123a031434082c70d8643ec51e403f94a6070c520400d801a00ac030800f0002060c0148519064e07ec16f80d1069a01e4280832110de23a429c85e30ffe36b41148d51048200fc4f18dc10e7a188c4f08725254a1b0c4eb80af01f101e64a789e5068a0a22006c00f000200ac1d4807900f6035419c80bb014a218413d800d13c9029619c800f152e140405240d5805601ec172800f0a3a14cc24085390ffe1d1c120800d13a501ee014807b2396218454c40bb88c60dd203dc15714a501e6015894f10c224f2015c07900561ccc0008003001e1cdc0fd80290692060c05d80d50ffe01ea06ac00f1aa22f5c10a402b80c201e4000832f00520354397860f04a229440158f09145d035606a80290002024c5dd853d0ffe202c6a8875d021e084a06ac0290a3a17e429c87ff1aa20472053c32f014d01e6007800103f60cbc001806101a200a403c873305be1cdc0c180bb01aa361c30c813d1af206ea06ac0010052003c5dd853d0ffe09044f181ef224a25d205dc5f9129a0dbc499407980020cbc030800f00f2029e6c3809311ee1a743d3813c80f301e4000832f0052018428880a7239602ec3528e1b05ca21fc30186dd1d621c342df921081770ce400786db0149029e00080290a3a291427f84591a421ffc4008d511b76029c62f8a4e80f314742fc893d063221d2030c06123ea147429c88011ac21ffc6a8807901ea3c0c014407980c247d4007800100f20ce4052d1251c2501e68fa851d0a721ffc007807914920b7c120818313b501e6007875514a60b7c120818304c10186030802900f2070c49d8a3709fa031406a8a3c80f3147405280790ffd029684e8a49128a1cdc1894079801e00040fd84bd1aa2084c1a48bd70175018601480610632472c19c851d25ba17e41e7872f1c3e0c4a030c00f014a12f4084806100020fbc1198a490232192440c807913a504660008d87001e14cc3a486fd1c1605147d04109865200043998d870c323ef46458797103e1af2052c00f02f2483405287710a3214e43ff88011aa23584781800102120ce47098623027a03d2084c0a5241a05e43b885190a7220043ff8d511e063584084811901e904260bc87711492042452941199ac2003c16f824103063142052d20d0a3a14e4405875d014a043e18c833a81ab1cbc12840a5a41a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac28584150a2604e474c8ec90dc20acc36f819b021e177c1348744821f00cc73a40db9b7a16bc0358df680f71334269900a80cb0194254810f008e003c03d811f013b01ac0108b55013a04e415184f880f701ac0878065095212bc6e9838b03b2077473b85af00d63714061839f013a13e47438517054614bc38680b102e2053c08b811d07c618d41a2837080cb07642d7890102d616bc087806b02ee019406d807a80cb07640238dd30b5e01ac0328dbd16aa05046e2410f808e374c00781d90b5e01ac28484ad0272043c5aa8dc502823dfa087c1d90b5e374c256800f0a1204e46de80659efe053474c400f808e374c1e581d90b1216bc480806b01d601945f6800f073a04ac6de80d1004202740be810f1d2605420bec047001e16241ce85af1202374c1e5806501b62fb20bdc2210561054627c817d01c904ae2d7806b01b6043c0b5811f0bfa225404e83870546038a087c15d02ee01ec28480e3803e063a03dc4b51dba01ea06dc48d1d3101ee6f184a6801f162402385af1202374c1e5806517da03ac035800f0ade007472a82a300f613e46e283e707d2378c0cd802101c605ec0bb8ba3048609fa03dc0471ba60f2c2c485af12020194007856f003a39541518bed09ee01ec8a98e9880f7003c2b780470b5e24046e983cb00ca2fb40ec806b004201ec0bd817701b637146de84cb0f1501ee02385af1202374c1e5806517da01ac010809b001e15bc0ec80eb00f609fc12380e4812b300c603864f181101ee5f6816b099a3a62007c0471ba60e2c2c485af12020f2c0ec806500f62fb40ee81ad001e006404d809d0256025427784f3125a184430292b50442186447a86750cfa0c54907810e812b0f2c5f680eb0b5e01ac04a815109a605aa0a8d00b09f21274285832723ca063a007c5af12020f2c5f680eb00d6008404a80e101c6054412581c511ba226c007409587963a645f6406581d6011c2d7806b0b120ab404a8021056a397c0328e890ea23712032c495092e01943f142b581d6393a156cdd3079616bc480843485573354327865119d10a8e2d7806b1c210a8633581191b8a14b48a940f1981a03c45fb8c30851b0dec38889608517284c38489e0851306c47d8409381260f7c062428788a60312142ccc1197a193c6614283800206e2114c2290a1a06e213cc3a10189010e74f804283af459c2af4183835e157a007c1850306003a078c0f101de2fba059c3dd03ad02b605680b300410516170814484df0dfc062426b813a42fa134c36506ce0c52130c52b068a35646a8916d0e5249fc09686c321660ff212ed2510189075e0eb80c484b70644062c0c504ba298412d873114bd096e062818b127e0634521826114ba096c0c289d5227a281c13488590eba0d7c16682bd146109a61308a5d018a06144ea818b127e44f4503852b031a290c12d927f1eda296436186cb1f4628c2130c0c504ba1cd4530425b818a06345218a1d030a27540c5825b18b5097612e8a43031a031212fc1a924d5097612e825f13a9097612e825b2445097e0c280c484bb062c062425b8f86356449f90f714ad09564a191a11279084e19c821284a30e649538396841735c42c2820b094e0f9c1cc40678312019a00fc01f031204e20ccc01f027101960328e6280c300c45418691153100c6018818d033100c60cc8031030a0182018cb730f420c740cc818b00622632127c50712d63be47c54241a1ee04da11ec0f30d9604ea11dc645207108d604f8314846708047e280a1049e36746cf85dc83df337c75041d7a3e2075c0f78c16846307cc7b181e8845f154c433422d99ca193467342298a1a000210bc21720d108963658a2e843b02a45224219a3ae253a10bc90b008a48ca10ac39523de3b2a0cfc5bb033d02a605480fe84270c6c3b7421196be0b245c2420d8c262faa103c03b0f21080e70c8397007605aa0ffc2d71ec907f67c5814280e72b2c0398b2283f333640fc8d050ca2340a0fcccd903f2193c68041f98c9a33620f7c3bd1841075e1e4895683ab0c740ea417583ae29aa069c3410a52034c0ba86352251075e3148627165507561b18f6e83a70b647f241cf9eae0e5c6b88c868393062c4a541c78c4e04da0c8c42d1809061e6028ccf078233720a4c4cf0ab213e207fc0ff139606140a4412f859a1b2c8c240ff832224d4097852b030e27f40a4818d13da1cd44ff890513d647ac07f89e7068a0b8415e88a1059e27a20c3c149030e052439d812f825e27ea0c8c18b0291061e0c58934825f039c4f9400f8322003c0c88187032200740974187859a00740c34145869a07140a28fc31df60aec13580db1f0242143d341c1917e081401041b9803a04e20dbc31d1ea106d647e80d48347377c09b41a185e2053445c82e680370f5401d839a8003000400d419980022da20cac001160906460008566830f00044c9417f800211920bcc001152505c60008bc882af000454341558002277a0a7c00115d9052600089f8828f00045264143800229a209fc00114fd04ee0008a90827300044a44137800229d2097c001138904a60008a10823b00045a1411980022a3a08bc00117b5045608b8001022a24ec51d89d1146a039c39a8a3c822f00040c28a3a822b00040c58a3a822715241ef410f8e1a1d0a084c4550886295a07cc60b1e5d033e290872d10a6) (ReplayFast.packedGroup 6 0x478a10fc50907ae48ca100c8d11a6907f693d83091b9107666328c63023631a20b8cc3f020a31020adc509091a3cc413584f880ab0154214817102b507562968bf483a3015c15286d482e31f540b841c99ba607a20e2c2610f8501260248020837f323c67784c519fd06560ca8d28812f424c04b8420837b313c09b40bb8cfe083203fc28701c234b2009c38b0176004c25883e700fe35b2067c279029e0d143648627019d06565fd8d40832313bc7648efd00b1062649e81d5129d061e5318a77185229ea0bfc3371aba29c453c91d714f505f66948d3301ee34520bdc5091e89026e296809b1e6105de120815482e30ed40bf415b876a0e8a062c3c70189054622480c4829f111c0624141887a0312099c461018904ae1e280c482470f0c062411d877e031208dc3bd0189043e1dd80c4820b0ee406240f7876e031207ac3c9018903862da80c48033006469140df85da03d2053c339014d036e0998710803715ec00d40d98452493205fc619046d028641e928f012502762bd808a8137142429690b3091a48cc2d584b31bc2001c1054095818a06447068186810307f40bc40779ef607ca039c505027d01ae096880e80cb39cc2468436808f12344878e730282004a01fc6d7253d006664a84c51a75003e023858900d616bc6e989010796019400c8dbd001e041401f839d00e6034414e4073803236f42b78589008e00fc1ce85af001e01ac6fb8514807f374c1e580650b5e2404007810500d6077405a83f50832105c2b78077007e12546e2403f9d121bc48ef400f8b5e162402381dd1ba60f2c0078073012a01ac03281391caa0a8c00c8dbd01020e7401f85d9033637141f6867f0dc2027c3508faf02f606f201fc03f09f10256335809d1295020672a8dc50102066c1f39153004208140918032810319fc37087b51f5e0fa459d40738b5e01cc00c864680e702040078139054616240238e55003236f403281d90b5e240403581dd037e0f9c2ef8fcb1b8a125485c8e87099a3f242b7870502d6190c7d287350e7602c44be89c900e60a3411c89688103003c09c82a30b12011c72a80190b5e01ac1ce86471f9600fe2468dc48033026c00c865d200d00662c480471ba60f2c0078065013602541ce81d90b5e240400c8105201a088c40b803f079616bc480810503020e740e280d91fa900fe1e58105081202fc6ca8309007e0e1c2538290807f134c7ea4019808e374c1e5800f00ca026c04a8019044602f200cc00f0b12011c6e983cb00ca026c04a839d038a07642d7890100d607740df80db040202842ec8dc5033600640408e4c8033080405085d909ee3c1402380190236162409c8e55073a037c0ae90b3181e1b0c01f873512960a1407080f713062634154895081ef234c16589a081c326444cb82cf130100fe49989391276234c4cc89a1007e268a06fc4b502d61c6434c812d126624e407b89991342268c01f899081b7003c09c82a30b12011c72a8dd30796019404d8095073a01ac010849101573ea427c40958b5e24040358419080a1054082838102720254010409b81b619242c4804703ba374c0ec800f00ca026c12482450b5e240407081bd01563954151810f02d6037c76d810d07ce18f206fc5af120205ac124806b0bfa12a406f8232821f162402381dd1ba6003c0e2809b048a092407081bd015606340c581bf025a24e449e80f7854e24ea055c065001e011c6e983cb03b216bc480806b02720414055829d1b8a087c6f2827c81c3162402385af120207646e9800f01b619240ee8065038a026c1248245079601ac824827f02d60384082818b0002398c37884cd09aa3a241ce81951c0208f469f40e1849201ac09c80e11cc608cc8d740e1830a01ac05c80df003213340ad40db81b6162402381dd1ba6076400780650136092412285af120201ac070827f02d603dc06f84cd1b8903de09c8001023206247928745204e3712070c249048a0714032800f008e01ac2c481bd043e0c5407b80df0272046414e8eab1e49037e72a82a303163a244e184f881b716240ee8dd303b2003c03281c5013609241228623079616bc480806b037e041409c894b054606140c68f250e76371406d812d1cce24ca06dc49302d6136c13f86c30cf60c5418b89331272036c4d088d3132d036e345893a81370f2c335809d0392046203bc09d080e0a82032c00f008e374c1e581dd00ee092c032866b013a04644a58b5500d6003c0c5809a813b3354155822c8137006409c818501c101962d78e9900ca3b6c20a80770486091c007804703b216242d7890100f6026c279809d01b606f411081d081b7099413f8f908137105420284f909264ad42b7827f02d502566e282a322a501de0328edb001e076402385af0b1236f406d810f023a10140958e8700ee14bc82684f925ae06f203bc12b00ca3b6c08e84050b12003c06d810f1b7a16bc0728ff3013601dc42e8221256a184406f849309f20a8c3a340779ba63b6c2028e871b7a003c1e583b503b216bc48081dd0ade09c4382809500ee16bc2af81d7204e0a8c3a240778b5e190403b40959116083203bc0770316046203bcdbd05321d0c14286ef05a21ee41618077012904ae2d78e98823b16246e9800f00ca3b6c06d810f079616bc74c8dbd0b5e01ac7748117925a3d6421084db07ce2e3a087cdbd0b5e)) (q (ReplayFast.packedGroup 6 0x151c27b85e1061a007408682070051044e0a6803104d900ce39a800c8063053400f84dd00fe19fc9648169010e020c03e800d030a4a1c02c814502ca12540108031022e00cc071c0e30103252c0a88a7680cf33ec08d8cee807b26340a88b66806733cc6998cf118f209dc4c6803d157100c639a8033006233cc0308d32806300c408d8d3919f631ec4c4827702a22882018ccef18ee34a469182770dee00c2019c1350cc600cc0cf401f829a007c0b4863e803f05346e981131ba63f5c26580670dc6378426892c9022e0204000c01f0e8a00040c7411781d63692040c54700fe198c0408007242e00a2040c14d096a242c04e857b1d12045a03fc14d001a14b42a4807f2166020479886e10dc63bf46f08007027a3b5c39a88c0827b082c049407f829a01fc26e8dd302270b84160407f828e1c7400687350a921b8c76b807f1dfa37840498007039d01fe00681470e6a1b8c76b86e10e3a1c642a4818d02aa0614964814d00b202cc27b816502ae044c9028ed90d7a18f42c38171017a47840ec813d051a01fc0818b5680ff252c03f894082e308ac1bb8171128203fc535821d1be604ea0a3c00d0a920634964814d0d76476413182d90e86051c75084dd1b721f3c36c855102ed05c60b88c4a82f30ddc4a04177a06633da0a3d2c90d760b640068549029a05ac4218093028e1b6426e41578076073a0aac18b0019051e2bc8dd30b420b042e887350db1051616c8165232a0a4c18481db243d044e16c826301022cb4296814d03a64654759914d0342076c62a82c119ea0c4437090c70f9e066c39a86430c7e444c2f040818a5a0b640a681271e6218fc0e9401d8dbe0b64131814d003a020408981270135044e39a90c704be05942a4802881030b642e69076803b1b8439a86df05b2098c0a6801d04463d1c2e6808d024e044c059800f23c60a3a00ecebf04c622dc0e58021056e1b8439a852d0dbe0b6400e8e830102081424684cb033e431c12f816504b9050e199892e827f07143ba413b8152298a09cc18d001900e62af81cd007104de29183391a963db209ac0eb1329043e6978d1301ee3492081c133021229aa07ecc710de631ba075c0fd01d6040c2a481388207040c2e3810f1ba615ec12d410f821e170c2e385c50a9e2ab2094ce4b1bc6108a075c5c30b8e03ac21241198b320742085c10b1a15043e08780fd81fa334a087c5c70b8a170c2a4847d00020bcc3a5410b9806043c66640fd81fa15ec66340fd8b8e03dc2bd854f199e10ec750802881e704ac61140d78c9a035a071c133029e250a06bccc901ee334206ac08b070e01ce2a7801180e600446f040d3a07e2b42062c0c5184502d619b80b4818b047469240b7829e3dd205ac06b10c502b63b080248113344c0628d36810308d427c40778256344a039c55107220fb2035c31b01fd019e7fd90b880570b5c0f28292803b0034284814d0a8a142c16c8203003a00a66638cd30256301200ec00d029a0642006c00d00ce00a40aa8137003a03fc6bd8072801b019c00f81470052055409b8199000205e406a800d023201ac0158f6710a235847b5808100ee04fc167813b25921aa407e4077801a046400f8199000204dc0a38179063a2bea006c0d500ce066400f8147001a01dc167813b010e3de43f392c924c6003c1118daa80ef007c0a3819900ee04a40148155066e04dc0008179063a3fba03bc067033200746af80fe80cf007c0a38199000205e40798137005205542948067120a04ea035c137033200040bc801d01fe007c0a380a3016a093c0a1406780ce007c0a3819901e6007407f8077015a007c0a38199000205e418e8137005205542948337003a03fc3c1872b0232188c04482230b92425c8f6866a80cf007c0a38199000205e418e80f300520554033815700d604b403b80b720721b0c14f84dd1ba60a5205bc077003e051c0cc801d01fe02b642c875d032e06d203bc13700520554039c8a5025101ae0148155026e01ac069812880d7007c0a38199000205e418e80f3026e00a40aa852900d604d406a406b833200740cb80fe80cf007c0a38199026e00a40aa801d01fe12f47c4800d032e04a2014c1810331007600e80f3005203540dc806701ae04a2033c18102aa007c0a3802901aa0a0c0d181788053019c014811904e200740798209003e051c006814d00d60b1c167813b0dbe172c0438fd300ed01ae00e80f3003e051c1388067001a05340008179067200a408c831b06b6084c3e187c5028635646a88d6108de3dac09f8181091a03440aa903f026e02dc7c690391eaa030c31186c30252204c0564067827200a408c801d01e6038c0de8145025100ae13880668053007c0a3831b1a9a04da00ec01d045a05e200ec01f028e007409d802902aa0c6c3b59176803b007c0a3802902aa007409c806b023235140a1846f0b96021c3f38f790166003c0494029803a060409c401d803e051c00e80d511fa1f0c6ac8177003a035400f814705920ccc5fe813f0052050c01580d500e6042c0ab402b803e051c015813a80e7007c0e1814680571a24015406b803e051c0db82c901aa06e400f8147036e0b2406a83330302055403580731e9d01ae043806b1fa906de00f81470bd60ccc81887c31aa206dc27081c70e5508b6000819884531524059422388e211cc0cc4221894e) (q (ReplayFast.packedGroup 6 0x293c5dc81a0830f061c4a08a6b089e2e420c3c187129611044cd418788b6110c5cd40bf83420cdc02785e3017e06b40d8818721ee1e046b0859d17722a5a0d8c337083606c41ae41ad817e068402781ad14d6039c53141ad817e06840c1804f035a29e45dc8a94835b1c6405f81a1009e007c0c285e3035a078c53b828b01920c0c8a280ff04f604520f1c45b19ae19620d6c0bf03420cdc412882d1ab21d7483e919118b603fc0d68a20817f060c027801f02aa178c4a58941017e1c644a689430882335c61e41ad8c2a1dec00f871921a20e7430187210306013c79981ad04ce0a4c0cd816502ba4aa410a40bf809e05544a0894b0bc602fa0efc19f038e0f6420284f883af071c77e8e36839f01640b080b28397071c0c081170eb5050e0a189528343072c0c281551266013c0c289e10672178c7b989d88307013c0c281390bc606dc0c181a1039e2b3457983391ee62b8a0e7c3450342060c0db804f0bc62a5c7b98a7a8343060c02781390bc6073c0d08345038e488c3e18e9b1ab240fc28290f7091a29c20e7c1cb030a007c2f1831d06760ce43e187c51d3635446b084e10a0e14143898f6d13b6275c34086c303a20e2c0cb870c834303345274183836e013c09c815502e3252c4a7893d063a02de6a6894280b70cdc025404f809e0434046805a813f123411b405b80b6013c0b081c700023a8401b405b813e013c0b08033003e06140aa81c71f6602dc7398faf09ba043433182430b5e4764091806121ae0e14119805b16f60a3462e41239a6634e40918d14816f027c7d985ab0b3e041204fc04f02c200ec040808d1ead020611c8f0b0405013e00f81c7009e027c33180b3016e0714246900b01021d9a05bd1ef01573d5c03d8206813f1734027801f010b02cc007c00f03e102060e38009040e1334055404f8cc6024a00fc01f009e17340b48163009e027c00f81c70126060c17681690126160402782f902c6027c00f803302ce0b1c0c2813902aa071c17080810ff2124c26d821f21063b6c1ce8171238249ec0fe8bed062e188c12a408181261604019862103ea07341ce91c1006602f45f6894101fe24f4109894e809f007c0b1816702d2013c05980930066071c04081c5040612340e688d70b561a8458384a68103024c05981c7035247bc6f5840503ae16bc0f6404f8cc6007a024cd33184e04ac68a401f8272055400f80491296178c49e80b712850126042816302d204e402481af115901260b48163013e007c0e3808502ce055438581df03c60b84176803722e60fbc41a83a700920834460898919b6332c6058caf009e3282024c19f038e124c5d184f907d21024024401f810a067c0b18169030a05540e382f90342180400f80810492027c466803709260e9c27c8de308122fb2040c167010a068438c81cd0e42058c0b4818502aa024c20c81af039e47048c18133010106be04981c7013e06bc106401f82ce02140d08719039a186417c816302d2000404f801e834304e4456408582c6059c16381850272055404281b703e60bc40d082271452293c19c8a8117fa2a5a113c227019a072a113c35f06721f146b08c5106be06c63e18d592586061a0d0c941129624f419c8c29129d02fe19c8c291f2e26ea042c16302ce05a40c2813902aa091c04281a10e421c640e68215013e16041ce8f2b017e187c2eb85db23822fb40d882af1266253449e82a9022906c61808ce0817f16041ce8009038e484424980be813f06c48bd408582d2058c12381c703421c840b38719039a08540c2813902aa024c144857705c20bb40f181df010a13e42ec840907da187c04f8226810b37540e387210e32073410a8493092a233490885db017a25fc198835304a6030c125824514d628a40548a7708860212122c24f048a334a127c45b19a5092e4a0894b11ca250a10ac1a1042a024c124c181022e152a123c1390e8509162278a62848716ac8ec80b0848333bc67880f719d508f66678cd301ee331a082c1051a16342408d8d10820b08f468d81051a5908f607b81231a45051665280f7194500360a2800c827f04fc0064239a50e003202cc059001905ee0bd800c846f390c00641d583aa003210fc21f0019026e04d800c846b098400642339b6e0032116ce27001908a617e800c843b09440064217842e0032107c7390019082e5b6800c840742cc00641f38e0200320e9cea700190746485800c839b48cc00641cb86da00320e3c52d00190716284800c83871cfc0064185830a00320dec46d001906e6233800c836f1cc400641b58a8e00320d1c54300190686286800c833f142c00641998a920032060c0c1097504de3648136832f0034296870300c901e62d0807883230dac006402f801a05946408161193605a467f803b011a0e641cd849b216600bc6a0883d1a56046c69a85410802129a017c107005e1e3c65481db1975063e2a7839a8177040c05d8940831b0f6c12e418b845200320adc00d0a5a056a0c0c0eb0ba105de602811d199d05c60f68dbd0165051e40380071acd051624a805882271734000400f801e07ca086c73b001902ee143807f8206252a018c20f01fd007e26f80ba800300342a48000803b081c90b4001803a4b240a6801f250e3c6c000401da592053400f84dd006202cc08b8663026a01fc33f811302ce067c006852d00b2) (ReplayFast.packedGroup 6 0x1f401b8005011a0004041816102d2059409c815500de007c027823909ba0164006801b073606a46b886c3125a008414980a3015e064c6ce81b7002e014419d8a4f127a04cc66a4051830a04e40aa81710f921db43e18d5101f6054481c89d8809f023403e808302c205946f0809b031d00de002808d000201f40418161038e00cc08681bd00f6010c1cd854f006d010e00f8005011a05840e38cb503ae1362002c199000900de6f08036800b05940468083043a000403e816102d2061409c805500a2013c02180611d7e009c010808f1a1633c463c8c93020a041c03c8ad5170a0d3c09881db000a329203cccf300da37ea030ccf1148a01fc1084043811a0144081803302ca020c10e809f009e015400f800100fa05840b4813900c2009c021810480c31aec03c80610f4201fc0fb8a6480ff0b3c4b74079824633f463f8c9903ca07846538cb904e60a6c5a4405180aa007c0b2808d0106087404f816902aa250402880bb00660ddc05e85910d76262468a83f11a7901460b2809f00a2342a02ac15500aa01e4086894a80f30154027810d14d50156046808302ca087404f8055036e04e4522841b1a9a298a02ac07900a901ee0e381c5091a04e40b28e37002240ac46b4079811a007c1f782870bd2237c0288d0e80ab06dc0278087129d0146043804f011a09bc4a2404f811a04246694027804e1684008804f200a485a027c04f004e000400f8051202e3f9c0fd8dbc80a305540278027003e071c02881b300aa02f405c8cb50361015600f80270b42013c0aa841f052e2fb40bc405185da0722027c3af004f071c013804f00a2153c89c8163006d014602780271d7e004400f81c700f601442cf8683022e00dc06c82ed00f1014600f807b038e135c3a180d90e3a124c27784dd029605840b1812d1d1606140aa804f004e3afc00884bd00a2025403f85c1119a23b42f0805503d2320c21a894b01fe250c5e1895312c2255416680a680ab0f641408edb062a0fbc1268ccf19a6020402a8c5c812b0d4c89581e905020c540e088cd012e0252040c281062a093421a407f830204d411885a304a606a4094810f0216035c03f4079811a052c03c83d880f700cc02780271d7e00440e3807b0102167c01b816302c2052c03c825a810300cc0278011038e137426b816302c2124c35b82930352096a03dc0331d7e007c0e385b9006e058c0b0814b07b201e426b8e8b0926088432f819b05c6178203cc1c7099e1b641498edb036237ba027c027038e057426e859f006d009e75f801f038e00040a682d9165a016426e84ef09ee009c0b283d90af6240c089874301b21c74255825703d2356c1028e82804f0b640a68f46802300440198027009e01e40e6807b038e16841e680010d06019203cc027002200cc027865f030a071c0aa816502ba39cc11c85ab079a0a5c03c843500bf1fec499404f838e027c0e8815d024e23bc7394027804e027c0b28092804f009c24681cf002200cc02f804f02c2020202fc1c702c639cc2d5868305b23592027c48d001e073a023c1c502f600249464027839a12340e7816502ce003c0e84011891a07140e38047009e05940ae81251ce608e42d58027039604f474380930022085a013c04f02ba08e40e38e730b56049408f812702ca059c02381c5030a12340aa801f074e17f402f80931cfa0e340ad8e870e860fac04c870f0416066c31e83171bf20cbc33680ab01e2009c53580a9034e2bc46b48bdc804f071c0138187089e116c19d80d30f85009e3258cf3194a01740138c488157252c4a081f9109e1104679894c80bf16ac0e28ecd03a223bc4d5819c809f011c24681cd046e013c1c7805f1d9a01ee0e982390b3e0534341405f891a08dc027838f039a071c0e783a5074e017c48884a707d600840a9868280bf07342468237009e073c1d2838f038e080c8d784a707d606743a1404f891a08dc0e68047038e072c0bd81cf0012001c48384a6808f12340e3804f22e6073411b81cb0726011c0e785ab1d4204f2027c48d038a071c0b2815d024e047c739804f22b20e2c00988ef0125013e0ae8239038e39cc2d5812502ca059c246801f0002072c09e8dd3052e024c0ea839107ce066c6cf874304160c241868df904b22eaa00fc1c7017e06b400f848d201648ea00fc0bf009e04e40aa81f10c320cf400f807b00be02fc0f886010c32071c0d08139119a124c81f87c300d6291a00fc07b00be02fc0f88601038e0684064801f119a124c26d86c31aa901ae035833a803f068429480c900f6017c05f81f10c3206b40c1804f003e061409c8155025a052c05580db01fa02d40738ba881b7058403d80bf099e0ecc0ef40ab8c02067c0e38de309f2124c466407b80be02fc0f886190342060c027813900020924096807b22da1e1c42b90390d96045203dca790a5202d4528405f83e21c8403d80ab02ae041403d81ad017e07c439080ab02ae06840c1801f030a055402f8ea11dfa078c05882331ffe07bc06d8c5c815701ec05f801f016602ac049407b83e202fc04680b3012601ec0d741f18272060c027874283c702fc0e384f7080a3a2c71b85a1012503f607e8c60829f053c0a8894a80b7253449e894f00b625120d8c19f1b1106b60c1804f02721c643a140bf817e04e45228155027202fc49e8139017e291c05f804f0272)))) (q (q (ReplayFast.packedGroup 6 0x6c059800102aa00dc1fe4019802e006c059803b000208bc1cd8019003602cc03e800900021ba406881590c22005c202803b033e00840ed91c3024e098c013829102c20c2a013c1a3094d008600d8001004243843cb85ad03d5008600c801b016601f400480010dd203440ac8611007205940224019802e006c059803b003205540048de911be0e642c280f921c201746798051008604ec427401b8b76005c0048001004e06a46f480e9003608242b781270042393200dc009002e009c6f4818503ba006c0aa8001026a03fc8088fe71b4e03945f6830707f9009e00486630019006e00b800102aa0ff400d816102ca008408040198012008c02a81e503c20062011cc43188204745f84019802e00040aa83fd001207a40f5801b02c20594010878d1881005e00080a10479004603488068013004401a800102aa00240118105006236cc086816102d2005c05e83991bd2154c2c28c9f21c222d474e8201004e065200bc011001204340118105005a1f440188155030a45842038105072200cc0b4816502c204e40ec8155000236cc0c2803d00320a3400b81a30f6900660b48161020a000402880410f2e006437a802e8083156c0d18220807b07640aa8229091e005c1468cf301621b2437486e51d3a019c2d68427061646540298403109d005e5bd8016806305540008009004604146d98011006a04346b8839b0352154c2a786e502c205940b48201032a2e941498027816206fc13a803c8047004401a8023242e002411e402380220434000802302ca0082011c01102c200240aa8001020236ca010c045112100460238009800200240aa90b480130004004815523fe0eb2004c6110002166c947866a8003015c0868021000206f40e18005002206a40048041242e0e6c0c5854f00450026004802100ae00040de810d038600440d4801f0455002602b8001037a007c0868021000a070c0088009035200c2004c1550082495c90b839b1d8e062a000c057004200040cc804e8003015c010810d0002071c0e280090472074c0c98fe1029100860cc8059021a015c0aa803300b6001401085a1052e04e401386bb009210d44c4405b800a024a02cc1c5091a12c408680570002071c02c80650ce6450202cc1c5091a12c404f810d00ae00040e3805909f205740368fae80b3027c11c815f0319015e02b82f900ae058c111813902ce018402c803300e2016c03740718272061402d89d280df29245298a47019229446aa92c3044a1e0416c8d611ed6286a02dc2230066061402b813902c6059c030805900b60b1c0bf405b858e276c4f2833923ae278a02cc1390446015c0b1816700c20b1c0c281550066016c172893d0672016460f89da80b30d1402c406183e6004202dc05705f205540198139030a251402d806080af173402b406192c625540a1896080b3253410c894480af001411180850125014e7ca8a7a809b04340aa80e319a501162478673045100963738960800f001c0cc8025023a34ba003c0070332031468f4025800e06640628c1c800f001c0cc80f31a5d001e0128d37009a01142d0928f1bce3b54003921703aa100401f883503860042026c0251a2e168476a8c91251e12f46e98cb3008a067c02681bd03021bbc01f8e871a7e046433787071a3100fe0e3803f07ce17140cd404d80a60132022c025009a002468b804500a701dc687404582aa19a423c4009a0de071c022821d0012001c6f089070a9e0e542538216809b00946098c2b0af616840269005073101362d0857b251e379c6e98297000e2ffc5fc839b03aa10042038c1d032e2fcc0778ff70122014c61640259846009402c404581aa3862012c0f51a5e00941d88cb710763c848378071192e34fc2068c6b00ae02b4626402581ea34bc0e38025038a123427c840100e633b2012cfe31ba632dc0528c4d038e12f40cf840109f23a1c2668d3f192e0a9402b87930f2a1de4161804d004a31f46358045031e0a5a02cc5b30111015602c8c4280a3019c678404782ee334a016c1c5033e3b7a011cdd31d4207b2005c199003e011c03086630332002c09a8055017634c40cc804700c2002c02880210cc6060425d87d101ba37a4390927b005a05d2005c04703320144010876700463bcc6f480610cc61bbc385870702aa02ec652816b030a002c14c877280a3011c030857700a2198c0d181b50332363c03781b70e0e186c2b085d909f2055405d8db30402057c088849880df011c030857700a2198c0cc8055017636cc0b08200808f06640378047000a20f2023c047012501be0cc801f251d00b60cc815500c215dc33180dd00a202ec0c082091a6a310c25d870f0e3234cc337802d004230646f491ef1de649d4652849b00ea06aa016cd8f03ce07946858241028a00b41378275035501860cc8105137a062a02ccc410236312a02ac66301820602028c663174d011e027906f091a071c0e284f900e60e640458007008d013e706839511be0e5c2a790050165010e0a88141128100ae0108005004236cc01580eb174e00de0b081008057172c01b8db3198e333c07b8279033e00840b4816102ca09041008c790b3e1ba437288330cf212c40be802b094209dc5b14037800a00860858021182203dc60b4021821604740958d08802f066c3d380ca801b08ac0184005800a066402140058332) (ReplayFast.packedGroup 5 0x44f0401780022a52009c1390002293c09c89d3019a003609c8155127a055400b894d036e061400081551296004c4a083550019005e0c2800102aa252c00989410036005c07f401b800205544a5801b12720c6405b401b82aa24cc00d8d7b004d006e0aa8933000205544a589371f1e21643ae88411272006c01280df00d5006e00d8155002602f4017832b1cd247fc19b802704c60b64898891b03fe049c4a2804b1e6e007a013c15512760b34013823a805f00040aa801b002602f44a58939005e24ec420827b126d00be0aa801b1a0e24e200dc155003500960008155129624ec49b82cd0ad1007e0aa894e802f3e644a14013830a00e40008155003e005c1aa802f0026252c019918e802700040aa8017129600946f980130c3203fa012c00102aa005c0db894b231e21643ae88551052189c0a7802512c2038432985e31fea4b42012c1b7004a00040aa8017036e252c01a898d1be641fc07f4035800205541aa894b019e0ff43bd8938804b055400b8355027e00040aa894b231e21643ae88570f0e149c0128df302e623f407f80c30376265a009c1a3033e06e41c58cb50026047c11b401f803e05544a1800102aa252c00b918f10a221646b0875d128a24e47b58775129e06dc4a6401f82aa06144998185006e00ec00081551d7e252c4a180351aae07ec0618199003e35dc5c38fc88077005c0008155129603fc6f98942806f05540c2893302aa06144a28155128e00ec89f8155006e24ea01dc00102aa005c1aa894b12860c1c49c918f036e214442d894e807305544a14037857a00d200bc155002d00d60aa805e804b0554012403390b21d740aa9223129d00c61e68146805f0d140aa833912a900b653b834520fa35643e1922300022a5a015c00114ed009e0aa821a8043074c0c8922d125900360c48932801308b401585a1251e3b5401f4001821a008400481850272274c09c8001001a1b248b48a468043002409c8a50801300cc0048001001a008401386c9082644fc7ca80c7142e41e45204027804e0c7454c40278042000400681a5222100860008185163604dc4f14001800204e400cc15507f900360aa810d003200341cf8139004206144a680270a461b2493f88530fe636644a2402792aa25840b7895c804300242e68223011a024c1c58185128224cc00c850700120d144a6886d193a03fc82589388037061449940198066253a00bc139127900360048223011a1d02004c199021a005c0b48001001200649478093001a006c48983b103d9006e94786110b3619aa006c00b012637a40064019802e05a402340178272005c00c8001251e20f400740198032)) (q (ReplayFast.packedGroup 4 0xb343ba806b1636273c4e88003139a00dc4ec400986721f0c6a88726800f001c31389d8800f006c000c0010072001a000c005000e00b40b68139003e00ec07f8025228a09ec0004007800a001c09c8a47066e0c748fe804b0f8600f4538400794f6001c1078005148e0cdc2958009025e28d2004c0ff04f600ac01a8a0a800f04e4523800523221f0c6a88d59063614ac215916d176200cc7b68f8d146a04b40618a0b0d86188c3d84005830a005c0028007007229e2003c9e3000b0664007870b0e06001400381830016173c0048ed50041002e0c184dd005e080c65a83cd0039001e00980170332003c381800706aa006400582010b9e4a3a005c199001e05842e78011008d001e2e7800c800b003c2e7800f0e0606640098355002e0034003800502c20f4c1008018800f004c00b8199001e1c2c383800b000e00a400681b706aa37a42bd8e0d013a329492a81cd23d2018c00c8031145a3064011831d0bd2009c8888ab2801f06640268199011a0be41ee800f07bd00260aa8008807b055411a400d8266003201dc3030019005600a800c8073039c0064037847e003201ad13d001900ce845800c805f068c26d402d81920032013c0ed001900060008a3c803f000452740178026005c00f801a804b0004145401f801a00040db802c8037) (q (ReplayFast.packedGroup 1 0x1c19c80030036276400a86f506bd001e00083390f863544090801a8007000409c89d30002001c00483390e4e21543d2800500020ce41ae82ff06be) (ReplayFast.packedGroup 0 0x185027200044e98001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31840 : (runProg 6 (evenMask 217) (s31840,get4 s31840 0) p31840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h84 h88 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s31840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1951,(R (R Z6818 u24 24) u88 88),Z1951,Z1951⟩,Z2768⟩,⟨⟨(R u84 Z179 84),(R (R Z4132 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1342,(R (R Z5174 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2083,(R (R Z7276 u44 44) u108 108),Z2083,Z2083⟩,Z2946⟩,⟨⟨Z392,Z4476,Z392,Z392⟩,⟨(R u29 Z1473 29),Z5458,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z7718,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3082⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4826,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1729,Z5668,Z1729,Z1729⟩,(R u113 Z2554 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨Z1974,(R (R Z6863 u44 44) u108 108),Z1974,Z1974⟩,Z2785⟩,⟨⟨(R Z244 u77 77),(R (R Z4154 u14 14) u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨Z2156,(R (R Z7509 u24 24) u88 88),Z2156,Z2156⟩,Z2982⟩,⟨⟨Z495,(R Z4632 u103 103),Z495,Z495⟩,⟨(R u29 Z1507 29),Z5538,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z7774,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 Z3199 128)⟩,⟨⟨Z883,Z4856,Z883,Z883⟩,⟨Z1770,Z5734,Z1770,Z1770⟩,(R u113 Z2604 113),Z3534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1173 u24 24),(R (R Z5136 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2033,(R (R Z7002 u44 44) u108 108),Z2033,Z2033⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z299 u78 78),(R (R Z4172 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1410,Z5255,Z1410,Z1410⟩,⟨Z2204,(R (R Z7637 u24 24) u88 88),Z2204,Z2204⟩,Z2998⟩,⟨⟨(R u76 Z542 76),(R (R Z4759 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1567 29),Z5577,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R (R Z7830 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨(R Z959 u20 20),Z4887,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,Z5798,Z1828,Z1828⟩,(R u84 Z2664 84),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2049,(R (R Z7121 u44 44) u108 108),Z2049,Z2049⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z348 u103 103),(R Z4224 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5289 u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2297 45),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3041⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4781,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5623,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2515 113),Z3351⟩,⟨⟨(R u84 Z1025 84),(R (R Z5069 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1871,Z5844,Z1871,Z1871⟩,(R Z2731 u125 125),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z5106 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1960,(R (R Z6825 u24 24) u88 88),Z1960,Z1960⟩,Z2772⟩,⟨⟨(R u76 Z185 76),(R (R Z4138 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1351,(R (R Z5179 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u45 Z2096 45),(R (R Z7335 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2959⟩,⟨⟨(R u1 Z421 1),Z4506,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1484 93),Z5500,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R Z7734 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4831,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1737,Z5699,Z1737,Z1737⟩,(R u113 Z2558 113),Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1984,(R (R Z6867 u44 44) u108 108),Z1984,Z1984⟩,(R u63 Z2796 63)⟩,⟨⟨Z263,(R (R (R Z4158 u14 14) u78 78) u103 103),Z263,Z263⟩,⟨Z1382,Z5229,Z1382,Z1382⟩,⟨Z2171,(R (R Z7550 u44 44) u108 108),Z2171,Z2171⟩,Z2986⟩,⟨⟨Z505,Z4688,Z505,Z505⟩,⟨(R u93 Z1530 93),Z5549,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),(R (R Z7779 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z907 u20 20),Z4864,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1811,Z5747,Z1811,Z1811⟩,(R u113 Z2614 113),Z3543⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z1192,(R (R Z5141 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2037,Z7013,Z2037,Z2037⟩,Z2840⟩,⟨⟨Z309,(R (R Z4176 u14 14) u78 78),Z309,Z309⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨(R Z2212 u44 44),(R (R Z7648 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3005 63)⟩,⟨⟨(R u76 Z546 76),(R (R Z4763 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1581 93),Z5589,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u128 (R u80 Z2481 80) 128),(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R u84 Z969 84),Z4901,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1837,Z5808,Z1837,Z1837⟩,Z2671,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,(R (R Z7152 u44 44) u108 108),Z2068,Z2068⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z352 u103 103),Z4318,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u76 Z1451 76),Z5301,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2306 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4810,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5633,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u113 Z2519 113),Z3390⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5089 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1906 109),Z5864,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2748,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),(R (R Z5110 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1965,(R (R Z6841 u44 44) u108 108),Z1965,Z1965⟩,Z2776⟩,⟨⟨(R u1 Z195 1),(R (R Z4144 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,(R (R Z5184 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z7357,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2965⟩,⟨⟨(R u65 Z447 65),(R Z4560 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R (R Z7748 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4838,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5717 u103 103),Z1755,Z1755⟩,(R u49 Z2579 49),Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1998,Z6890,Z1998,Z1998⟩,(R u63 Z2804 63)⟩,⟨⟨Z285,(R (R Z4163 u14 14) u78 78),Z285,Z285⟩,⟨Z1400,Z5233,Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R (R Z7576 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2990⟩,⟨⟨Z529,Z4712,Z529,Z529⟩,⟨Z1553,Z5556,Z1553,Z1553⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7799 u44 44) u108 108),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u84 Z922 84),Z4873,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,(R Z5763 u103 103),Z1815,Z1815⟩,Z2626,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),(R (R Z5145 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,(R (R Z7020 u44 44) u108 108),Z2041,Z2041⟩,Z2852⟩,⟨⟨Z318,(R (R Z4180 u14 14) u78 78),Z318,Z318⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5277 u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2232,(R (R Z7656 u24 24) u88 88),Z2232,Z2232⟩,(R u63 Z3016 63)⟩,⟨⟨Z551,Z4771,Z551,Z551⟩,⟨(R u93 Z1593 93),(R Z5600 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2507 113),Z3320⟩,⟨⟨Z979,(R (R Z5061 u14 14) u78 78),Z979,Z979⟩,⟨Z1850,(R Z5819 u103 103),Z1850,Z1850⟩,Z2675,Z3633⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4036,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1307,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1307,Z1307⟩,⟨Z2073,(R (R Z7156 u44 44) u108 108),Z2073,Z2073⟩,(R u49 Z2907 49)⟩,⟨⟨Z360,Z4407,Z360,Z360⟩,⟨(R u76 Z1455 76),Z5307,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),(R (R Z7705 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3054⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4815,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5647,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2530 49),Z3399⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z5093 u14 14) u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1936,(R (R Z6724 u44 44) u108 108),Z1936,Z1936⟩,Z2753,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),(R (R Z5115 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,(R (R Z6856 u44 44) u108 108),Z1969,Z1969⟩,Z2780⟩,⟨⟨(R u65 Z227 65),(R (R Z4148 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R Z5190 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2133,(R (R Z7380 u44 44) u108 108),Z2133,Z2133⟩,Z2975⟩,⟨⟨Z469,Z4605,Z469,Z469⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z7760,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R Z5725 u103 103),Z1761,Z1761⟩,(R u49 Z2590 49),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1169 u24 24),(R (R Z5132 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2003,(R (R Z6974 u24 24) u88 88),Z2003,Z2003⟩,Z2817⟩,⟨⟨(R Z294 u78 78),(R (R Z4167 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1406,Z5244,Z1406,Z1406⟩,⟨Z2187,(R (R Z7615 u44 44) u108 108),Z2187,Z2187⟩,Z2994⟩,⟨⟨(R Z536 u12 12),(R (R Z4755 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5563 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7820 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u128 Z3306 128)⟩,⟨⟨Z927,(R Z4880 u103 103),Z927,Z927⟩,⟨Z1821,(R Z5790 u103 103),Z1821,Z1821⟩,Z2660,Z3586⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R (R Z5151 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2045,Z7099,Z2045,Z2045⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z332,Z4194,Z332,Z332⟩,⟨(R u76 Z1442 76),(R Z5285 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2237 u108 108),(R (R Z7663 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3029⟩,⟨⟨Z558,Z4775,Z558,Z558⟩,⟨(R (R Z1628 u24 24) u64 64),Z5606,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2511 113),Z3335⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1866 u108 108),(R Z5828 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2713 113),Z3665⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4123 u14 14) u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1327,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1327,Z1327⟩,⟨(R Z2079 u103 103),(R (R Z7265 u44 44) u108 108),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4450,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5435 u103 103),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7709,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u80 Z757 80),Z4819,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2550 113),Z3427⟩,⟨⟨Z1065,(R (R Z5097 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1946,Z6743,Z1946,Z1946⟩,Z2760,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,(R (R Z6821 u24 24) u88 88),Z1954,Z1954⟩,Z2769⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4134 u14 14) u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1343,(R (R Z5175 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R (R Z7313 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2950⟩,⟨⟨(R u80 Z397 80),Z4494,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z7719,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4827,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1730,Z5676,Z1730,Z1730⟩,(R u113 Z2555 113),Z3463⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z1140,(R (R Z5120 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1975,(R (R Z6864 u44 44) u108 108),Z1975,Z1975⟩,Z2787⟩,⟨⟨Z247,(R (R Z4155 u14 14) u78 78),Z247,Z247⟩,⟨Z1376,Z5220,Z1376,Z1376⟩,⟨(R Z2157 u44 44),(R (R Z7532 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2983⟩,⟨⟨(R u76 Z499 76),(R Z4636 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1509 29),Z5539,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7776 u44 44) u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R Z3209 u125 125)⟩,⟨⟨Z900,Z4857,Z900,Z900⟩,⟨Z1787,Z5735,Z1787,Z1787⟩,(R u113 Z2605 113),Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,(R (R Z5138 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2034,(R (R Z7009 u44 44) u108 108),Z2034,Z2034⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z300,(R (R Z4173 u14 14) u78 78),Z300,Z300⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨Z2205,(R (R Z7639 u24 24) u88 88),Z2205,Z2205⟩,Z2999⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5578,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u128 (R u80 Z2471 80) 128),(R u128 (R Z3312 u127 127) 128)⟩,⟨⟨(R Z960 u20 20),Z4890,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z5800,Z1830,Z1830⟩,(R u84 Z2667 84),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z7138 u44 44) u108 108),Z2050,Z2050⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z349 u103 103),Z4234,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1448 84),(R Z5290 u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2298 45),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3045⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4782,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5625 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2516 113),Z3352⟩,⟨⟨(R u84 Z1030 84),(R (R Z5070 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1873 45),Z5845,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2734,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1101,Z1101⟩,⟨Z1962,(R (R Z6826 u24 24) u88 88),Z1962,Z1962⟩,Z2773⟩,⟨⟨(R u84 Z186 84),(R (R Z4139 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1353,(R (R Z5180 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2107,(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),Z2107,Z2107⟩,Z2961⟩,⟨⟨(R u65 Z440 65),Z4534,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4834,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,Z2574,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),(R (R Z5124 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,Z6869,Z1987,Z1987⟩,Z2797⟩,⟨⟨Z276,(R (R (R Z4159 u14 14) u78 78) u103 103),Z276,Z276⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2179,(R (R Z7567 u24 24) u88 88),Z2179,Z2179⟩,Z2987⟩,⟨⟨(R Z510 u78 78),Z4694,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1531 93),(R Z5551 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7780 u44 44) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z908,Z4866,Z908,Z908⟩,⟨(R Z1812 u103 103),Z5750,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2615 113),Z3563⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R Z5142 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2038,(R (R Z7016 u44 44) u108 108),Z2038,Z2038⟩,Z2841⟩,⟨⟨Z310,(R (R Z4177 u14 14) u78 78),Z310,Z310⟩,⟨Z1417,Z5265,Z1417,Z1417⟩,⟨Z2229,(R (R Z7649 u24 24) u88 88),Z2229,Z2229⟩,(R u63 Z3006 63)⟩,⟨⟨(R u76 Z547 76),(R (R Z4764 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1582 93),(R Z5590 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2491 49),(R u128 Z3316 128)⟩,⟨⟨(R u84 Z970 84),(R (R Z5058 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1845,Z5809,Z1845,Z1845⟩,(R u84 Z2672 84),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,(R (R Z7153 u44 44) u108 108),Z2069,Z2069⟩,(R Z2889 u88 88)⟩,⟨⟨Z353,Z4381,Z353,Z353⟩,⟨Z1452,Z5303,Z1452,Z1452⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7690 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4811,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,(R u113 Z2521 113),Z3392⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5090 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1917 109),Z5866,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2749,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),(R (R Z5111 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1966,Z6843,Z1966,Z1966⟩,Z2777⟩,⟨⟨(R u1 Z207 1),(R (R Z4145 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1357,(R (R Z5185 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2968⟩,⟨⟨(R u65 Z452 65),Z4580,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R (R Z7749 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4844,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z5718,Z1756,Z1756⟩,(R u49 Z2586 49),Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z5129 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1999,Z6909,Z1999,Z1999⟩,(R u63 Z2805 63)⟩,⟨⟨Z286,(R (R Z4164 u14 14) u78 78),Z286,Z286⟩,⟨Z1401,Z5238,Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z7592,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2991⟩,⟨⟨Z531,(R (R Z4751 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1554 29),(R Z5559 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z7800 u44 44) u108 108),Z2435,Z2435⟩,(R u128 Z3303 128)⟩,⟨⟨(R u84 Z923 84),Z4874,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1817 u103 103),(R Z5764 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2628,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R (R Z5146 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2042,Z7045,Z2042,Z2042⟩,(R Z2861 u64 64)⟩,⟨⟨Z320,(R (R Z4182 u14 14) u78 78),Z320,Z320⟩,⟨(R (R Z1439 u12 12) u20 20),Z5278,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2233,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),Z2233,Z2233⟩,(R u63 Z3018 63)⟩,⟨⟨Z554,Z4772,Z554,Z554⟩,⟨(R Z1604 u127 127),Z5601,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2508 113),Z3325⟩,⟨⟨Z980,(R (R Z5062 u14 14) u78 78),Z980,Z980⟩,⟨Z1854,(R Z5820 u103 103),Z1854,Z1854⟩,(R u49 Z2682 49),Z3639⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4038,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1321,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1321,Z1321⟩,⟨Z2075,Z7240,Z2075,Z2075⟩,(R u113 Z2921 113)⟩,⟨⟨Z366,Z4409,Z366,Z366⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5308,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2318 109),Z7706,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3056⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4816,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2531 49),Z3417⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1937,Z6726,Z1937,Z1937⟩,Z2754,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R (R Z5116 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1971,Z6857,Z1971,Z1971⟩,Z2781⟩,⟨⟨(R u65 Z232 65),(R (R Z4151 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨Z2136,(R (R Z7381 u44 44) u108 108),Z2136,Z2136⟩,Z2976⟩,⟨⟨(R Z483 u12 12),(R Z4624 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1502 29),(R Z5534 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R (R Z7769 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4851 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R Z5728 u103 103),Z1762,Z1762⟩,(R u49 Z2591 49),Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1170 u24 24),(R (R Z5133 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2030,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z2030,Z2030⟩,Z2820⟩,⟨⟨(R Z295 u78 78),(R (R Z4168 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R Z2188 u108 108),(R (R Z7616 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2995⟩,⟨⟨(R Z537 u12 12),(R (R Z4756 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1564 29),(R Z5564 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7821 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3307 128)⟩,⟨⟨Z928,(R Z4881 u103 103),Z928,Z928⟩,⟨Z1822,(R Z5792 u103 103),Z1822,Z1822⟩,(R u84 Z2661 84),Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3942 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5152 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2046,(R (R Z7110 u24 24) u88 88),Z2046,Z2046⟩,Z2867⟩,⟨⟨Z340,Z4202,Z340,Z340⟩,⟨Z1443,(R Z5286 u103 103),Z1443,Z1443⟩,⟨(R Z2238 u108 108),(R (R Z7664 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3033⟩,⟨⟨Z564,(R Z4776 u103 103),Z564,Z564⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5617 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2512 113),Z3337⟩,⟨⟨(R u84 Z1018 84),(R (R Z5066 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1868 u108 108),(R Z5829 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2714 113),Z3668⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4124 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1329,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1329,Z1329⟩,⟨(R Z2080 u103 103),(R (R Z7272 u44 44) u108 108),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4455,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z5441,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R (R Z7712 u44 44) u108 108),Z2329,Z2329⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u80 Z758 80),Z4822,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3428⟩,⟨⟨(R u93 Z1070 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1947,(R (R Z6757 u44 44) u108 108),Z1947,Z1947⟩,Z2762,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z1956,Z1956⟩,Z2770⟩,⟨⟨(R u76 Z182 76),(R (R Z4136 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1348,(R (R Z5176 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u45 Z2090 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2953⟩,⟨⟨(R Z402 u88 88),Z4499,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z7723,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4829,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1735,Z5677,Z1735,Z1735⟩,(R u113 Z2556 113),Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z5121 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1976,(R (R Z6865 u44 44) u108 108),Z1976,Z1976⟩,(R u63 Z2789 63)⟩,⟨⟨Z259,(R (R Z4156 u14 14) u78 78),Z259,Z259⟩,⟨Z1380,Z5223,Z1380,Z1380⟩,⟨(R Z2159 u44 44),(R (R Z7539 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2984⟩,⟨⟨(R u76 Z500 76),Z4660,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1527 93),Z5540,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z7777 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z901,Z4859,Z901,Z901⟩,⟨Z1799,Z5736,Z1799,Z1799⟩,(R u113 Z2612 113),Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R (R Z5139 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2035,Z7011,Z2035,Z2035⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z302,(R (R Z4174 u14 14) u78 78),Z302,Z302⟩,⟨Z1412,(R Z5260 u103 103),Z1412,Z1412⟩,⟨Z2209,(R (R Z7641 u24 24) u88 88),Z2209,Z2209⟩,(R u63 Z3000 63)⟩,⟨⟨(R u76 Z544 76),(R (R Z4761 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5579,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u80 Z2476 80),(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨(R u84 Z967 84),Z4895,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,Z5803,Z1831,Z1831⟩,(R u84 Z2669 84),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2052,(R (R Z7145 u44 44) u108 108),Z2052,Z2052⟩,Z2878⟩,⟨⟨(R Z350 u103 103),Z4236,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u76 Z1449 76),Z5295,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2299 45),(R (R Z7673 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4800,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5627 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2517 113),Z3357⟩,⟨⟨(R u84 Z1031 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1894,Z5854,Z1894,Z1894⟩,Z2743,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R (R Z5108 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1963,Z6831,Z1963,Z1963⟩,Z2774⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4140 u14 14) u78 78),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1354,(R (R Z5181 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2962⟩,⟨⟨(R u65 Z441 65),Z4539,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5510,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z7742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4835,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1752,Z5708,Z1752,Z1752⟩,Z2575,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),(R (R Z5125 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,Z6874,Z1989,Z1989⟩,(R u63 Z2801 63)⟩,⟨⟨Z277,(R (R (R Z4160 u14 14) u78 78) u103 103),Z277,Z277⟩,⟨Z1386,Z5231,Z1386,Z1386⟩,⟨Z2180,(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),Z2180,Z2180⟩,Z2988⟩,⟨⟨Z512,Z4696,Z512,Z512⟩,⟨(R u93 Z1533 93),Z5552,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R (R Z7797 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u84 Z920 84),(R Z4868 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1813 u103 103),Z5756,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2616 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,(R (R Z5143 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2039,(R (R Z7017 u44 44) u108 108),Z2039,Z2039⟩,Z2843⟩,⟨⟨Z314,(R (R Z4178 u14 14) u78 78),Z314,Z314⟩,⟨Z1420,Z5266,Z1420,Z1420⟩,⟨Z2230,(R (R Z7652 u24 24) u88 88),Z2230,Z2230⟩,Z3009⟩,⟨⟨(R u76 Z548 76),(R (R Z4765 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2505 49),Z3317⟩,⟨⟨(R u84 Z971 84),(R (R Z5059 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1847,Z5811,Z1847,Z1847⟩,(R u84 Z2673 84),Z3619⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,⟨(R u93 Z1299 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,(R (R Z7154 u44 44) u108 108),Z2070,Z2070⟩,Z2893⟩,⟨⟨Z354,Z4402,Z354,Z354⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5304,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2313 109),Z7697,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z724,Z4813,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5644,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2527 49),Z3395⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5091 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z6719 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2750,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),(R (R Z5112 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1967,Z6848,Z1967,Z1967⟩,Z2778⟩,⟨⟨(R u65 Z221 65),(R (R Z4146 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R (R Z5187 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R Z7377 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2971⟩,⟨⟨(R Z455 u77 77),(R Z4592 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5529,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R Z2381 u78 78),(R (R Z7751 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4845,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,Z5721,Z1759,Z1759⟩,(R u49 Z2588 49),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1161,Z1161⟩,⟨Z2001,(R (R Z6925 u44 44) u108 108),Z2001,Z2001⟩,(R u63 Z2807 63)⟩,⟨⟨Z289,(R (R Z4165 u14 14) u78 78),Z289,Z289⟩,⟨Z1403,(R Z5239 u103 103),Z1403,Z1403⟩,⟨(R Z2185 u108 108),(R (R Z7605 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2992⟩,⟨⟨(R Z533 u12 12),(R (R Z4753 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1555 29),(R Z5561 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7801 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u84 Z924 84),(R Z4876 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,(R Z5766 u103 103),Z1818,Z1818⟩,Z2645,Z3581⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),(R (R Z5148 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,(R (R Z7061 u44 44) u108 108),Z2043,Z2043⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z323,(R (R Z4183 u14 14) u78 78),Z323,Z323⟩,⟨Z1440,Z5282,Z1440,Z1440⟩,⟨Z2235,(R (R Z7661 u24 24) u88 88),Z2235,Z2235⟩,Z3023⟩,⟨⟨Z555,Z4773,Z555,Z555⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,(R u113 Z2509 113),Z3331⟩,⟨⟨Z982,(R (R Z5063 u14 14) u78 78),Z982,Z982⟩,⟨Z1860,(R Z5821 u103 103),Z1860,Z1860⟩,(R u49 Z2693 49),Z3642⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4044,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1322,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1322,Z1322⟩,⟨(R Z2077 u103 103),(R (R Z7241 u44 44) u108 108),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z375 u16 16),Z4426,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u84 Z1457 84),Z5310,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2319 109),Z7707,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3061⟩,⟨⟨(R Z750 u13 13),Z4817,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2532 49),Z3422⟩,⟨⟨Z1042,(R (R Z5095 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1940,(R (R Z6736 u24 24) u88 88),Z1940,Z1940⟩,Z2757,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R (R Z5117 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1972,Z6858,Z1972,Z1972⟩,Z2782⟩,⟨⟨(R u65 Z233 65),(R (R Z4152 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z5213,Z1369,Z1369⟩,⟨Z2144,(R (R Z7501 u24 24) u88 88),Z2144,Z2144⟩,Z2978⟩,⟨⟨(R u76 Z488 76),(R Z4628 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1504 29),Z5535,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7770,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4854,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R Z5729 u103 103),Z1763,Z1763⟩,(R u113 Z2602 113),Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1171 u24 24),(R (R Z5134 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2031,Z6984,Z2031,Z2031⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R Z297 u78 78),(R (R Z4170 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1408,(R Z5250 u103 103),Z1408,Z1408⟩,⟨Z2189,(R (R Z7635 u24 24) u88 88),Z2189,Z2189⟩,Z2996⟩,⟨⟨(R u76 Z539 76),(R (R Z4757 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1565 29),Z5569,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7824 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R u128 Z3308 128)⟩,⟨⟨Z934,Z4885,Z934,Z934⟩,⟨Z1824,(R Z5793 u103 103),Z1824,Z1824⟩,Z2662,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3978 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),Z2047,Z2047⟩,(R u128 Z2868 128)⟩,⟨⟨Z343,Z4206,Z343,Z343⟩,⟨(R u84 Z1444 84),(R Z5287 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2239 u108 108),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3034⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4777,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5621,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2513 113),Z3339⟩,⟨⟨(R u84 Z1019 84),(R (R Z5067 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1869 u108 108),(R Z5832 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2719 113),Z3672⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4130 u14 14) u78 78),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1330,(R (R Z5172 u14 14) u78 78),Z1330,Z1330⟩,⟨(R Z2081 u103 103),(R (R Z7273 u44 44) u108 108),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 Z381 80),Z4462,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1469 29),Z5443,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R (R Z7715 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 Z759 80),Z4823,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,(R u113 Z2552 113),Z3430⟩,⟨⟨(R u93 Z1076 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R (R Z6772 u44 44) u108 108),Z1948,Z1948⟩,Z2763,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,(R (R Z5105 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1957,(R (R Z6823 u24 24) u88 88),Z1957,Z1957⟩,Z2771⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4137 u14 14) u78 78),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1350,(R (R Z5178 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u45 Z2095 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2958⟩,⟨⟨(R u1 Z408 1),Z4500,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5499,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2337 45),Z7733,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 Z811 80),(R Z4830 u103 103),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1736,(R Z5684 u103 103),Z1736,Z1736⟩,(R u113 Z2557 113),Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1983,(R (R Z6866 u44 44) u108 108),Z1983,Z1983⟩,(R u63 Z2795 63)⟩,⟨⟨Z260,(R (R (R Z4157 u14 14) u78 78) u103 103),Z260,Z260⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨Z2170,(R (R Z7549 u44 44) u108 108),Z2170,Z2170⟩,Z2985⟩,⟨⟨(R u76 Z501 76),Z4680,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1528 93),(R Z5543 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7778 u44 44) u108 108),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z906 u20 20),(R Z4860 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,Z5744,Z1800,Z1800⟩,(R u113 Z2613 113),Z3542⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1191,Z1191⟩,⟨Z2036,Z7012,Z2036,Z2036⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z308,(R (R Z4175 u14 14) u78 78),Z308,Z308⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R Z2210 u44 44),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3004 63)⟩,⟨⟨(R u76 Z545 76),(R (R Z4762 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1580 93),Z5581,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u128 (R u80 Z2477 80) 128),(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u84 Z968 84),Z4898,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1834,Z5807,Z1834,Z1834⟩,(R u84 Z2670 84),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z7148,Z2067,Z2067⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z351 u103 103),Z4314,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u84 Z1450 84),Z5296,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),(R (R Z7674 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4805 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5629 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u113 Z2518 113),Z3385⟩,⟨⟨(R u84 Z1035 84),(R (R Z5088 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1905 109),Z5855,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2747,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5109 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1964,Z6840,Z1964,Z1964⟩,Z2775⟩,⟨⟨Z194,(R (R Z4142 u14 14) u78 78),Z194,Z194⟩,⟨Z1355,(R (R Z5183 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R (R Z7346 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2964⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z7743,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3158⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4836,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1753,(R Z5709 u103 103),Z1753,Z1753⟩,(R u49 Z2578 49),Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z5127 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1993,(R (R Z6889 u24 24) u88 88),Z1993,Z1993⟩,(R u63 Z2802 63)⟩,⟨⟨Z283,(R (R Z4162 u14 14) u78 78),Z283,Z283⟩,⟨Z1388,Z5232,Z1388,Z1388⟩,⟨Z2182,(R (R Z7575 u24 24) u88 88),Z2182,Z2182⟩,Z2989⟩,⟨⟨Z525,Z4711,Z525,Z525⟩,⟨(R u93 Z1535 93),Z5555,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),(R (R Z7798 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3301 128)⟩,⟨⟨(R u84 Z921 84),Z4872,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1814 u103 103),Z5757,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2617 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),(R (R Z5144 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2040,(R (R Z7019 u44 44) u108 108),Z2040,Z2040⟩,Z2846⟩,⟨⟨Z317,(R (R Z4179 u14 14) u78 78),Z317,Z317⟩,⟨Z1426,Z5274,Z1426,Z1426⟩,⟨Z2231,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),Z2231,Z2231⟩,(R u63 Z3011 63)⟩,⟨⟨Z550,(R (R Z4766 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1591 93),Z5599,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2506 113),Z3319⟩,⟨⟨(R u84 Z972 84),(R (R Z5060 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1848,Z5812,Z1848,Z1848⟩,(R u84 Z2674 84),Z3620⟩⟩,⟨⟨⟨Z141,(R Z4020 u103 103),Z141,Z141⟩,⟨Z1304,(R (R Z5163 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2072,(R (R Z7155 u44 44) u108 108),Z2072,Z2072⟩,(R u49 Z2895 49)⟩,⟨⟨Z357,Z4404,Z357,Z357⟩,⟨(R u84 Z1454 84),Z5305,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2314 109),(R (R Z7698 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4814,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2529 49),Z3397⟩,⟨⟨(R u84 Z1039 84),(R (R Z5092 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,Z2752,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),(R (R Z5113 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,(R (R Z6849 u44 44) u108 108),Z1968,Z1968⟩,Z2779⟩,⟨⟨(R u65 Z226 65),(R (R Z4147 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R (R Z5188 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R (R Z7378 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2973⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨Z2382,Z7754,Z2382,Z2382⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4846,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,Z5723,Z1760,Z1760⟩,(R u49 Z2589 49),Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5131 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2002,(R (R Z6971 u24 24) u88 88),Z2002,Z2002⟩,Z2810⟩,⟨⟨Z292,(R (R Z4166 u14 14) u78 78),Z292,Z292⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨(R Z2186 u108 108),(R (R Z7613 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2993⟩,⟨⟨(R Z535 u12 12),(R (R Z4754 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1556 29),(R Z5562 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7818 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u128 Z3305 128)⟩,⟨⟨Z926,(R Z4879 u103 103),Z926,Z926⟩,⟨Z1819,Z5779,Z1819,Z1819⟩,(R Z2652 u20 20),Z3582⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z7066,Z2044,Z2044⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z329,(R (R Z4184 u14 14) u78 78),Z329,Z329⟩,⟨(R u84 Z1441 84),Z5283,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2236 u108 108),(R (R Z7662 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3028⟩,⟨⟨Z557,Z4774,Z557,Z557⟩,⟨(R (R Z1627 u16 16) u24 24),Z5605,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2510 113),Z3333⟩,⟨⟨Z988,(R (R Z5064 u14 14) u78 78),Z988,Z988⟩,⟨(R Z1865 u108 108),(R Z5823 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2708 113),Z3663⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4122 u14 14) u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1323,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1323,Z1323⟩,⟨(R Z2078 u103 103),(R (R Z7258 u44 44) u108 108),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4438 u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u76 Z1458 76),Z5432,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2322 109),Z7708,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3067⟩,⟨⟨(R u80 Z755 80),(R Z4818 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2549 113),Z3424⟩,⟨⟨(R u29 Z1044 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6737,Z1943,Z1943⟩,Z2758,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,(R (R Z5118 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1973,Z6859,Z1973,Z1973⟩,Z2783⟩,⟨⟨(R u65 Z239 65),(R (R Z4153 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R Z5214 u103 103),Z1370,Z1370⟩,⟨Z2153,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z2153,Z2153⟩,Z2979⟩,⟨⟨(R u76 Z489 76),(R Z4630 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1505 29),Z5536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z7771,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4855,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z5730 u103 103),Z1765,Z1765⟩,(R u113 Z2603 113),Z3533⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u24 24),(R (R Z5135 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2032,(R (R Z6994 u44 44) u108 108),Z2032,Z2032⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z298 u78 78),(R (R Z4171 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨Z2203,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),Z2203,Z2203⟩,Z2997⟩,⟨⟨(R u76 Z541 76),(R (R Z4758 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5574,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7825 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R u128 Z3310 128)⟩,⟨⟨Z936,Z4886,Z936,Z936⟩,⟨Z1825,(R Z5794 u103 103),Z1825,Z1825⟩,(R u84 Z2663 84),Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3979 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1260 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2048,Z7120,Z2048,Z2048⟩,(R u128 Z2871 128)⟩,⟨⟨Z347,Z4216,Z347,Z347⟩,⟨(R u76 Z1445 76),(R Z5288 u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2240 u108 108),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3035⟩,⟨⟨(R u76 Z593 76),Z4780,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5622,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2514 113),Z3341⟩,⟨⟨(R u84 Z1024 84),(R (R Z5068 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1870 u108 108),(R Z5835 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2720 113),Z3675⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4131 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,(R (R Z5173 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2082,(R (R Z7275 u44 44) u108 108),Z2082,Z2082⟩,(R Z2942 u125 125)⟩,⟨⟨(R u80 Z390 80),Z4470,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R (R Z7716 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3080⟩,⟨⟨(R Z776 u77 77),Z4824,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1723,Z5659,Z1723,Z1723⟩,(R u113 Z2553 113),Z3460⟩,⟨⟨(R u93 Z1077 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,Z6813,Z1950,Z1950⟩,Z2764,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31840 ok31840)
