import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054703836) (lf 1130537658700693552) (lf 57349)) (node (lf 1035927981531652258) (lf 12080930868) (lf 9076734915458884042774) (lf 1035927981531652258)) (node (lf 1581121) (lf 9297942726354516951070) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8855401025763917086774) (lf 1990887) (lf 1990887))) (node (node (lf 9195012228) (lf 3440927) (lf 1130537662861443182) (lf 9195012228)) (node (lf 131403519221903) (lf 954862087988478004) (lf 8707800052675719594040) (lf 131403519221903)) (node (lf 59928820162573) (lf 117659421818926) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 1117024657037197390) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3457359) (lf 6493929530858903093260) (lf 10134659219)) (node (lf 134702322573461) (lf 1135023665269669972) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 7084360466799689891884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131407344877742) (lf 1130485979237498892) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478020865789331144716) (lf 3383707) (lf 9076590795872761413646) (lf 10478020865789331144716)) (node (lf 136352328261812) (lf 8264952078723155656732) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056403) (lf 1008901980485697582) (lf 2056403) (lf 2056403)) (node (lf 136905641205941) (lf 1130537656821645332) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1335443) (lf 991329) (lf 891820488761327684) (lf 1335443)) (node (lf 26941055082509) (lf 16107462768) (lf 8781442902787499622436) (lf 26941055082509)) (node (lf 1663171) (lf 9297978755151535980574) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1080969471202017344) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3506477) (lf 7674512142180183867400) (lf 42334217805837)) (node (lf 62125695688749) (lf 1135007172595253302) (lf 9076861048134287851600) (lf 62125695688749)) (node (lf 121510062301325) (lf 12214452278) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930637) (lf 9298239994716249522262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670533) (lf 3473755) (lf 9076590794773249785868) (lf 117108525670533)) (node (lf 31339772796967) (lf 1135030264486920288) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 8855301941074556616748) (lf 16443416773) (lf 16443416773)) (node (lf 7584194609) (lf 1044920335097200652) (lf 7584194609) (lf 7584194609))) (node (node (lf 86441664369572064459407374) (lf 864776894858919964) (lf 7674521155976508391444) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 918820091125661724) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 8264961099116549947444) (lf 15101305045) (lf 15101305045)) (node (lf 7986896951) (lf 1130538756467507222) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 1130517868967493702) (lf 13221568645)) (node (lf 97318390243469) (lf 107213927071788) (lf 8707755005684329529380) (lf 97318390243469)) (node (lf 14430036103) (lf 1116979577060179998) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 9298276011418640646208) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154239495) (lf 3522871) (lf 7674638242969750470664) (lf 3154239495)) (node (lf 131954281685164) (lf 1116999922857476160) (lf 131954281685164) (lf 131954281685164)) (node (lf 61028331806735) (lf 117661435084876) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 698139315229851656) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447049751) (lf 3228009) (lf 5534689832924518449166) (lf 47832447049751)) (node (lf 135802505339063) (lf 7895918118056491204636) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650887) (lf 9298113870836938735660) (lf 16577650887) (lf 16577650887)) (node (lf 1085498367919587504) (lf 792718756098211854) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15033958556) (lf 1135014318951071772) (lf 7674674278363839266836) (lf 15033958556)) (node (lf 8389107765) (lf 8265105201110486532124) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1080962874132250676) (lf 6376054863) (lf 6376054863)) (node (lf 8121147509) (lf 1130504672680280102) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 1130534362313244752) (lf 4764917767)) (node (lf 61026184060967) (lf 918829992434565166) (lf 7674674293757002055728) (lf 61026184060967)) (node (lf 1908945) (lf 95669054717996) (lf 1908945) (lf 1908945)) (node (lf 16040911015) (lf 9298167931624653324364) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739465) (lf 3227973) (lf 6051171644292049518604) (lf 1006739465)) (node (lf 29140480991253) (lf 1117004870861127756) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 123159664394326) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1130512367248523272) (lf 1957999) (lf 1957999))) (node (node (lf 3825393673) (lf 3309941) (lf 9076473702282449567758) (lf 3825393673)) (node (lf 3825655861) (lf 6420241642551826022428) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 819750794927980590) (lf 778333) (lf 778333)) (node (lf 68727597867093) (lf 1130537656418992142) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125906229436549) (lf 954849988058832926) (lf 7231862349700968775702) (lf 125906229436549)) (node (lf 4362592311) (lf 123155906297886) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 7896071254737473241142) (lf 876645) (lf 876645)) (node (lf 16712114409) (lf 828759098861748272) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 882806692436803640) (lf 1106053)) (node (lf 1400875) (lf 12886237248) (lf 6789149506826970382372) (lf 1400875)) (node (lf 12953575601) (lf 7896017198347805163550) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 9298167919530025418806) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3178789) (lf 6493884492663606050824) (lf 9597722763)) (node (lf 105015105872015) (lf 1080962877555081268) (lf 9076861034940148318264) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 138550143057966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 8855401042256591503444) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3391829) (lf 6125057699778824273932) (lf 14161207443)) (node (lf 101716973625493) (lf 1117010363385823299) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045637) (lf 7896017206044386557996) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946257) (lf 1130494775330652172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663780156267462668) (lf 3244417) (lf 8560117990604973473806) (lf 85837127663780156267462668)) (node (lf 499739) (lf 7527091322972686172188) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 8265096203806836424750) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664330421) (lf 828747553654112278) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 794689) (lf 1130517868833275972) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 16912769148) (lf 7305739405685070168100) (lf 90671650296583557193433100)) (node (lf 11953868503918561476612) (lf 8855301933377975222302) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778560549) (lf 8265096213702441074752) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3457327) (lf 6493929528659879837704) (lf 95118293049477)) (node (lf 7583703085) (lf 107215269249088) (lf 9076897092324469669996) (lf 7583703085)) (node (lf 130305886822541) (lf 136351656640566) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 9298276037806919712880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848892909928580) (lf 3375457) (lf 8560117989505461846028) (lf 954848892909928580)) (node (lf 65424633258023) (lf 1135039055815114819) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 7896125292435443646508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 1071941932861472780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819095695) (lf 954852741669879836) (lf 7305649324896429572116) (lf 12819095695)) (node (lf 1466523) (lf 9150503880653881835548) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 7822284277342989189172) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538359) (lf 792723704772952100) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 1062958370958917659) (lf 11074183301)) (node (lf 103915460010125) (lf 1008900885470511148) (lf 8707800041680603316260) (lf 103915460010125)) (node (lf 1630405) (lf 8855392005370522796062) (lf 1630405) (lf 1630405)) (node (lf 7986864231) (lf 1080976068271784012) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 3473723) (lf 7674674271766769500168) (lf 25840603750411)) (node (lf 7717953587) (lf 112163272900684) (lf 7717953587) (lf 7717953587)) (node (lf 100949364644900102929465414) (lf 138552156323916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 738675560167014408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145171) (lf 3195245) (lf 7674512145478718750734) (lf 118209782145171)) (node (lf 100617327796375) (lf 95667980976156) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 8855446056262632734764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 882790748645785614) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 417827) (lf 774706001822973982) (lf 9076626827968315326484) (lf 417827)) (node (lf 12953559221) (lf 9150593952646429409308) (lf 12953559221) (lf 12953559221)) (node (lf 6375989279) (lf 8855392017465150701620) (lf 6375989279) (lf 6375989279)) (node (lf 8121147449) (lf 1130512369261789222) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 1130533264412213352) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 954870335063883822) (lf 8560226095687728234544) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 112161729380396) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 963886874261880910) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435940873) (lf 3162439) (lf 8559928838321111941132) (lf 5435940873)) (node (lf 64325255864341) (lf 136352529055822) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 131956428636256) (lf 16174948557) (lf 16174948557)) (node (lf 62129856700463) (lf 1130531058946473992) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 153935386165256) (lf 3342711) (lf 7231862345302922264590) (lf 153935386165256)) (node (lf 4362543157) (lf 8264916049926136627228) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 864786791201767470) (lf 778323) (lf 778323)) (node (lf 64328208916533) (lf 792718756500865044) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1026919682161262724) (lf 1008913529518686238) (lf 7305658333195195957270) (lf 1026919682161262724)) (node (lf 4228309039) (lf 6420241643651337650206) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 7822338321638029361206) (lf 942183) (lf 942183)) (node (lf 1121531563521933496) (lf 1130511270421233712) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1597573) (lf 7986864223) (lf 1044936279022436408) (lf 1597573)) (node (lf 11611234443) (lf 639011) (lf 8560036937906308562980) (lf 11611234443)) (node (lf 12953526449) (lf 9297969747952281223198) (lf 12953526449) (lf 12953526449)) (node (lf 1597603) (lf 7822338327135587500096) (lf 1597603) (lf 1597603))) (node (node (lf 13624270987) (lf 3162407) (lf 9002641686692668473352) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1135006073083625524) (lf 9076861041537218084932) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 116560312827956) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 9298167936022699835476) (lf 16040943819) (lf 16040943819))) (node (node (lf 3557007381) (lf 3359063) (lf 7305649320498383061004) (lf 3557007381)) (node (lf 134702322458773) (lf 1080987066810892384) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 7527091331768779194412) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913457) (lf 882782497342185484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832607389) (lf 13087506460) (lf 9076626824669780443150) (lf 14832607389)) (node (lf 352283) (lf 9150404801462079504412) (lf 352283) (lf 352283)) (node (lf 8389402717) (lf 9150593962542034059310) (lf 8389402717) (lf 8389402717)) (node (lf 9150688575524852891828) (lf 1130517865746268182) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483134469) (lf 8389533793) (lf 1062957274601717828) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 810742501865848876) (lf 9076626836764408348708) (lf 90673421238059478307602444)) (node (lf 13758931077) (lf 7896125284738862252062) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 8265105220901695832128) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3309875) (lf 8707538817509052563464) (lf 774704907278172292)) (node (lf 132503030849709) (lf 1008911880586788928) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 116561118134336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630434348) (lf 137999849668635) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 954862087519248516) (lf 3490145) (lf 7674728317161321299980) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 1135043458626453624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 954857684640317484) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 1107970729880502284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12953313437) (lf 1008892084880957468) (lf 7674593213570546450452) (lf 12953313437)) (node (lf 2056347) (lf 1008892084881047580) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 9150449850652492824628) (lf 14832738461) (lf 14832738461)) (node (lf 135805189939383) (lf 1130512369127571492) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1130534361642156102) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 1116987276527599660) (lf 8707908128071660404772) (lf 8707655931444491223180)) (node (lf 15638077639) (lf 8855401012569777553438) (lf 15638077639) (lf 15638077639)) (node (lf 7986798631) (lf 8265096220299510841420) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3408193) (lf 9076626821371245559816) (lf 96217938911371)) (node (lf 16308936883) (lf 963882476215304259) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 16107044942) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 1130500272620437512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819742003734659206) (lf 3285391) (lf 6124994650483552600078) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 112160655638556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843415) (lf 9298239971626505338924) (lf 1843415) (lf 1843415)) (node (lf 16443662547) (lf 936833944174329870) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 810734798842003486) (lf 9002947938064399990804) (lf 1466531)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340830) (lf 9150548929844295155764) (lf 123160269340830) (lf 123160269340830)) (node (lf 66528306077753) (lf 1130531060959739942) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 1108013062084804712) (lf 13355835527)) (node (lf 97318524510375) (lf 1135002774548742190) (lf 9076861030542101807152) (lf 97318524510375)) (node (lf 1053954476615417994) (lf 123156845821996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282196226605860044900) (lf 1135023662652096590) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5436219405) (lf 3342663) (lf 6493920523659648335884) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 1008922875703066708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 138554572243056) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 1130534357481406472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253979) (lf 3375485) (lf 8707601871202370748430) (lf 253979)) (node (lf 106115288719541) (lf 7084333436405832597532) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 9150449847353957941294) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 882790749048438804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10847144907794593103878) (lf 1116979577060089886) (lf 9076590800270807924758) (lf 10847144907794593103878)) (node (lf 516143) (lf 8855211861385427648542) (lf 516143) (lf 516143)) (node (lf 942147) (lf 1008906378532208694) (lf 942147) (lf 942147)) (node (lf 2072701) (lf 1130517867491098672) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 1024113) (lf 1130534360702631992) (lf 1597575)) (node (lf 8633859947400709554314) (lf 15033720928) (lf 7305703376888051138596) (lf 8633859947400709554314)) (node (lf 614467) (lf 7896026205547059920926) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9298077853035035983936) (lf 7852597349) (lf 7852597349))) (node (node (lf 3020005387) (lf 3326247) (lf 6493893499862860808200) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 918834390481076278) (lf 8707908152260916215888) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 136351522422836) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 8855446079352376918102) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3539287) (lf 9076536751577721241612) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1117015860944044099) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416787) (lf 864785691690139692) (lf 16443416787) (lf 16443416787)) (node (lf 7584194665) (lf 891797947766325260) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551816850382935736334) (lf 810733699330375708) (lf 9076734911060837531662) (lf 10551816850382935736334)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 9298276001523035996206) (lf 6241820701) (lf 6241820701)) (node (lf 8121147479) (lf 1071941933532561430) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630814725) (lf 8121098305) (lf 1098986069003108379) (lf 4630814725)) (node (lf 95119232770189) (lf 918828892922937388) (lf 8707745998485074772004) (lf 95119232770189)) (node (lf 12027736550504854511682) (lf 9298077834343338311710) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 9150593972437638709312) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3424565) (lf 7674584199774221926408) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 1080969471201927232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535523139655) (lf 136352327729216) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 698134917183275016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838659603) (lf 3309923) (lf 9002947933666353479692) (lf 5838659603)) (node (lf 101717107957911) (lf 6641539521041959993372) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134471) (lf 1116987273641574444) (lf 14430134471) (lf 14430134471)) (node (lf 132507191877809) (lf 1130485979371716622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12886196380) (lf 1116978477548462108) (lf 8560081965106489327636) (lf 12886196380)) (node (lf 4362575917) (lf 8265096193911231774748) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8265060178308352278580) (lf 6510338135) (lf 6510338135)) (node (lf 9150697582724241866934) (lf 1062939682415673380) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1130531063778312272) (lf 1543626759)) (node (lf 1433647) (lf 1135001672419401772) (lf 6789194543922755797030) (lf 1433647)) (node (lf 1712325) (lf 9298167906335885885470) (lf 1712325) (lf 1712325)) (node (lf 15638257863) (lf 8855401037858544992332) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 3522881) (lf 9076842994153359736840) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 1080976071694614604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223439) (lf 123159530176596) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 882790748243132424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870386419851398) (lf 3482023) (lf 7305586271203111387150) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950549) (lf 8264952088618760306734) (lf 16711950549) (lf 16711950549)) (node (lf 9224480056519836713138) (lf 1062934733740933134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348923200854310916) (lf 918823944785068062) (lf 9076843000750429503508) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 112160789856286) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 9298239976024551850036) (lf 1843423) (lf 1843423)) (node (lf 136905775554745) (lf 1130534359494672422) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 1130537662727225452) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 864790088998453300) (lf 9076680890955053170744) (lf 97318524477583)) (node (lf 59928551710789) (lf 100067235512366) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621361844068098148) (lf 1135024762163740750) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1225023082331226124) (lf 3490125) (lf 8707529812508821061644) (lf 1225023082331226124)) (node (lf 101716973740181) (lf 1080980471888609364) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 7527055302971760164908) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 1130538755527983112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302683) (lf 3473789) (lf 6789149494732342476814) (lf 1302683)) (node (lf 105565532897460) (lf 6715425576528734748700) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 7896125293534955274286) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 1130517865612050452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127005875364007) (lf 11544059948) (lf 8707691947592964833302) (lf 127005875364007)) (node (lf 12953575583) (lf 7527055295275178770462) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 8265096208204882935862) (lf 1990885) (lf 1990885)) (node (lf 68727329366077) (lf 1130533260654116912) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703804) (lf 1107982275759226928) (lf 286725)) (node (lf 1035923583015338118) (lf 13087703092) (lf 9076843001849941131286) (lf 1035923583015338118)) (node (lf 4362543153) (lf 7084360459103108497438) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 9150548930943806783542) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3473695) (lf 1130538762373087342) (lf 1138699)) (node (lf 96218744414351) (lf 954862082686738484) (lf 8781587028970692018232) (lf 96218744414351)) (node (lf 59929625468997) (lf 123156980039726) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145189) (lf 1135039055815114830) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3539279) (lf 7674521151578461880332) (lf 12013707411)) (node (lf 103916265447589) (lf 1135023662652096579) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 7527082324569524437036) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 738675560435449868) (lf 1974385) (lf 1974385))) (node (node (lf 10478164980977407000588) (lf 3408255) (lf 7231952417295469838350) (lf 10478164980977407000588)) (node (lf 516157) (lf 8855247889082935050268) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1080959575597367342) (lf 1728667) (lf 1728667)) (node (lf 136905641074869) (lf 1130538756333289492) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1597587) (lf 991297) (lf 1130512371275055172) (lf 1597587)) (node (lf 59926672416805) (lf 16107724912) (lf 9002803831672416895012) (lf 59926672416805)) (node (lf 1728707) (lf 7527136360068471586846) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1116998268757852224) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049483) (lf 3522861) (lf 8707529810309797806088) (lf 95118293049483)) (node (lf 4362477615) (lf 918839882200670272) (lf 9076861061328427384936) (lf 4362477615)) (node (lf 130306155323533) (lf 117659958689846) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 9150666047623862812768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 3490139) (lf 7231952416195958210572) (lf 117110136348821)) (node (lf 31339772698647) (lf 1117024659922944112) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295802005) (lf 9150449846254446313516) (lf 14295802005) (lf 14295802005)) (node (lf 62129722499121) (lf 1130531059214909452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546511) (lf 878307490923020316) (lf 8707538824106122330132) (lf 10671546511)) (node (lf 1564827) (lf 7822338307344378200092) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 9150404814656219037748) (lf 15101305037) (lf 15101305037)) (node (lf 7986798679) (lf 747687708499165220) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1044943972181000219) (lf 10000375941)) (node (lf 130304007577765) (lf 954857689941966892) (lf 9002902910864219226148) (lf 130304007577765)) (node (lf 15503777927) (lf 1134993975838097438) (lf 15503777927) (lf 15503777927)) (node (lf 7986815079) (lf 954875276826361932) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154370575) (lf 3277113) (lf 9002803816279254106120) (lf 3154370575)) (node (lf 1466419) (lf 1135012667535679552) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 123158993305676) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823949) (lf 1130484879457419272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84023517546408279781031942) (lf 3260777) (lf 6051198666989325418510) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 8264852999531353325596) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 8265105209906579554348) (lf 14430036119) (lf 14430036119)) (node (lf 8892402629997261095088) (lf 828747553117241358) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 10940039198) (lf 8560117993903508357140) (lf 303139)) (node (lf 4094009373) (lf 8855401011470265925660) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1116991671688085556) (lf 778327) (lf 778327)) (node (lf 66528440393833) (lf 882796796832153638) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 1130537660848177232) (lf 4765048839)) (node (lf 61026184060943) (lf 918841538044854318) (lf 8707691961886615994416) (lf 61026184060943)) (node (lf 1712265) (lf 98967589650476) (lf 1712265) (lf 1712265)) (node (lf 16577781959) (lf 9150666036628746534988) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288457229) (lf 3260741) (lf 6493893502061884063756) (lf 3288457229)) (node (lf 64324987412517) (lf 1135019269370642508) (lf 64324987412517) (lf 64324987412517)) (node (lf 7584096337) (lf 131955757547606) (lf 7584096337) (lf 7584096337)) (node (lf 62129856929839) (lf 936833943771676680) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825377289) (lf 3162487) (lf 6125057700878335901710) (lf 3825377289)) (node (lf 66524279136309) (lf 6715389547731715719196) (lf 66524279136309) (lf 66524279136309)) (node (lf 761939) (lf 8264961095818015064110) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 1130538755930636302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810742502000967812) (lf 954870333990141982) (lf 7305649325995941199894) (lf 810742502000967812)) (node (lf 4362592303) (lf 131951999451166) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 8855301946572114755638) (lf 942181) (lf 942181)) (node (lf 136905641238713) (lf 1130504673351368752) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1138821) (lf 974959) (lf 1130511270958104632) (lf 1138821)) (node (lf 3154485291) (lf 13690830883) (lf 7231871364596804927524) (lf 3154485291)) (node (lf 106115557171377) (lf 8264952079822667284510) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 9150666024534118629430) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3195173) (lf 6789032397843495747592) (lf 11476770955)) (node (lf 131403384938639) (lf 1080962874132160564) (lf 9076870042139403075640) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 105565196386356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 9150548947436481200212) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 6493992581253686394892) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1117010368419266646) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 8264952087519248678956) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946225) (lf 792718755963994124) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537312397) (lf 734173611149213724) (lf 8707691943194918322190) (lf 10537312397)) (node (lf 516147) (lf 7822239228152575868956) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 8265105211006091182126) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618513108) (lf 882790749182656534) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1409359877) (lf 8389599345) (lf 1044942872669356059) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 16913031292) (lf 7674674287159932289060) (lf 90673421184014633310388236)) (node (lf 11953940561512599404548) (lf 9150449838557864919070) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 8855392024062220468288) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3506479) (lf 6789077433839769534472) (lf 112710479093893)) (node (lf 7583834161) (lf 954868679756505152) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629901) (lf 138550679928886) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824881924623630630988) (lf 137997836312584) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087519248530) (lf 3408225) (lf 8707691942095406694412) (lf 954862087519248530)) (node (lf 65424633159703) (lf 1135039060579942512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8265060173910305767468) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 1130534357749841932) (lf 7583965233) (lf 7583965233))) (node (node (lf 14966579343) (lf 954848888547205148) (lf 7674584206371291693076) (lf 14966579343)) (node (lf 2056371) (lf 9298077833243826683932) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 7896071253637961613364) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440055) (lf 1130500274499485732) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1062958374113345606) (lf 13221666949)) (node (lf 130303739076749) (lf 1008900880973979692) (lf 8781587017975575740452) (lf 130303739076749)) (node (lf 15637995717) (lf 9150539910550412492830) (lf 15637995717) (lf 15637995717)) (node (lf 7449927751) (lf 1117004865827618892) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750407) (lf 3506491) (lf 8560117987306438590472) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 954875282128011340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 14227767374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 747682759421771784) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985488007) (lf 3244397) (lf 8559955861018387841038) (lf 100615985488007)) (node (lf 135801968418983) (lf 98966515908636) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255893) (lf 9150593961442522431532) (lf 15101255893) (lf 15101255893)) (node (lf 1990771) (lf 1130511268139532302) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 878296495940796446) (lf 7674737328758622568468) (lf 1351843)) (node (lf 12953559213) (lf 9150666010240467468316) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 9150539922645040398388) (lf 778271) (lf 778271)) (node (lf 66528440295481) (lf 936839992360697894) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 1071984265065775208) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 1008901984982138926) (lf 8781587024572645507120) (lf 91277957943850287122169894)) (node (lf 7181295691) (lf 11543363628) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 1008922871206674510) (lf 1908841) (lf 1908841))) (node (node (lf 5436219407) (lf 3211591) (lf 5534689831825006821388) (lf 5436219407)) (node (lf 64324987297813) (lf 138546787237955) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 136354475212896) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960527) (lf 1062934733338279944) (lf 7449960527) (lf 7449960527))) (node (node (lf 153935386148872) (lf 3449251) (lf 7305649321597894688782) (lf 153935386148872)) (node (lf 8120639541) (lf 8855211860285916020764) (lf 8120639541) (lf 8120639541)) (node (lf 778315) (lf 7822284274044454305838) (lf 778315) (lf 778315)) (node (lf 112434676557187077582389332) (lf 1130500273425743892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8412526040113556504708) (lf 1080953531370700830) (lf 9076545764274534137878) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 7896125297933001785398) (lf 843843) (lf 843843)) (node (lf 2072827) (lf 891809493645049904) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138823) (lf 7986864191) (lf 1130531062167699512) (lf 1138823)) (node (lf 15772000427) (lf 1597518) (lf 9076545771971115532324) (lf 15772000427)) (node (lf 869299194305118384) (lf 7084369466302363254814) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3211559) (lf 9076428662987640897544) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 1135006070465912884) (lf 8560226107782356140102) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 117659824472116) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 9150666041026793046100) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704491029) (lf 3408215) (lf 7674584201973245181964) (lf 5704491029)) (node (lf 6936804533563976614036) (lf 1080987063388209219) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 7896026213243641315372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211025) (lf 882790748511567884) (lf 7584211025) (lf 7584211025))) (node (node (lf 121506572181645) (lf 774708756574732316) (lf 8560181040999756775438) (lf 121506572181645)) (node (lf 11584834534455200006170) (lf 7527136358968959959068) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 9298167915131978907694) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040562678857908) (lf 1044920335768289302) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630618117) (lf 8389533761) (lf 1130533261996294212) (lf 4630618117)) (node (lf 97318390292645) (lf 878300894926897196) (lf 7305793448880598712356) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 8265060166213724373022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8855401031261475225664) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3326259) (lf 9076473698983914684424) (lf 918820095354028164)) (node (lf 132504104607919) (lf 1008911876090257472) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 117660629778496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623227781164) (lf 138001057775643) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1237015) (lf 3514795) (lf 8560226075896518934540) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 86871887822876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672326) (lf 963864884029276204) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107185) (lf 1130538755796418572) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15100797085) (lf 1080953531236483100) (lf 6789194534027151147028) (lf 15100797085)) (node (lf 9224227824150015983770) (lf 1080949679992717340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 9298023803242437673012) (lf 16980353181) (lf 16980353181)) (node (lf 1117028513516142806) (lf 936838887815544859) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1130537660177088582) (lf 1543577607)) (node (lf 8707709976289488486540) (lf 1116987273641484332) (lf 8781695104366632828964) (lf 8707709976289488486540)) (node (lf 1908935) (lf 9150548917749667250206) (lf 1908935) (lf 1908935)) (node (lf 6912794663) (lf 9150539935839179931724) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3440961) (lf 8560172030501967134728) (lf 96217938911367)) (node (lf 12282388627) (lf 1008918477656555596) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 16643981390) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 828747552714588168) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963857191810515078) (lf 3309935) (lf 6493929531958414721038) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 10469621788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950551) (lf 9298276000423524368428) (lf 16711950551) (lf 16711950551)) (node (lf 16443662515) (lf 1130517865209397262) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 819744752982736926) (lf 9076734914359372414996) (lf 1351717)) (node (lf 12685058205) (lf 98966650126366) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 9150593965840568942644) (lf 1843297) (lf 1843297)) (node (lf 8121032761) (lf 1062940781927301158) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 1130538761970434152) (lf 11208417415)) (node (lf 97318524510351) (lf 1135002771931029550) (lf 7305793459875714990136) (lf 97318524510351)) (node (lf 1679437) (lf 131952938975276) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800420) (lf 1008923970718318670) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5436219401) (lf 3375437) (lf 6789068428839538032652) (lf 5436219401)) (node (lf 93091568025196665124454420) (lf 1008922871206674499) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7718215763) (lf 138555109113976) (lf 7718215763) (lf 7718215763)) (node (lf 132507192090799) (lf 1098963530357309448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221203) (lf 3391869) (lf 8781388847497343172622) (lf 221203)) (node (lf 136901614297269) (lf 7527055294175667142684) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 9298023799943902789678) (lf 1810643) (lf 1810643)) (node (lf 136905641320661) (lf 1130511268542185492) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10847144912192639614982) (lf 1116999920575774750) (lf 7231952421693516349462) (lf 10847144912192639614982)) (node (lf 516127) (lf 9150359766565317345310) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 1080963973643878454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389566573) (lf 1044931880975925296) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1204363) (lf 1024097) (lf 1130537659237564472) (lf 1204363)) (node (lf 1417261) (lf 15033172035) (lf 7674638258362913259556) (lf 1417261)) (node (lf 680003) (lf 8264961087021922041886) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 954868679756595264) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020136461) (lf 3375405) (lf 6789041405042750504968) (lf 3020136461)) (node (lf 1450033) (lf 954863187500105782) (lf 8781695128555888640080) (lf 1450033)) (node (lf 130306155323589) (lf 138550545711156) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 9150593984532266614870) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626131) (lf 3359067) (lf 6789194529629104635916) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 1117015865977405536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 7822284272944942678060) (lf 14295916693) (lf 14295916693)) (node (lf 62129722695761) (lf 1130512367516958732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960965571011592206) (lf 878300893853155356) (lf 8781695092272004923406) (lf 10551960965571011592206)) (node (lf 1548443) (lf 8855301932278463594524) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 7084369478396991160372) (lf 8389369933) (lf 8389369933)) (node (lf 8121147447) (lf 1130534358420930582) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9463472261) (lf 8120967233) (lf 1130537660042870852) (lf 9463472261)) (node (lf 130303739125925) (lf 918828887084392492) (lf 8781532974780047196196) (lf 130303739125925)) (node (lf 12027736546106338197510) (lf 963857187447881758) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547813) (lf 9298167925027583557696) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 3359031) (lf 6789149491433807593480) (lf 918828892453707908)) (node (lf 131953275027628) (lf 1080971125838446656) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232238784583) (lf 138551351017536) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104127639757) (lf 1130480481410842632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691241495) (lf 3342691) (lf 9076734909961325903884) (lf 3691241495)) (node (lf 135802102669491) (lf 6715326497336932417564) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134423) (lf 8265096202707324796972) (lf 14430134423) (lf 14430134423)) (node (lf 132507057856689) (lf 738675560569667598) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15033680028) (lf 1116999920441557020) (lf 9002803822876323872788) (lf 15033680028)) (node (lf 4362575901) (lf 8855392004271011168284) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 9150503893848021368884) (lf 6510338127) (lf 6510338127)) (node (lf 1117028512710705334) (lf 1130533259848810532) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 2617368583) (lf 3391755) (lf 1062963871671484496) (lf 2617368583)) (node (lf 26941189349415) (lf 1135014320024813612) (lf 9076626837863919976486) (lf 26941189349415)) (node (lf 1908933) (lf 9150666011339979096094) (lf 1908933) (lf 1908933)) (node (lf 15638257831) (lf 9150548943038434689100) (lf 15638257831) (lf 15638257831))) (node (node (lf 95668115988618) (lf 3547567) (lf 9076861008551869251592) (lf 95668115988618)) (node (lf 1482805) (lf 1080976068271767619) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 131955623329876) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1130511267736879112) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7896026205551422750854) (lf 3178869) (lf 7674521152677973508110) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 131951865233436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 8855247898978539700270) (lf 2040021) (lf 2040021)) (node (lf 2007157) (lf 1130533258372415502) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927598900822020) (lf 918821190502998046) (lf 9076861015148939018260) (lf 10773348927598900822020)) (node (lf 16980091037) (lf 10603839518) (lf 16980091037) (lf 16980091037)) (node (lf 1843421) (lf 9298276004821570879540) (lf 1843421) (lf 1843421)) (node (lf 16712130793) (lf 1130537658029604902) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1122313) (lf 3522845) (lf 1108015258624950299) (lf 1122313)) (node (lf 131403519221927) (lf 918833290969448500) (lf 7674737348549831868472) (lf 131403519221927)) (node (lf 42336231399437) (lf 105564793733166) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 1080987063388209230) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1225023082331226120) (lf 3539277) (lf 8781316788803793485836) (lf 1225023082331226120)) (node (lf 134702591025331) (lf 1117009266760155220) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 7822203208151649861676) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 698136016963354636) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 3506557) (lf 9076545759876487626766) (lf 1269907)) (node (lf 1116998273120780468) (lf 7084360458003596869660) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 8265060175009817395246) (lf 2056415) (lf 2056415)) (node (lf 139104933028069) (lf 1044920335634071572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 127005338427527) (lf 13087637548) (lf 8781478923887937257494) (lf 127005338427527)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 8855392018564662329398) (lf 1876163) (lf 1876163)) (node (lf 14020088509751603462204) (lf 1071953478740197424) (lf 14020088509751603462204) (lf 14020088509751603462204)))))) (node (node (node (node (node (lf 548871) (lf 1139548161054572732) (lf 1130538758212337712) (lf 548871)) (node (lf 1035927981061849222) (lf 12215148598) (lf 9076861016248450646038) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 7527082316872943042590) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 8855446061760190873654) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3490079) (lf 1130538762775740532) (lf 1006739467)) (node (lf 131403384971431) (lf 1008905283517022260) (lf 9076734934150581715000) (lf 131403384971431)) (node (lf 59928551661581) (lf 131953073193006) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 1135043453861691470) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161191059) (lf 3244369) (lf 8707538819708075819020) (lf 14161191059)) (node (lf 103916265447573) (lf 1080981565829988419) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 810742496161595436) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946281) (lf 1130493675819008012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606868) (lf 3473791) (lf 7305739393590442262542) (lf 10478164998020038606868)) (node (lf 499763) (lf 9150395794262824747036) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 1116988373153202222) (lf 2056395) (lf 2056395)) (node (lf 139104664461525) (lf 1130494776001740822) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 925793) (lf 936856480001851419) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 16644333688) (lf 9076590807967389319204) (lf 59926672416781)) (node (lf 1613893) (lf 864777995108745246) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1135012667535769664) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3359023) (lf 9002677715489687502856) (lf 112710479093899)) (node (lf 7583703087) (lf 918841539252813888) (lf 9076897090125446414440) (lf 7583703087)) (node (lf 130306960629957) (lf 123157516910646) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 9298240000213807661152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 3539291) (lf 7305739392490930634764) (lf 117110136283269)) (node (lf 65424767508519) (lf 1117024657037197379) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416725) (lf 9298023798844391161900) (lf 16443416725) (lf 16443416725)) (node (lf 7584161873) (lf 1062934733606715404) (lf 7584161873) (lf 7584161873))) (node (node (lf 12819095703) (lf 918841536836894748) (lf 6493992585651732906004) (lf 12819095703)) (node (lf 2056383) (lf 7896125283639350624284) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 7527136372163099492404) (lf 16980386013) (lf 16980386013)) (node (lf 7986667575) (lf 1130494776941264932) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 1044943975603830854) (lf 11074117765)) (node (lf 103915728511117) (lf 954857684640227372) (lf 9076689887159191650340) (lf 103915728511117)) (node (lf 1035945575395639430) (lf 7896161313535881281566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 963882476215320652) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301854223) (lf 3359035) (lf 7231952413996934955016) (lf 5301854223)) (node (lf 3691421747) (lf 1135014321366990912) (lf 3691421747) (lf 3691421747)) (node (lf 61029271330887) (lf 131955086458956) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057823917) (lf 698140414741495816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 3309929) (lf 6493920524759159963662) (lf 100615985488019)) (node (lf 135802102669479) (lf 9150296715071022415900) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 8855401020266358947884) (lf 16577650839) (lf 16577650839)) (node (lf 1085498367919390896) (lf 1130504671069667342) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 319523) (lf 13087522846) (lf 8707691946493453205524) (lf 319523)) (node (lf 8389107757) (lf 9150548916650155622428) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1135006070466002996) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393785) (lf 1130511269750145062) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 1130538760359821392) (lf 9597689991)) (node (lf 25841409253391) (lf 107214061289518) (lf 8781478938181588418608) (lf 25841409253391)) (node (lf 1908873) (lf 100067101294636) (lf 1908873) (lf 1908873)) (node (lf 16577781927) (lf 9298239989218691383372) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940877) (lf 3293509) (lf 6789041407241773760524) (lf 5435940877)) (node (lf 31339638464533) (lf 117653516173379) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078771788) (lf 136353804124246) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584211023) (lf 1130517864806744072) (lf 7584211023) (lf 7584211023))) (node (node (lf 153933104447496) (lf 3252619) (lf 6493992582353198022670) (lf 153933104447496)) (node (lf 4362543159) (lf 7527046286976412385308) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 8855256906177794457646) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 747682760227078164) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026919682631049378) (lf 1008895937332641822) (lf 7674584207470803320854) (lf 1026919682631049378)) (node (lf 4362592287) (lf 136350046027806) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 9150449851752004452406) (lf 827459) (lf 827459)) (node (lf 16712114361) (lf 882802288551657499) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1204357) (lf 974911) (lf 1130512370469748792) (lf 1204357)) (node (lf 3020251147) (lf 13691543628) (lf 7305658340891777351716) (lf 3020251147)) (node (lf 12953559225) (lf 8855247890182446678046) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 9298239977124063477814) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3309861) (lf 7674476113383164837896) (lf 13624254603)) (node (lf 131404458745999) (lf 1080971125033140276) (lf 8560181070686570725444) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 112162266251316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 8855446078252865290324) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3473749) (lf 6789140486433576091660) (lf 1220629)) (node (lf 134702591025301) (lf 1135024764781297750) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 8855247897879028072492) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 1130500272888872972) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684861589) (lf 711654507528044572) (lf 8781478919489890746382) (lf 12684861589)) (node (lf 516139) (lf 7896026204447548293148) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 9150548926545760272430) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513076) (lf 1130511268676403222) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2483101701) (lf 8389599329) (lf 1130531062973005892) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 783720904101576748) (lf 8560118002699601379364) (lf 90673421238059478307651596)) (node (lf 11953940565910645915652) (lf 918821190637289502) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 9150539929242110165056) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3522863) (lf 7305586267904576503816) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 954870336271843392) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630956) (lf 137998641618964) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087049461892) (lf 3440993) (lf 9002839847275296391180) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 1135043456478969976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 9150503889449974857772) (lf 65426781003847) (lf 65426781003847)) (node (lf 111225344864161882050265136) (lf 1098963530625744908) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 105014031999119) (lf 963856087936163868) (lf 8560027921910960783380) (lf 105014031999119)) (node (lf 1400987) (lf 954848888547295260) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 8265006135112823734324) (lf 14832803997) (lf 14832803997)) (node (lf 136905775308983) (lf 882795697320525860) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 1130533262130511942) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1080958479508570156) (lf 9002947946860493013028) (lf 6936768500368374268044)) (node (lf 13356277897) (lf 9298113863140357341214) (lf 13356277897) (lf 13356277897)) (node (lf 7449927719) (lf 1135019264605536332) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3350935) (lf 8707691939896383438856) (lf 43433863667727)) (node (lf 12282405043) (lf 954875276826345539) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 14362001486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 1130494775062216712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532423) (lf 3309933) (lf 9002677718788222386190) (lf 118208171532423)) (node (lf 105015642742935) (lf 100066027552796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761493) (lf 9298167914032467279916) (lf 1761493) (lf 1761493)) (node (lf 7986913395) (lf 891797947900542990) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 783715955963707422) (lf 8560226080294565445652) (lf 1368227)) (node (lf 12953559197) (lf 9298275991627431346204) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 8265105214304626065460) (lf 15101321375) (lf 15101321375)) (node (lf 8121131113) (lf 1130517866820010022) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 1130534363923857512) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1080959579020197934) (lf 9002947953457562779696) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 116559775957036) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 1080980466318344270) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288440841) (lf 3227975) (lf 6051198665889813790732) (lf 3288440841)) (node (lf 93089501971846011145191444) (lf 138551552344142) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 138553498501216) (lf 16175079633) (lf 16175079633)) (node (lf 7449927759) (lf 1130533257969762312) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 3187075) (lf 7674584203072756809742) (lf 1269787)) (node (lf 8120705081) (lf 9150359765465805717532) (lf 8120705081) (lf 8120705081)) (node (lf 680011) (lf 8265006131814288850990) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389300) (lf 1130504671472320532) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1368103) (lf 1080950779504255006) (lf 6789194535126662774806) (lf 1368103)) (node (lf 516151) (lf 7895981169550786134046) (lf 516151) (lf 516151)) (node (lf 942187) (lf 8265060179407863906358) (lf 942187) (lf 942187)) (node (lf 2056435) (lf 1130512369932877872) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 1720439936224313406) (lf 1130533261190987832) (lf 1204359)) (node (lf 11745452171) (lf 14228676692) (lf 6789194542823244169252) (lf 11745452171)) (node (lf 565315) (lf 7527091324072197799966) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8265060184905422045248) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 5534662808028219293704) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1135014320561684532) (lf 8781695123058330501190) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 123157382692916) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9298239993616737894484) (lf 15772246187) (lf 15772246187))) (node (node (lf 3556941829) (lf 3424599) (lf 8560027917512914272268) (lf 3556941829)) (node (lf 9002857885867424759972) (lf 1080987068958376032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 8264961094718503436332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584210993) (lf 1130511268005314572) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414155484147122316) (lf 878296495806578716) (lf 8560226076996030562318) (lf 8117414155484147122316)) (node (lf 1564861) (lf 864776895597117468) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 9150666020136072118318) (lf 6241820749) (lf 6241820749)) (node (lf 2023543) (lf 1130531059885998102) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 8389402689) (lf 1071964473856475204) (lf 2483200005)) (node (lf 97318390292621) (lf 819749701120606252) (lf 7674728330355460833316) (lf 97318390292621)) (node (lf 1630279) (lf 8855355976573503766558) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 9150548936441364922432) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 3375413) (lf 6493992579054663139336) (lf 918828891447050372)) (node (lf 132504104607917) (lf 1008913531800387648) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 123158187999296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 138002668584987) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080563219) (lf 3162467) (lf 8707800028486463782924) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 6346391615862070296604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 1008900880974069804) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507192074449) (lf 698139315632504846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15101075615) (lf 1080971123422527516) (lf 7231916391796985692180) (lf 15101075615)) (node (lf 1548349) (lf 1116978477548552220) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 7822338320538517733428) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1117028513516142774) (lf 936838892849070116) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1130538759688732742) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 1116999921515298860) (lf 9003056033251550101540) (lf 8707709974640019669132)) (node (lf 1630345) (lf 8855446048566051340318) (lf 1630345) (lf 1630345)) (node (lf 16040927463) (lf 9298113888429124780108) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3473729) (lf 8560181037701221892104) (lf 783713206178758790)) (node (lf 16308953267) (lf 1008918473160097859) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 16912449614) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 1130504670667014152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386419851410) (lf 3342703) (lf 6789077437138304417806) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 116558702215196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040023) (lf 7084360467899201519662) (lf 2040023) (lf 2040023)) (node (lf 16577880275) (lf 1044920335231418382) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078338053) (lf 819741998096760862) (lf 8781695095570539806740) (lf 29140078338053)) (node (lf 16980091061) (lf 100066161770526) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 9298167918430513791028) (lf 6510321745) (lf 6510321745)) (node (lf 136905775554793) (lf 1130533259983028262) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 1071986464089030764) (lf 13355901063)) (node (lf 131403519221931) (lf 1135014320159031342) (lf 7674728341350577111096) (lf 131403519221931)) (node (lf 44535388921925) (lf 136350985551916) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361843598311524) (lf 1080981565829988430) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1225005487863463944) (lf 3391821) (lf 7674512144379207122956) (lf 1225005487863463944)) (node (lf 93091568025198314593222676) (lf 1008922877850550356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704933395) (lf 6641611587432091074604) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 1130537656016338952) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 3416479) (lf 9076536752677232869390) (lf 221195)) (node (lf 136902151184567) (lf 8264925057125391384604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 918829986730311726) (lf 1810635) (lf 1810635)) (node (lf 136905641320629) (lf 891797948303196180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88859811120685952352403462) (lf 1134996726899245086) (lf 7305739397988488773654) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 9297933719155262193694) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1116992771199713334) (lf 1892581) (lf 1892581)) (node (lf 8389566525) (lf 1130531061630828592) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1335435) (lf 1024065) (lf 1130538758749208632) (lf 1335435)) (node (lf 26941055131685) (lf 15033983072) (lf 8560081973902582349860) (lf 26941055131685)) (node (lf 1614019) (lf 8855256897381701435422) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 963875879145553984) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167620109) (lf 3391789) (lf 7674485120582419595272) (lf 5167620109)) (node (lf 35737416622125) (lf 1008906383028650038) (lf 9076843033735778336848) (lf 35737416622125)) (node (lf 114912724033677) (lf 105565330604086) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 9298167937122211463254) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136283283) (lf 3391835) (lf 7674638245168773726220) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 1135030262339436640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 7896071249239915102252) (lf 16443482325) (lf 16443482325)) (node (lf 62129722695729) (lf 936833944040112140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399830) (lf 819744752848519196) (lf 9076861011850404134926) (lf 10551960982613777399830)) (node (lf 2056381) (lf 9150449837458353291292) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 7527091336166825705524) (lf 6241755165) (lf 6241755165)) (node (lf 66528440148023) (lf 1098963531296833558) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 10000343173) (lf 7584096321) (lf 1130538759554515012) (lf 10000343173)) (node (lf 130303739125901) (lf 918841537910636588) (lf 7674737337554715590692) (lf 130303739125901)) (node (lf 12027736550504384708614) (lf 1008893184392675358) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 9150666030031676768320) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3408183) (lf 7305658325498614562824) (lf 1171471)) (node (lf 1080969475564880044) (lf 1116998271643877440) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028331806791) (lf 13690847308) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 698136016694919176) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838725143) (lf 3178857) (lf 9076842996352382992396) (lf 5838725143)) (node (lf 105015777091751) (lf 7526983236581629083676) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 8855392013067104190508) (lf 14967038151) (lf 14967038151)) (node (lf 132507057660081) (lf 1130493675953225742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 123158188507292) (lf 1134996726765027356) (lf 7231952420594004721684) (lf 123158188507292)) (node (lf 4094074925) (lf 9150539909450900865052) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 963869282075787316) (lf 794719) (lf 794719)) (node (lf 1112522164304265398) (lf 792724804284579878) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 1130533262801600592) (lf 4764852231)) (node (lf 26941189349391) (lf 810743601377476654) (lf 9076861025044543668262) (lf 26941189349391)) (node (lf 1613961) (lf 9298239963929923944478) (lf 1613961) (lf 1613961)) (node (lf 16577847527) (lf 8855446073854818779212) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988614) (lf 3178821) (lf 5460875833932270125068) (lf 95668115988614)) (node (lf 31339638579237) (lf 1080976073842098252) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 136353669906516) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 891787497707888648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675913) (lf 3195253) (lf 8559964868217642598414) (lf 1543675913)) (node (lf 1515577) (lf 136349911810076) (lf 1515577) (lf 1515577)) (node (lf 2040033) (lf 9297969756748374245422) (lf 2040033) (lf 2040033)) (node (lf 68727329415253) (lf 1071941932995690510) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99517413499013) (lf 86866653634590) (lf 6493992586751244533782) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 116558836432926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843409) (lf 7527136373262611120182) (lf 1843409) (lf 1843409)) (node (lf 136905775456441) (lf 1130538757541249062) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 73735) (lf 3359007) (lf 1108015261108060268) (lf 73735)) (node (lf 105015240155279) (lf 918833285130903604) (lf 8781541992974418231352) (lf 105015240155279)) (node (lf 59928820162629) (lf 112161863598126) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 1117015860944044110) (lf 16175145191) (lf 16175145191))) (node (node (lf 1225023082331209736) (lf 3359055) (lf 9002677717688710758412) (lf 1225023082331209736)) (node (lf 99517816152213) (lf 1117009263874179139) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 8264925065921484406828) (lf 14430134419) (lf 14430134419)) (node (lf 131957436268718) (lf 1130481581190922252) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269899) (lf 3539325) (lf 6789194530728616263694) (lf 1269899)) (node (lf 136351858475188) (lf 7527082315773431414812) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826971) (lf 9298077843139431333934) (lf 1826971) (lf 1826971)) (node (lf 139104933028053) (lf 1130531059751780372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 127005875298439) (lf 11678277678) (lf 9002839852772854530070) (lf 127005875298439)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 9298113876334496874550) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 1130534360165761072) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1139548160517701820) (lf 882806686598234139) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 6494001601647080685604) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 7822230222052832739358) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 9150593966940080570422) (lf 1990891) (lf 1990891))) (node (node (lf 80396297311661228071944203) (lf 3522847) (lf 5239505895649074839560) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 1008905279020490804) (lf 9076843020541638803512) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 136351119769646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 8265105231896812109908) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013723795) (lf 3375445) (lf 9076473701182937939980) (lf 12013723795)) (node (lf 134702859493557) (lf 1117010366271782998) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 7822230229749414133804) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211053) (lf 747682759690207244) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606860) (lf 3506559) (lf 7674674275065304383502) (lf 10478164998020038606860)) (node (lf 499755) (lf 9297969746852769595420) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1135002771931119662) (lf 1663131) (lf 1663131)) (node (lf 139104664461493) (lf 792718756635082774) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 925761) (lf 936856485035114564) (lf 1089541)) (node (lf 59926403915789) (lf 16644595832) (lf 7231952429390097743908) (lf 59926403915789)) (node (lf 11953940565911115702338) (lf 7896071241543333707806) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564517) (lf 7896161332227578953792) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3408175) (lf 6124994647185017716744) (lf 112711552835723)) (node (lf 4362477613) (lf 105558351306816) (lf 9076870070726705397868) (lf 4362477613)) (node (lf 121509793800333) (lf 131953610063926) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930162339885) (lf 9298276029010826690656) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 810733704834072708) (lf 3318163) (lf 7674674273965792755724) (lf 810733704834072708)) (node (lf 65424767508503) (lf 1135039058432458864) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 918828887218683948) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584161841) (lf 1130533258238197772) (lf 7584161841) (lf 7584161841))) (node (node (lf 14966579351) (lf 107212853329948) (lf 6789140490831622602772) (lf 14966579351)) (node (lf 1466539) (lf 8265060165114212745244) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 864790089736650804) (lf 15101304989) (lf 15101304989)) (node (lf 113038991888536552793096246) (lf 792723697592205339) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1130531063107223622) (lf 13221601413)) (node (lf 130304007577741) (lf 954870334929666092) (lf 8560226089090658467876) (lf 130304007577741)) (node (lf 14027382981) (lf 8265096195010743402526) (lf 14027382981) (lf 14027382981)) (node (lf 7047274535) (lf 1008918473160114252) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3391803) (lf 7305739390291907379208) (lf 5301985295)) (node (lf 3557187603) (lf 112155421147171) (lf 3557187603) (lf 3557187603)) (node (lf 61028197523471) (lf 136353133035596) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1130485978969063432) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532435) (lf 3342697) (lf 6789068429939049660430) (lf 118208171532435)) (node (lf 135802102669463) (lf 94568469331996) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9150548925446248644652) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 882783596853813262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 352291) (lf 774708756708950046) (lf 9002839851673342902292) (lf 352291)) (node (lf 8389107741) (lf 8855446047466539712540) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 8265096207105371308084) (lf 778319) (lf 778319)) (node (lf 8121147497) (lf 891803996086911014) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10134560903) (lf 3162391) (lf 1062977065811017832) (lf 10134560903)) (node (lf 61026049777679) (lf 954858789453594670) (lf 9076626843361478115376) (lf 61026049777679)) (node (lf 1044949476048404616) (lf 105564659515436) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15503777959) (lf 9298276018015710412876) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288457225) (lf 3342661) (lf 7674485122781442850828) (lf 3288457225)) (node (lf 64325255864357) (lf 131954482479182) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 138552827412566) (lf 15101206733) (lf 15101206733)) (node (lf 7584210991) (lf 1044920334828765192) (lf 7584210991) (lf 7584210991))) (node (node (lf 153935386165268) (lf 3309943) (lf 6789140487533087719438) (lf 153935386165268)) (node (lf 8120639543) (lf 7895981168451274506268) (lf 8120639543) (lf 8120639543)) (node (lf 761883) (lf 7527136368864564609070) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 1130494775867523092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026915284114751620) (lf 1008893184392585246) (lf 8560027923010472411158) (lf 1026915284114751620)) (node (lf 532543) (lf 138549069316126) (lf 532543) (lf 532543)) (node (lf 827427) (lf 9298023804341949300790) (lf 827427) (lf 827427)) (node (lf 16712016057) (lf 882802294390292528) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1335429) (lf 909375) (lf 1130517868027969592) (lf 1335429)) (node (lf 11745468587) (lf 13691805772) (lf 7674593222366639472676) (lf 11745468587)) (node (lf 12953559217) (lf 9150395795362336374814) (lf 12953559217) (lf 12953559217)) (node (lf 1990819) (lf 918839882334961728) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3326245) (lf 8707493781512778776584) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1116991674574110772) (lf 9076843027138708570180) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 12080234548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 9150593983432754987092) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704425491) (lf 3539285) (lf 7231862344203410636812) (lf 5704425491)) (node (lf 103915996881045) (lf 1135024762163740739) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 9297969755648862617644) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 1130504670935449612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684861581) (lf 10940022812) (lf 9002839848374808018958) (lf 12684861581)) (node (lf 417835) (lf 8264961085922410414108) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 8855446057362144362542) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618382004) (lf 1130512368188047382) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630585349) (lf 8389599297) (lf 1062957271447273499) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 878297596391964716) (lf 8707691955289546227748) (lf 90673421238057828838834188)) (node (lf 14295867589) (lf 7822338308443889827870) (lf 14295867589) (lf 14295867589)) (node (lf 15638241477) (lf 9298113881832055013440) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3244337) (lf 7674521149379438624776) (lf 112711552966797)) (node (lf 106114751783085) (lf 963875879145463872) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 12885540928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 137998775836694) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957683957892) (lf 3473761) (lf 9076626823570268815372) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1135043453861691459) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 9298077842039919706156) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192107241) (lf 1130537656284774412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 1008895937198424092) (lf 6789149498030877360148) (lf 8191210140077751713934)) (node (lf 2056363) (lf 963856087936253980) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 8855301945472603127860) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 891802896575283236) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1071965573368102982) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1080971124496269356) (lf 9076734923155465437220) (lf 8707709976289488486564)) (node (lf 1712327) (lf 8265105202209998159902) (lf 1712327) (lf 1712327)) (node (lf 7986798663) (lf 7896161338824648720460) (lf 7986798663) (lf 7986798663))) (node (node (lf 81605370723245044522893318) (lf 3375425) (lf 9002839845076273135624) (lf 81605370723245044522893318)) (node (lf 12148170899) (lf 954875284275494988) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 15033172046) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 792718755695558664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 3244399) (lf 6051207674188580175886) (lf 118209782210711)) (node (lf 135801968320663) (lf 105563585773596) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711868629) (lf 9150666019036560490540) (lf 16711868629) (lf 16711868629)) (node (lf 16577896691) (lf 1130512367651176462) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 810737553727979550) (lf 8781587009179482718228) (lf 1400995)) (node (lf 16980123837) (lf 94568603549726) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 8855401024664405458996) (lf 14967038111) (lf 14967038111)) (node (lf 8121131065) (lf 1044926383417786406) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 1130537662458789992) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 1116988376039227438) (lf 8781695110963702595632) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 117659287601196) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860044900) (lf 1117009263874179150) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5435924489) (lf 3293511) (lf 6124985642184786214924) (lf 5435924489)) (node (lf 93091568025198314593337380) (lf 963886874261880899) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 136355548954736) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449731119) (lf 1071941932593037320) (lf 7449731119) (lf 7449731119))) (node (node (lf 237595) (lf 3219847) (lf 8560027918612425900046) (lf 237595)) (node (lf 11511308769138242404404) (lf 9297933718055750565916) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12765570287955020955674) (lf 8855301942174068244526) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 112434528969722038816768052) (lf 882786895388696596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10847144912193109418018) (lf 1116982328389730334) (lf 7674638250666331865110) (lf 10847144912193109418018)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 876611) (lf 963870381587415094) (lf 876611) (lf 876611)) (node (lf 2056427) (lf 936845489918836784) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 1024121) (lf 1071957876786708536) (lf 1335431)) (node (lf 15772016811) (lf 15033172003) (lf 7231916400593078714404) (lf 15772016811)) (node (lf 581699) (lf 819741998834958366) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9150503900445091135552) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3309863) (lf 6051171642093026263048) (lf 1155085)) (node (lf 8781505959783715618958) (lf 864791188510081078) (lf 9076861042636729712710) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 131953475846196) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 9298276022413756923988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704687637) (lf 3490135) (lf 8781388846397831544844) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 1117015863829921888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 7527136367765052981292) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856716849) (lf 891789696731144204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 783715955829489692) (lf 8781587005880947834894) (lf 1302559)) (node (lf 1548467) (lf 7822284264148849655836) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 9298239972726016966702) (lf 8389369941) (lf 8389369941)) (node (lf 8121147507) (lf 1130533258909286422) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 4630683653) (lf 8121098337) (lf 1130534361507938372) (lf 4630683653)) (node (lf 130304007577771) (lf 864785690951942188) (lf 8560172045895129923620) (lf 130304007577771)) (node (lf 47834057990151) (lf 9150503881753393463326) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 8855446067257749012544) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707914) (lf 3391797) (lf 6789140484234552836104) (lf 918828892453707914)) (node (lf 105564995961004) (lf 1080969474624847936) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 131954281152576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 138005084799003) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691175955) (lf 3195235) (lf 8781587004781436207116) (lf 3691175955)) (node (lf 101717107957927) (lf 6420178592157042720796) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 1080958476085739564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192074417) (lf 698140415144149006) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15101075613) (lf 1116982328255512604) (lf 7674638249566820237332) (lf 15101075613)) (node (lf 4362575925) (lf 1134992876326469660) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 7896125296833490157620) (lf 1826911) (lf 1826911)) (node (lf 1117028513516011702) (lf 1130517866685792292) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 1044949473161969744) (lf 4764803079)) (node (lf 8707709976289488437388) (lf 1135001675037114412) (lf 9076861023945032040484) (lf 8707709976289488437388)) (node (lf 15637995657) (lf 9150593953745941037086) (lf 15637995657) (lf 15637995657)) (node (lf 16577798375) (lf 8265105227498765598796) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871016292486) (lf 3506497) (lf 9002947931467330224136) (lf 86871016292486)) (node (lf 16308920467) (lf 1008918479804039244) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192783) (lf 117661971955796) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 882780298318929928) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870385950048390) (lf 3457393) (lf 7231799294908138962958) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 117658213859356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 7527082325669036064814) (lf 1843413) (lf 1843413)) (node (lf 16577880243) (lf 1130531059349127182) (lf 16577880243) (lf 16577880243))) (node (node (lf 55528894341157) (lf 864777994370547742) (lf 9003056024455457079316) (lf 55528894341157)) (node (lf 12684992669) (lf 105563719991326) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 9150666023434607001652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130805) (lf 1071947981182058534) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 1130534364192292972) (lf 13356032135)) (node (lf 105015240155303) (lf 819754099167117364) (lf 8707746009480191049784) (lf 105015240155303)) (node (lf 44535388921869) (lf 138550008840236) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361844068098150) (lf 1117010363385823310) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1225023080049508360) (lf 3457357) (lf 8559955859918876213260) (lf 1225023080049508360)) (node (lf 101716973740197) (lf 1080980466318344259) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 7084333445201925619756) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268774) (lf 1107970729612066824) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1286299) (lf 3441021) (lf 6494001589552452780046) (lf 1286299)) (node (lf 136902151184565) (lf 9297942725255005323292) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 7822338317239982850094) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 1130512368053829652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100617059360903) (lf 1134993975838007326) (lf 7674674279463350894614) (lf 100617059360903)) (node (lf 12953575599) (lf 7084333437505344225310) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1135007169977630774) (lf 1925349) (lf 1925349)) (node (lf 8389500989) (lf 1062946279485440048) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1597579) (lf 991345) (lf 891820483057057819) (lf 1597579)) (node (lf 24741897609229) (lf 16107044899) (lf 8707655926492527198244) (lf 24741897609229)) (node (lf 1630403) (lf 9150404802561591132190) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1008911876090347584) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167751181) (lf 3457325) (lf 6789068426640514777096) (lf 5167751181)) (node (lf 3288719405) (lf 1116992774085738550) (lf 8781713142954398154832) (lf 3288719405)) (node (lf 130306960662733) (lf 112162400469046) (lf 130306960662733) (lf 130306960662733)) (node (lf 59930564993069) (lf 9150666042126304673878) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516339626117) (lf 3440987) (lf 9002803818478277361676) (lf 99516339626117)) (node (lf 1499191) (lf 1135030259721961539) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 8265006130714777223212) (lf 14832803989) (lf 14832803989)) (node (lf 7584194641) (lf 1130517865075179532) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777399822) (lf 819740898585133084) (lf 6493929535256949604372) (lf 10551960982613777399822)) (node (lf 1564851) (lf 9298023790048298139676) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 7822239241346715402292) (lf 8389369885) (lf 8389369885)) (node (lf 7986896983) (lf 1107970730551590934) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074084997) (lf 14167657960940944228416) (lf 936857584546742342) (lf 11074084997)) (node (lf 103915728511141) (lf 94568939372588) (lf 8560181053094384680996) (lf 103915728511141)) (node (lf 15503909063) (lf 1080950779504345118) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 9298239982621621616704) (lf 1892455) (lf 1892455))) (node (node (lf 3154239499) (lf 3424567) (lf 6789194527430081380360) (lf 3154239499)) (node (lf 131954281685166) (lf 1116998268757762112) (lf 131954281685166) (lf 131954281685166)) (node (lf 44535523106831) (lf 116561923440716) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 1130481580922486792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838921751) (lf 3211625) (lf 9076861010750892507148) (lf 5838921751)) (node (lf 105015777091735) (lf 711654508266242076) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038103) (lf 9150539918246993887276) (lf 14967038103) (lf 14967038103)) (node (lf 1085498367919587536) (lf 747682759824424974) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958558) (lf 1134992876326379548) (lf 7305739396888977145876) (lf 15033958558)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1008905279020580916) (lf 6510338079) (lf 6510338079)) (node (lf 2039929) (lf 1130500274633703462) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617434119) (lf 3375377) (lf 1071971070926241872) (lf 2617434119)) (node (lf 26941189316623) (lf 819750800632234030) (lf 7305739412282139934768) (lf 26941189316623)) (node (lf 15637979273) (lf 9298275992726942973982) (lf 15637979273) (lf 15637979273)) (node (lf 16040911047) (lf 9150593979034708475980) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3195205) (lf 5534662810227242549260) (lf 783713206178758790)) (node (lf 31339638579221) (lf 1117004865827602499) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 138552693194836) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007367613317292) (lf 891797947497889800) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825393685) (lf 3277173) (lf 8781325797102559870990) (lf 3825393685)) (node (lf 35737953558581) (lf 138548935098396) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354475983060) (lf 7527091332868290822190) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329415221) (lf 1130534357884059662) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229502117) (lf 954852741804097566) (lf 6789140491931134230550) (lf 125906229502117)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 864791189248278582) (lf 843877) (lf 843877)) (node (lf 16712130745) (lf 828759092217905179) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 73733) (lf 3408159) (lf 1130538762238869612) (lf 73733)) (node (lf 131404458762415) (lf 918841538447507508) (lf 9076689898154307928120) (lf 131404458762415)) (node (lf 44535388872717) (lf 11677581358) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 1135030259721961550) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3408207) (lf 9076464693983683182604) (lf 1543675923)) (node (lf 134702322573477) (lf 1117009268907638868) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 9297942734051098345516) (lf 16309182611) (lf 16309182611)) (node (lf 131957436235950) (lf 1130484879725854732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1286173) (lf 3359103) (lf 7674638246268285353998) (lf 1286173)) (node (lf 136352328261814) (lf 7822230220953321111580) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728715) (lf 963865983540903982) (lf 1728715) (lf 1728715)) (node (lf 139104933028021) (lf 1130533258775068692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 819750800901554310) (lf 13087653934) (lf 9076626829067826954262) (lf 819750800901554310)) (node (lf 12819226783) (lf 9150368773764572102686) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 8265105215404137693238) (lf 1925351) (lf 1925351)) (node (lf 139104664527037) (lf 1098975076504469552) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p39383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c2a01c18b00120054a015431a83250be3e6924c848b091411a83b2a85b504c3df83470a8a1edaa15c65d0f9a50a618e924ca84f04fc21e5425817e001aa11d2fb11d55086926941f8a1a46aaa0ec16123c9506e46688f0a833002400a8525061a04b2a0bc41106fd50564938896a8271f1c9275411a81e19d4924861b048e48d425480b4a81f185c33a540d8cba1ef429fc6070e0114ee29f853b0b11502ea028674a813249c4a254078cea4ebca02d3891279500e2918128a80309840f853ff8c0e1e2a9fec1a302a94fee90d80e7277245b29fcc02f085611cc0ae80e701da46ac8b693f522254fde02193f583164ef29f9c32b0fb14fc646689470ce14fbe22486750c3648d29f6c64f0a6210f29a0c1a727990d6632187d30f4a206440e867726820dba1abc357073e0d6202cc059010a001a9bfc1c326fd1f660e287d8a7d7071419281f3273619da9f4c00d001205429f3c00902a51f66323805f03e50c763a787d90f710c6618e839706314be603b92f8a7cb20a49f1c81d19d9056601d8081002602d20aac159002a05529f0c1cb008a078a9efc0c5018e2f423c9c101024d1e3e3b3876317791b7e3c985f90f1d1b6e36f85f70db54f7627385a3096d4f6e4bc889f92b2227a9ecc7630eca38ba451c8db11454f5e3228674a7ab224447481f1018e4ec29e9c20b04d94f4604480b0a79f0fec1a853cd8202054a9e5c8f512ea23fa9e4c4db09c6138472353c7813e2e9a9e2c301024d4f0e080812ca783048c18b53bf811203523ddc08901691ede3db86010f75081e3328206891f0fdc24748bf92d622fa108c24f04ae084405953bd811202ca9ddc17d02ee02ca27cc4f90eb125764b7895ca773022406b53b7839e084401253b5864a07ca9d9c2590df54ec632993af882e10ea9d6c08301b14eae20b80630879257e4a8895ea7530b341d953a7809604a29d2c1cd0cc2184a9d1c1090a7614029d0c66100d2080a849c0f101e6424a457c965115d4e7e339939d83e24e6e37e893ca65b00549965399841e0a3a4bbc977121725ac48553978c261fb43aa8588a72b19543435393800e22244b68840a7230e4c467898111894e3e20a842aa71b105c21c538b91124e264b688e883b3070c0ec53818fda4e029c3c2fb07654e1620a861b08554e0e11b83b2a7031d442c4537f85ca187401a81daa6fb1e2440240bb820204a205bc0b7001602ea9bdc4df01f14de60b883eb027606729bbc17107de03340cf47858d0a13a43a447778f0a1ddc309448f841e0abc14a448b8916159424753758fd616ac3be8808a6e717140b8813d03364dc629b936f90a222029b6c819102e3a8a9b5d36b1c6e206471d536b904e207475248078b5e201a9b4c7eb100a201c3a786330c2504ae095800d02614d9e00d80150b9e035a423c007108e21129b2c69108e1111603a844490db25ac4364445883e151c3318444a6c71c443208676a6c318740ec535f839a0d0c102535d8a4a157a9adc1cd0cb6080a9acc47309dd4d5e047828301a94d561e681baa6a71e9c2f18674a6a3068c9a7c153265b006c06b4005800a0004996534d85aa0eca9a5c2cd06a54d260d180d50036054a9a3c96d12794d169568ba9013e2db29a1c10102ad4d064a1895111854cfe20783b2a67b10740e5804d0049212e4258960a6773d7c7ae8588a673222c49f5337924e239299ac1a32667054400d80d4911725bc44553318346036a997c74f0f714c7608183b2911f0124188812c909f068c98e4277909e223a04ac17d012909c613b827107654cb630d867525d210b2995c09d013e2daa994c4710b114c9e412881b1aa14c969738f40a647006c0ad531387ee104a43ed31310f94c86265931f90a6220a98ec0d70036054298dc68b0ded4c663328204a62f07341034107820e054298ac10102a14c4e4c08928a623083c14a530f8cc64c3620f8444a617107c3338444a613168c27384aea60f0f2c209530589ee14a247ec98111f94bde21592f70d55252e4b2894aa607168c257530192ca262297fc5a507aa4bf63f58806a5f725bc46f52f98cce081297bc94b12ca238297ac92912232604488490190ca24aa429c85312014bce495889d92ea227248bc933122d21464288914a5e32394493888ca5df0f2c96b52ed917225ac43a52b78be64adc46e52eb800a000430d842b0cea4ba646f896f127d4b9e0bc817d01ad4b961078290a5c7180430386f6a5c317d42fb86f6a5bf4ad44bd52dd8cba1ed24abc85312ad4b6e1d38298a5b3073c0e883b2a5af083c12952d5912225b446e52d38fd60f643698808a5a3002c06b52cf80da035a966c3e111b14b2e429886301f121ce468886592ea21ca42ac85510c94b262f9843d126e25bc47548b792ea22da963c42108461622249c4930b114b162788536a5870bdc95f52c1859a4afe10783d1076524d60b7859f0309216642c89110a6d236616283308dff222437ec96d1121037637e85ff0dfd036e06d801301b9215e42b88d8915b215c4564843908624d42f9498584da2614454c959115122964c088a4a57b0404012497392ea25ca95dc98110f94ae64c38885926622124bfc98112fd4ade4b68934a56b215443c52b382de026c0c392b181f24abe439897510c14ab604d809d1a594aae23684ac89bb137473184d11d01137626b84dd1c95) (ReplayFast.packedGroup 6 0x1044a565497a49a105c18f8345249e193c9f6874d292d52ce2958531249e0d143db548388ca48f485c922b009e520c039806d241e45b43299443082e058c8d580e127aa444c4b6943911ba52c6a3e944ea95f192c26393aea95b039c90d54ab839a4be2a51c7ad06ad04c609890b908ca491aa4bc8ef124e259c3e087a6a82f4eb49da831f282e493aa3bc03d0101516e01d8080a86f0e64147486792da219a098d24708a604c2991d32301a9506e19181f2826304c4a2d941b24794d3e254843292ab17942f185df0a624fb419385e791de51dc3d34131a47a506c91594a3243601fc02b81310bce17942ef85e108220dfc1c0831f12aa444c070949722da483c9d68899119a23c421e943723ca068c9a75437863e015c9d6889312de21141668fb71f6a52440ae8139249e46ac0038341060a020c1d9827301b12556208838106fe0b3418f80571f6e3ed4a2291ab02ba4794a318343067e493c9078245286e4eb415b82c122da226412c87030e6e233492589550de3131c378541b826205840b191e523560404a3e943922260384a4b916d241e068ca0d81530a8a493aa3ec5230a4a51f491a54a381da444c073916d02623edc7da94a3245652a49279469241e073432d935f040608148f2828905060cdc0ae83b3235610341828380a953185422d92350c4a49343a794a5235605748f281a3294f15141a38154a94b0c342928790a94705840b191e52356068c021818b020202ec0a9854b0375522e1868380a8c70d1c1bf5445882208d40c581b907020dfc1fe885b860a0be41d9413190b6516c0989444a76b07149da413190b6105c02b87db249e04c49078325275a510ca0d948d22da51460709112826304c402b8417292e4d6c889945111d625bc46f807f2915506e02a832529224eb48f2889928364fea098c85b0fce04c4a22545781da444c07393fd22d904c642d87db249e48ac90d80ed2226039c8b680570262515c907946311dd528634486aea56f1a2495b549f831602caa49c33b06820912328c651038a07c4a4981f2a93b062c0dc549b8346035aa4cc5432799525e07680e1243652548b6485b90b65112a4ac27926b55226301860500494fee0d1864f00ae4d3a42dc07f10b6493c02b93fb241e52448f281c50c9e522488980e122da068c9a788ef124e225c9d681f129270c7c12c9334a69f105c21e852b269d524620b832b27da4eb4a0ad41511dd522642d924f28d2486c3278057286e45b49ea896d11ba015c20b948b245610441bf831f275a226446688f12762131c92586550e6e4b843435437838a193ca1b5469838a193c02b80e701da45b48899437a8ae23bc4938897275a07c418f832b04b24cd48f253fb90b6493c09894371016492a098c1cd00ae3edc7da921b01ce03b48b691130112515c475896f11be04c4013802f005648d48d5841d27ea00942538497020a16240d593fa8263105c32d81cd1f6e3ed4a45922b26be4794101820502ba0fec141833723560ecc021818b289e0c140985457882e4fb48f293fd83464ee242dc65710b618aca3c921b288a4ff4a44920ea7fb195c0e6946901ce45b40b091e5069e15149fe485b90b65116229923ca6cf4d9c2c454178a8a055a42dd445241e4924a44921b0cae515c915885b282d515ea229457241d5226a218653082e01540e280e701da52248b69113245652349d681f1064609648f281a3277d515e0b0816323ca46ac2a29457279a523e88981a301c245b2a2bd443082e0154a4693ad063e0c8ca2b548d912625bc46f948b82c2058c8f291ab0202010c0c5944f02515226076911301ce45b4044865300aa071432b944308b648d49fc942103e2521e12c80d8a84303b48898417112622644b788cd11be23c4215842d087a11cc29593f5063a5082a42c50d24994fe620b8055063e0d1c9d691e5112625bc46f93f902ba010c8d55483a83a48aaa28d43728a2492c32593aea7eb010c07393f522d952060c58043016551fe1398237011e0862a3ec625249951ee3a983b2a8f31cec343493792de24dc2f953838daa1b643ff9382a8ef249c4b3484b909623924b1c96d12c551d62a1941ca8e7012c9e1495391de1bc44938952a8e3149c1868790a5ef022406c485b863e510c32981c500ae105c7db8fb5068e0cec1a091e502ba46ac2088381061a0c1492683b3046a444c97b862f246a121421588e511ba249c4b68897108223a40fa843d04b204e4003805910b54bde34387030e6e116c92592350fe61a2424292f6846b010c0c5808b046a02c2a37c18b025151b63158686a8d7071402a93b58ca24ed2a34d22b28cf0d141025465882a00bc2165463864a249c44b93aca8c31cbc32a86faa8bf14aca2ec31f02ad516e3f3922aa8b31cbc98d544d8e9e5132a2bc16323ca46ac2a29342a8ab219443f5453842e0ecaa28d43704f2492c263916ca89b1e44281852128994eb60e2865303e5216e9d6916c810f216c043544f8a06148ca26c42d24695116a2291e528920d140b0922aa89725d449585d6a893196ca23c1cd0409511632d81cd069e0812a21c02f08b648d2a20c25f03e150fe20b81c50ca607cc21e831f0a561ee2a1ec25901bd50ee477941503e150e60c58043017550de13d935aa86b1d343d353d5838a4f529f8d3f1113150ce027807300da483c8b681c5018e)) (q (ReplayFast.packedGroup 6 0x23a4a1387d8a7f3096497b5247a47a146c8f287df217201e4335815d235652ec2334955a85601e228fc7df1f6e3ed40e683450cca1ee4100875704e2102c1bf451ba172015c03c922b0a36483c92391e50a3e1514295924f0f960c949a9451fa456146c907924723ca42e402b80790c8a041c90d8163289646ac28f8013001201b48b693d528a24d1ca08451f820201e4a0b93cd1132068c466916d128e51449eb947d2871146e91590b900ae01e43228417020e486c0e6851b0a5610f44778927128a259c28f924f0f96530c9eb924d0bc6186c4aa87a7246a479418f852100e607fc13c816322da46ac9a0d43928a1147e85c851b24561514a0e451ba45642e4083921b1f6e3ed49fc91e500e6058c8d58101279a4d040ab83fd03460d248b69451008609140c594390162147c28d94be840f01cc0e6834f040d50ce13c827b22da52bc925534f883a01e432293d7281e18549a79248a6a7191c0e281f3113223344b4c94712d24d4a9fac18b024d187e0e694c6820f42e403c810728661efc30f87df0fca493c92687270c8618649fa8670a83f0c7c19594ab241d4fd649f896f11be01e430c8449246a105401793f5283e10b2a00c1c52801187e08390b9245651d49158107217205840b191e5235601d430f93cca86742e4083943323560574a2b91e4a9930154a6481cd241d515e03a9456a99f14cca66c56f122b24544b5891ea867041c85c8079286615049278643293653349f7549b8f8e01e2a19d4332456041c85c8079299e479403a810102ae0c7c1a18347241e493c0e2864700aa07cc44c88cd128e526aa67c0792972483ca6786010bea198c32f94a5249e492c92687c327e64e6c9b154cf81ce50248b654cda7ea532e2249234a9930154029920f23ca531e1a192f8a98b191c11b5433820e42e4a3a9433020e01d49e6861f217152fe0468588a8971f4c03c5433a83a42e2a04c07126194d9e30d86410e2219ca083d0b900f248f420b805726ce50243ef87e5249e4934a61893d12da23a49f691e52866041c9075409a17248ac0b190b9247a4d9c915816123ca1efc8d5944b281151a63938676a89701e4291947d246a4fd49eb5443a89624229b3d0b9247a015c03c8645082e4d9c9079443245652fc295843d11de249c44b8945275a08dc18f916d06fa53148f2854500da51a492754c580f205748d5830d249a530630c87cd27ad52fea21922b26ce483c91e807921721914a5f91e52982493ca1987270f8e19daa61c6190f864f5aa19c05700f2191420b893d12da2244474843b286651a2a60c61f294d52fea21922b26ce483c91e90b900ae01e4322866b2922493c233815d235651c492686190e4e1f343398ce5127a04fc4b688910fb152eea1794718e9e18e4a385443a17205848f280790cd6119c0b191ab0a465026a1c9442a6cf42e4a5f922b297601e485c94090cd605749b354678cca519aa04d4bf245642e4a5d94bf245648f485c805700f219ac0ae91ab08ce148c0259408a97f42e403c866b297e058c9b3d1ab26ce119aa5fc079217219ac233816123ca01cc0b191ab0a46012c05d93cd0366157aa5ec72700f152ee08391e4a6af10bc2af4289847a0eca083c34300e63edc7da80e701da45b488981a3266a041c9ab82890766063c20681b88c3f068c30f53f5805e01e430d8415127e25bc46f842b08e603b49fa9112a97301dc98554b180f2190c2249235082a1494a58924d11ca1f0c493894527dd4d9e025841d039a3edc7da80e701da45b4889806f01124fd401284a7092e04149b3540980f2191420b829b0abe176c2ec87272972493c9f687c711de502433b54b9883a01e43358fb71f6a19941a287b9063a17e43aa924d086616243e6849524921d2440094b38fe63aa2a54d2e927ad526e03c86430f8e4fbaa4bc6170e3a19ca49dc8990be6233449d494992de2522a42c6250a1a1dba42ec96d10b9253e4b2894ea907089431084852941510e0769112a66707149d681f1063e096499954418346054aa0bc063282d5086005949a918b26044628392a80747949fcd22b248f058485c4079a48e114c03c45e788220b0203cd24708ca01e215cc32b0bcd04c622e923480f3491c09894830fce491c85c94430262520ca4b920f247a194c03c93f9243601b48b681c5009e3edc7da841107020dfc166831f067e0ae418283b3280607d444c88cd11e252bc925873704ea0afaa01d21b248e0964133924b0caa1cdc34986fa8573194c0e2841723560ae40fa8893113225bc46688df11e252bc92586550e6e1a1c30a862f246a521421642b984b2099c92586550e6e1a1c15c862d07a20c6a9fcc06d0c3f039c8b64237838a510203cd497241e42e4a41923d009e3edc7da91e500f205748d59419249a524492793f9243610441c0837f05f20c1418f8341275a0ecca598893056e0afc4b7821b046e1c0c39b89490c3d4fe6a4b920f009e479491e90b92922493c32b944302ba46ac03c86532906105c004801501da444ca54818b280604a491a94b127f22374a10896d275a23a4a13461fa496187c92454b7815e04a2a5ac1c5063e524c1b881f504b20ada30fc6890c3e1fcc35654b381a609cc0dc83d3076552b63a787b2a90b18bc31694852469525e85c806f22da01cc8f29483247a013c3f3815d23565064a59949706fe) (q (ReplayFast.packedGroup 6 0x48f43228417087a4fb429591e506864b4208ac08300d248ac0af91e5034e48ac9a0815f23ca020c91e924f06de045490d845d246a06442a888c286b3068c06a4115a68201e491e8645082e020c9eb88c3127e24f44a085d312de25b44b288df11d226242018727087a20fc1ac8117022a10b409848c380f248f4322841701064f5c49f893d12de25b446f88e9087a14ac2af850308ba48d401b842c86df48ac0af91e5247a020c1b7921b08ba48d42aa819086df493c9158079247a191420b808308061c9c22e8677246a24fc49e89430c3600dc4b7896d12a2237c47488c3085a10f408b87a506dd4fbe034840aa73f233444c539d87fe06fa9a9c1c5082e224447481f328be10f2924c73324914d4619b83b2a69f4d0404180790c8a19d449e896d1122178c8f280670202505a9a0c08300f2186c098532f838a4d8c130939c928f0194040800b01b116d60418fb71f6a11cc24285b52225146e03c8645128e146a994c1c504c21c449cf5319a73619ca97cc43d11de249c4a289618e4e19ca15cc0790c8a105c3ef87e5249e49343a6853105724fb2472c74d0c32191420b80370a1a10b44728927128a258433788190ed54b460418157001a020285cc037082e224c44c896f119a237c47890b8a48f00dc20b893f127a25bc4b688df11d242e6215842d087a10ec28585070b8211a448ac56f122a14da4b4c7cb276a25569cd86748b6b09140ac41a7839a0d3c98c41918106019c040800d0022516c889803700f2186c32284171f6e3ed40a9815707fa069c0d1834922da255447588ef12de249c46f8945085610b43378473090a140c28687032492493431993830c0e1a3c34693a3076616243ff85db032216d24aac1cd286652bc101866124952426033935090e74b44040474ba80a19ca371c7d327ad147e3eb932e8a3752f4339408f811e0362102c1cd040a080c19b827088170734a33431d92ea2422103c8730809063603a930a820f4e042c481090a01020e083921b217201e47db8fb50a36020c295853d0a82150c92791e500a605849158207283e4d4c90781cd00ee199c97c8203066e0cf413c815d04e206bc8d5840b031a06e2103c0790106146c2a09412821f190c4b440838a3642e410394c9040e146c083921b217201e404191e500ea1b8c18e924f0c86147c8d5802b26a245b43a587e5249a186433a893d12da224408786670cbe483c9258897838a099c0f8410f8a3e46ac03a935f021d1d2e03a935122da104403c924f0c86147c8d5943b021f483c0e2807908924fbc91a893f127a105430d896f12da237c4228891085a07c408794248a3f01d403c9343063e0d0c90781c503e62264466894727dd0c76371851b0106479403a8207217201e43318347063a4d7c9a1924d241e46ac30c8647005619d4974851e8dc701e4a0987bf01064794a0e82068a3f01d49a191ab00f2198c18e8449249a48d430c850d026f105421640838a3601e4923920f0c8e020c92793f3113223344a393ef28ae020e923920f2172081c28d87df02ba46ac28f94cb02ba46ac33180790c8e071420f8fb71f6a105430d802f0cea24fc49e896f12da237c42288910856513c3ec84730abe0c7c09b85db0bb21ee400386070eaa020c994451f8cc601e43238449246a105430d802f0a3e19cc49e896d11221f643e6831f2851147e3ef80790c8e071428f88e5124e24e444b81f10fb20c7c3dc89550e96492c37185f28a3f1f7c03c87cd249a0c3428f5247a172081c28d810724363edc7da81cd00ee199c97c8203089205741a2833704e248d48d5924f005e0634a5883050255259e3868672840f48aca01851b00ea081c92790b902c611248d59235279a00bc0d194b1268245b2103c107243642e44b3805500a6014490791e522da09e410349678a3642e403c816302c246ac8f2807502024f342248157034648d418f834f22da105430d802f241e51440e28647291a07ca328c1c503e5178e0e286472835147e03c944d0c661c64924451b820e486c85c8079247a105c32280570a36147c295843d11de249c44b894512ce491c9eb85e30c32186c92692350fca14849a7945122da10449fd91ab02ba47942a2806d2876493c328920ea7f70c34a38837b249e0c7c3d3524780f2147c92385452825491e03c924728254f56347947e8a3f48f428d90b900ae041c90d80790a3e493ca1591e528ea51f490793d5063e52ec9d687e511324934466894729854f5685c815527aa23bc4938945297e523a9ead0b900ae01e432293fb22da5144a5f893d12da4f52a5fc07929864f5c926861b246a14849a7c047269d52ee03c8645082e3edc7da831f067e0ce49d68899119a23c44a3843b29864f5c33b924d0c2a186c38192350dca148492580dd25c609d43c5879129370f541d9547da8ea48f428d942b23ca42e402b8107243601e433581cd068601cc9af81ff02ae198413c9433001a492c8b688ef098e51444938cd3128a156c9a78466a8eb147ca2bd49b249d4fee03693faa8770d0c1bf542b8a3e493c91e851b2172015c20b807927da14c44778927128a530c92687e50f8e339228fd23d0a361f7c28f941d868e1edaa08c1c5295e099ca1d451fa47a146c3ef90b900ae01e43228417020e486c33591e50a3e483c923815d2356119ca38924d0c324f5c49e896d1122) (ReplayFast.packedGroup 6 0x4fee22e9232a7ab191c90c896f08ba4e249ea9216a5f34b3439492f8a7db062c09553eb8316140c09553d5927a1c9495946e38b4612b2042d1112212443c4b7861b271224f43714007810a00cc003442ba45a44342159226a78b487490b842b22154ec630c87d10ce9492e019924aa75b24948ba53a38c4a04da9d0d2e9084d4e0e328941508794df6392866ea6ef186c4c45365872a0d6a9b0c6470ca648fa9afc323249d4d4e167810aa69f195c3ea94ac800f001c9255349806619149259347a84610f29a1c57f095d10ae019924b0c8a10aa33cc06923c919de48288e08bbf19e42ef8676a68318640f94fb58f963ed299ac46f01294cbe07580e52215001e00388dca6534ba495952f9a7364aca969d2b30c3600dc49f92fb026d4b4632293aea59b016ca6252c18c8e07c2959c61b0ce5494e394871724a5493e46f924da82a23a2925c47f2709483e90788dea49318643e88678a47b25bc329825f241d48d697187b2a4570c7c3de521b897e12f48b9520f91e24e7c0f851e584f646ae3308202a2db4864394923ea227018ca1f4fb78c664e0a083d2c7020d3ed632393ea9f670f0c959430780860c1a4c4c64726512606323932e92eb191ca3449698c8e25a24b6c64b28211bc632586f092d701b499a496580da4d22427c06d109d2566032808092731c2ca4149338c5651e2498c7e52949249e0319490924b105c9f6492382064f12490c1c326c1247e3f5937c830b05bc0c2419982e206620cfc171033d076e0e181da830f05bc0c3418982de06220c0c16f0301060e0b78182884f10542134429882a10a246dc35f259906860b881a0833b05c40ce419b82e2066a0fac1c503e910f620b843c83e307140f841ef838a07ba460c8db1181221e46d888690f7236c43d48c99266232247cc9331261233649988f890df24cc4374841919a2102424c927109123be49388ee91ef256447b486392b2218a45cc96b1171231e4ba88c6916325d4458408792ea021a47ac97511e9232e4c088ca9177260445d490592ca2412003c96d000d17ce49c85f28adf24942b7491d923e15ba48dc9210add232e48d856e9193248c2b748c7923a15ba1c9c8cb072522ce46483929163231c1c942cb91620b2a420c8b30595001e420800690932124003496f8ca6018c25f93ae92ab0174a57490980ce516a474c063275913e63f684f891cb108c9d148df80c64ec244cc42126c9201e3f58806912317249bb484d80e64d7a085c17b02151d663f687588433073c10c4203839a080a100c1cd040111c62108470832b05dc0ca41eb839607aa0f4c1cb03d107960e581e483cf072c0f341ff839a07fa219c41d08651a5e3f78696900b1fac40248038fd6200a400c7eb10010b660e882d88a03108c28041e38396078a0d7c179035d20263f58808834f01cc0d345b5839e4f52285c06f2929095e2d792d280f30174031916280b3095c91e8059010601e4033805d0a1510e63228417281610e2285d16d2842020212bc455010507ce32381c512aa07ca128c2510732095a03cc08300f2020c8f2806108aa48f2283c06b010110ee382866e86df15bc1c9836f124510b63e19434860f062c08ac127011f006c058407988aa016621d922b00f20454a16811500f2504c08a91e50a1646ac0af922b0a0e486c18387bf08220e041bf82cd06820164047916c860f1efc208838100f20c1ca17408f810601947db8fb5076609cc047442ba8464eba02ccfb51f6e479428591ab02be48ac0418507243604543df841107020dfc1668341128610b490781c508ba48d401b934101fe01e491e8645082e10ac466884d11320164a5a9112885748f420b88f111ce52bc215924b0b6a4922216c11523ca142c8d5815f0859146e0cb81be8a0f479428591ab2682057c915811500f2020c283920f27de504a285c1152896020c915803d00f250c40404507a47a01e432284170a36233444c93ad027e4be2216c42d245510eea258114885b020c9f79456857300f442241318c8a4d4c9a393d6822b020c098845d246a0ae48d5923d00f204543ef87e5249e23949264115810601ec4c4813106ba05a443489811236045490d8411057246ac8f2845d246a00dc9a08079247a191420b8fb71f6a3ecc1bf946307020cfc19c924f12861c0c337893f127a25bc4b688df11d210b4215843d0876142c28384690a5e15ba08ac083131247949a08115038a01e491e8645082e4f5c49e896d112223a40f8843d04be14ac484916c93134d0408a8079118648f24a1c2bf257e0b02461c1c50c8a105c9eb893d12da2244474942703e50ae6041803d05724794422c06701010ae604181311186486c22e9235128601948b6923d022a0ae49a081c500f219147db8fb5082251141bf8381222600cc422866f0e060afc160895187f64b024a1d4770105211620b893f127a25bc4b6884511d2016409c843c91874d0408a81c500f248f4322841701064f5c49e896d112223a49d681f1087a0c7c12f852b027e45b48f28065268504c603c811524564d0491e864501063ecc9a7896927ae46ac0af9247026121e643c839306df24cc4654115a41e045404191ab007a06460348080822b483c03c923d0c8a04540c888ef124e25149078079268219bc0e6808300f21c9c386921b249609ec9d0419181064fbc927806900f2)))) (q (q (ReplayFast.packedGroup 6 0x79a91ac88b127e19ca919c8e704ee076a914c2e52511092612481e2a44f00ec4ac521b8c5207649788136a427511c10181e912a2079a8b9c63d03d125be8b9919d12de44fc23180e5254125be4b7925d242301a4a2d520d8c7a079a905c24103cd478e20882b692df45cc8ce91e323b6117422a846308ca4a4494b92a1254600dc4b788eb25f6222c9c2924b08e644fc0ac821b0482248492b5209807e078a8f1d1e323cf115494b51e3807a064492e845d252211949518463254245cc8ce805d0c8a12fc9d788f1273e51dc03392050bc64a24a0c92a900ba1f3448451e180ca12da8b9d173235b1174948517392b211542328463252e4a8c950864522e545a68b488dca357006c09651a98e1a4a9a8bad27105024bda8b9c03b227e1c9488745758c8e4be225bc03f010112c62588575096d45be37e916911d2006ca2e516b8ca6018c13084bd241d45a632980630dfa521c0f8514f8d961d0a88cc61b2952492a88ac28b2355443e994924a9f630ff41aa442b8c8a24fc49e92fb27124e1426a93ae800f001c034842b1f624c2c8b551098a060b6c0954fb18856001c034805901020034020803b22d24384078916523ca45cc90d8fb108ca45ba7d8c64b0e1e186c92588dd25f64e2449f93af0cde01848a781a702ae45d41a187cb22cd147e332851e8de31dc4309451f869e147a215c465000e01a402c945b0856039488a442b8856001c034945b27de3ec402e8059097e19149d79389127a039499780810de24464020870f221e186c8844f3d847a1a3e347845688570164215800700d23ec422e8f3d01d648728b8c3f5082545b644f88b29e7b017425f8645275e4e2449e916d1e7a4acc3e992269e7b1ca479e516d8c8a4ebc9c4893d22da1ca42ef516da8b64f128b1c7290e1e4882215cfb100ba016425f800700d21174a2d842b01ca1bc488791150c8a4ebc9c4893d0e1e186c3e9866ea22f0b3418951118cca080a884c7c70cdd3ec622a800700b201a4a2d91e09f4b085c3094fa3927e19ba79ed21d0fa64852293c52708652426322861b280d1bc603491e528b6445a22bc08b043101e6974866e800f1bc48b18059000e115c8b5865300f24594232845d22de45a439492b3127e24f497d86fd2712492c328843d21c2242409f914e929f197491a4457a2ca115c035844d22de45a4323872928264aca378c00700b2253c232805901d6001c3788059243a10d49ea46f1800e0164378894f81d6481a378c059000e11542329219247e45b49b092cd0dfa24f495986f086834b849ca40858caa18ac3978686800f016404287bf000e3cec79e916308aa45ac03c865308ca11748b791690fa6459c208838106fe3e948a7894f1f46486c1a09445228600dc9c288dd0dfa4e24a5a93ac8683453c3df841106fe0c7c1c082cd0ca63cf479d90e124964d2446e85310dfa45d40fa865d068209644a182b70e660f4412a86930e01253e23f894f21c13e963df841128c61f1c8ba4fa38c361efc46f87252351253e239847d02b2091c8b8400788ca02143df8059000e12fc02e894f1f463e949088645275e1174905861b01ca442439287d30f8e46a4904921308e610441bf949302b1253e02c84bf0f7e25bc47588ed25f624147d8845d246e039488a803b28b6004c00a894f24a2091c0ac80b108e6062c8d680370852140c2af85d3036e139438182c09f63016425f87bf222210447d8837ea35323b448288eb25f6109c27285030ba6157a888d11112de23c49cf88eb25f6017425f91a90bc6117421592270076516c30d801523c64e1421380370a0651bc8d351e388e611f4a028158a3531f4c8ef5111897e019c422800d02ae3ec618f924e800f483402c808523ce001c22a923e800f1bc43df84551f5e3ec48f187d3245210449228007235251148f040078c8e016c07f8037000e4444a0b938511ba1bf432851e79212479a916c47d2709483622a920ca3cf11548f0c0e522211bc622a93fa810b119402c8455010a3cec79e916322de45ac9b0845d00f245a430d940b24964384484937d229e24f437e93890bc624948b3917508221f7c1bf94b50701021622a805908ba021420b84bf00ba50840e2936112de23ac47880e525f64e7c3789237222a00ec484945b23ce004c00a894f24a2091c0ac80b108e6062c8d6803701fe4e3c4238625017e49540fa831f064648b420887e506fd253e23e8621084e4e3c281803728de46b2378c4bf00ba50844b79389127a23c49cf88ed129e4d84a0e9425121247849208411246648e412382c1056e1c0c39982590cde48ec2f086f0a84b12fc02e942112de4e2449e80e526c248cc8875421a422482c322861b275e4e2449e937ca487174c0dd5241a44e48ce30d937c810b48fc90692330c8e016c042861b2452104407291111212516c9be91e3127e24f44a492fb0dfa49140fa8259056e0afc10d82470e06490423e86b3270a1fcc01b9243283246a2922c31f06560dfc3ef9244a3c3016c04285e323c1505e239847d02b2091c9204007882a016c0e28006810b186c33a893f127a4beca0b924b00ce516c042541f8b4a2002a0ec6170e3619baa0dc0672799505e02d86fd2712178c4b791e2a82b197c9865413927e4bec925945b21c1504602f85e2a8174bec49f937ca80b091c9175403919621c291ec05b2479) (q (ReplayFast.packedGroup 6 0x25bc86d80990466442492e8055009214f408081e9255218543e68130918725bc86d80990466442492e805502ba476c02488c2a22b25bc86d80990466442492e8055001201c40369297240a4454951815d2616476c461c1e90a7a185495487cd11854456119806d240a0024318930b03d144260379114847f08fc94449238c0e1e4217ec1372212076a119d19d12de436c070913f0466039c93882350316010c07492a1262e4a44017907f20fa17740dd81c107f2103c1d98103124604a409392a90a060b6c17e8625026e48cc92b5317a33a25bc86d80e9284146b6462889b04590af602281e68467476c4b790db27aa476c8d692a3280e49c44b790db005608cc92e919d00a2026407080e9227e4a8420885dd0e72070422c929109de186c23980af271e0af446e82590dfa4b02953d38f2846237a923c543261946b64b790db233a11848d651a9809250124b3c503026d22661d9861f8ea60b62250c20312a2511a1a6c63d009a10ca1a4c08d113108ce4b790db233a08cc0739270867308641d9423fa40a25bc0b090da8467467404c827b0cc225bc86d907f20fa038489f80e925421ce4250920500e6213498b9289069a0d240b1824523b60af411a933e8273181c2fb8790820b0404184812c8133041489f92a706724a8c320896f21b6026402b9297089e4a84387910f08924a4204cc96f21b6041489f833925464a9c07780e101da4a848ce92710e1a026449e81388133026490292a706724a8c32086fd109e4cc418f82790ca2497204cc96f21b6041489f8339254641fc83e80530132495c0ae8161261603bc07080ed23b64a24950919d24e201242ee8411037e07a40f1823f06f20e040d4861504660c7c3df83b303e60cdc92e453d80920c4491f4539861607a209cd2a706724a8c32092b3283102664b790db020a44fc95383392546190430e80ef2542113c94b8967082e070c0298029127e24f44459389124210f409c8099108d081629e85390b110416082896f21b6013c0298051240a4ff48ce410586724a8c08292570c3a491c1029297254e19044b790db23524a8438780e90ce6467449f893d00e2222c37e892103b6086c16d830723b605740b181a5240a4a249df861f26f946a6102844f252d12864b790db02ba05848ed92890316124e2ee841103810416102929712de436c082919d01d20c3e22792a0820b04148ed8205252e01c49dc81a592de436c0ae93ac820b081494b81a5233a011420f81cb00e20224012810520fe41f48d492a127720224a4f81ab0942124a0d2c30f034a49c2187c96f01ce436a0d2d07f20fa09040c58235060e0c3c17e930b0766481420481a503714f1613392c0a48f081494b896f21b6009c016802f0056495c94891db088e4a848d4c96f21b603a4079919d24e2062c12093d0840b25bc86d8057254e0ce4951864120f6081402380432522476c30d91a90ce6057492351a9867246a4951537d84b24b0492e420592de436c02b92a706724a8c320937d233a25b44aa925d11d623bc4458945284a039c938820524ae187449081db0ce619d410d836b0e064f12102d2a706724a8c320907f20fa09040f382050c2a18ec94486750fa24aa2a12d19d12de436ca1291aca827186ca09542592de436c017941988b24a429bec08912de436c9be802d005e00ac92b929123b6062ca4f93d1093a090495080f324e14df69be92912832508622c92a0a83325bc86d8057254e0ce4951874b0c2a18740799257241649c23a5c6410e1e12f43a5537da54e0ce495186410c364df497d9417927e259a9bec08906724a8c30d938f08e6527c8ed83392546186c4b790db00ae4a9c320907b02ba491c4b3433992de436c19c927101e64df2a09c137271e1654278848d11ee246aa00c64d2801502e0c593d0a80f25bc86d80e72339501631893fb861207a2313c2e70c4d4fe6314938ea7ab058c94446278c4e076a9e2c5e725110ce619c937d88c24a8219cc96f21b60ce4077913e8d2f11b434b535f859a0d52285c0ef25410ce6230833886b301b41ac4339a54225bc86d833926be4974285937ca6bf25bc86d935f26fb03a48ce535fa51202249af937ca75b068c902535fa54e19344b790db00aa12f49d7935f11e248149cf81a300da50f40f853618346484603693b8a41f09649074339882225bc86d92a126c241fc83e80e9233a022490892050fce068c036837f0702035419f8339257d4d869b0937d88a64a5a9b0d2a712de436c02b864b097a4ebc07488f1056e46749cf82590a1607c492e532f8fce1a1a994c15d24094c2e4b790db02c20574944830923b508fe11f830303c549563338202a4a308cc1d9521192de436c83f907d02ba476c3f39444a3cf174c0e051ad81d24a82124c15d23b50816124824103ce4f842fa85f705ee081413880130402086419e83b284930c0c124496fa3ce25bc32291ac92df25bc8d6c465254525be4b79271235a4844034806524ba467496686fd127a4be492a5211a35a49444b7927108c61174950929125f2484449e925d0dfa018c91e81f127f2467297cc7290ce54946928925588c64a82928d13f12de03c4938524f807e079a3a5c74b275d49169c792e90ce548464b792710e52443c908913ea35b186c8d652419216247291fc63b03d148ee03484b6a4730f4496b52378c62) (ReplayFast.packedGroup 6 0x52347898f1900721cd4790871d0c8a523e91a89208e6b15e42c3841d096a088c51e948d1e2611f439a8f1ca91b05dc111947e8e6b1cd43908a4ea90717ec0bb9483044a521e51e947f813a2652a3acf251e5251d4a3f548383ce3c0aa3fcf291e4a185c1cd83ad04a63c2c0bd83a302fa3c1c1488261145e088c78181cb004a107c78c947d80c62622517c17b02fa28bc5168024a8eb190430b870302f605f40e680250ce624f49c49474a8f3088c7815475883e3c644aa92e71df5066e09e819a923f16ac1ea891ea8e30c2c0f2546f8142061aa34c6b70d86184aa33c4d10b1e02840c389172889518e1ed85b328524bf43b8943ea8bf22fc469545d839e073414754578b2642e2a28c147029a009223ac5bd02de164c4634311862211d2a27c2150529513620e84210959512e28c855ea88b163c954543f8d821ad4309543b8ef21e1c30954358c0217d43c854338d8e12d2a18c593285d08c60558194845708c41c3822aa85f0f0c04d8186a85b16b43be942892ef165c3b387fb12ee509aa15c68d08e150a61ed8804a84f13c428945e38b36178c99153178b664c5a14ec3b9053a509a23ac63b03d50a5e2b684750a210a4e14b83a10525509e105822ca84b1a6497e54238d8e12b2a10c4f1119550663cc92c4a80f1bbc13654058b4a4bf24c2c6ef130a20529fec66504014f563b382f0821713f408553ad879e4bf29d1c06f03fd4ae631b81e6915b09b445684cc924718cc49186d8a35b082c8d641a1902a4ae40d05383a68209b29bec63703c94dee45888bd06594d0644288aaa5bf4c8c96f8188a67f228495a8188a66718ec31b8808a663082c150822ca6531ad49b453238d52166c3fd531787b64bf2985c85711f54a9e44e88b7254d4af61c7821d05dd4aa6234848ca54f08b41c782f0a5471dfc40252a18ad2144a94bc1f7279d1ae636286b90c25495e1ec9256a5231df4944c3d924e31694402525d917e220292bc5a522d148a63308200a40b21ec48751e9849a478e31b81e8a3b70e7c18b519d88d213328bac06f004945a636492fca27f23d42465115a63e133286dc65d0f6542f63cd87a51d3d42e60888184a15b0e8412750a78ad6123283fc90b0a1d41f628c8588a0f704fc198421f843e0bca171c2e3118925ee171822e92df0ef42ca80a1120704640c448ad915a240a48bc8f710ed233648b8986918723344bd48b38c7607923ecc4710b11178e4bc88f70919142e432886a86df01240f143498c62079219fcd371c9202845d9430f813e030c14f819f26f60a36431888280a7014c146806300c2429a146c053217a017c856405380a6015402b91e8849318c49274193808604bc0bb81930b1108fe03692bc8467194c0f842058f221e2c166949a835b13c41b7413182060b62084c1a300da4c8a04cc26d115222ca015c02b061e08cc038809912de436c07780f322ea44fa015c96f21b600ac92b802d013208cc0d68205111207640ed821b05b6042495080ef01e644fc93883070502476c8f1922882134a5c0d6896f21b600ac92b802d040a22240ec821b127a0264119910924ba194c23092a3026204243394205a52e0264119910924ba4e24329896f21b6015437e81f104b223a421e9331027e48120d6c02b24ae18a430e929108b64a8a0d2c4db09c24a9a098c02b24ae18744b790db005a0264119910924ba015438187390ce649c449f893d11161bf40ec829f25810426154927105020aea015d11512de436c04c82332212497402a802b252e197c986810923b614f4954845325461864224844f0a8615542a692912542481409888dd0dfa1f642f1831f25124c2c1be413192de436c0178543240a026483f907d24964e3c89f847306920584102928903260c240954109a22a00ac94b80990cbe4c344b790db0a864ca2015d115013208cc884925d12de436c83f907d02624a8c318823f23b600ac46181090492481414682f706160c0c954850b03ce06942fb9291083a4edc1d981ad067e05420d2c96f21b6194c02a823311ba1bf49c488e9087a0c7c29581a502b5142e4b790db005608cc005804d0a164a42146c8c312de436c11f91db005604c49518631222a0264119910924ba07a4005804d008a4a4414692a90a1745a42fb428da27e026432a896f21b61f8c34387350a1509264b790db047e0922084c8c312de436c11f91db02624a8c31880990caa08cc88a81cb20fe41f400681e905ee0c2c18193290046006c08487590c261a4c1d9828d035a037a461c96f21b608fc9ea91da8bef14349d1423f82624a8c04c91150466442492e8049280a08fc080865312de436c02a82330346510498a852b063e4e0a098d11512de436c04c82332212497402a8131251208fc0b191db0a7a068c98a92a9063e1f449a04131813208cc884925d0ca644544b790db00aa04c49858309061648148ed92a9034a18642fb933312de436c04c823322124974329911500aa41ec85c9291009a079c06d93b9050248e2098c0990466442492e865312de436c02a907b1186481409891db034a4674954863b0fca07a41be804d063e4a44328861b2171467690280990466442492e865312de436c02a907b0c3217dc0f4804d27d24a4418f90b90ca117de30c896f21b6194c02a809920f617d42fb863d2522143485c92d303e21c0c9d94131a22a))) (q (ReplayFast.packedGroup 6 0x93ca7ec58702ee15e40be80b70162011c25654f7a9da3c94267858702f615e40be804529ee53b479294fd1eb253fc0758ff6a9ff01140bb817d29fd53f6a768f25008a05dc0be94fd1fee53fe12080b0a9fb01940798eeaa9f73d64a7cc0e91dd553de99e84ad277553b6a7680ef1dd553be13c94eea9db0394a768f58a9eb172c0cf54f380e229d2a78c6170ce553be0be817900de037aa76c06525cd53ae9f28cb4a9d3208c67554e78522036aa72cfef20be50047e54f9f82821e947cf54e3a9c2130425f904ea4ab01dc92a4efb9df6538c07080e51dc5538e75c80e91e393bee75e8efb01de3d42a70c5870afa15e42c18f51267612f47a6547f82ee05e40dc53e98fca2012796c17702f206ea790c47b11951f76345866107460ea431587dd010a4e943d483549e074fa47818f211d7251fc7964f21a7d23c0c0bb817901e203b47908ee2a7d33c0c020806528fe4fa477d80f11ea14fa607180eb1e393c0e0208f0b1e063d0407293e8a9bf2fec0638c3a9e0701947814041a8fe010291ac61d2469537604e8c6892ef045c4bb54618d165182020d4df00824b9ca6e80eb1df55376a6e94dea9a70eb41d194d2a9bf3c7402080e325ce3d42a6ec0f10081536e34586550e5e1bdaa6cd2e726751f760e687dca9af397c4118e14837b05dc0bc81bc8fbb18ac1d485830d16021430987e30fba1d62a6ac7711009534e1488a749e2700a40178f12a9a31f8c34354cb852a080aa64c373062d1bfe37f81f08623012418854c78022184aa62c6550ded530e3e38ef6a97f04446ab54bd8cbe1bdaa5dc44f204152d69738f3aa963181c36e54af8cc21bdaa54c5412619529602b843ca93f1a2c9d2543da87a07ba9f4d47f1fdd08de0bd81790a86054a020d3e91fe608dca4d80271e16161c0bb8579293e010401f803d28fe3f9c7d48f691fde12bc925847f11ce09dc0ed811116a1527e7818f0aa937186c30e8fe7009a3ea2781cecf02ee05e40778f211fdd08dea3f93e91fe63c2c11b83ad02f60e6c0be8fef293600940e581cd0bfa182c1268fbd0c8e527c22e8f02a93f3fbc78585870af23f9c257910f0e061b62a4dd3e9083a107ca4ac08108cd4fa69f48f0aa9271f8434354918efa2012a46c31f11d152264fc809b131d520e0bd817d291151e61338d74a8eb17fc36e53e988c211947f78f0381de3b3a385c80b200508de11b8f031e161c2c7f380411d9e11640778fee8e173c0c7858ff7046e0e6c1d682530b0e15e42128485096a1c2c1138fa900923da421281770af2160c9f481e50c763ffc294850d1b6a04445d153e980923da401f8ecf02f605dc0bc815d02c63e1c7f093e902a60dc42a881bc8e1715e42c38425096a3c0c7858ff707360eb4129870a9e073c0c79280e325ce3d6282dd47f20b53c1e9738ebc9e070e6c1d68253046e3c1ca3a8f0325ce038c75e54759e0651d4a3c947f82ee05e47905479808203c481354758af2161c02084b5044a1c2a790c5dd03753c0e0138eb9008200fc78994791e0651d42328f20a8eb24844469337245a118c78e4f2d81da03cc78e4f0781da4b9c0738efa94c712149c74a399e9a28e47e34a3f82fa05e451cc28b01bd25364a69337271d28be517804d00823b22517ced9007e3eb24e5c34327d11cd606a8ebc8e171214634423787360eb41298735046e0e6c1d6825302f60e8c2bc817d14c628fca3c8a3913960a440e68025145e3c1c794870b149e51d479092fd14b6202c40b87f31e6229543ea8f2c9e0f05dca3f4a2fa8f205dc4ca809d1e49272ea3c817d02f228bc4e5907504c603547ac49cb945e05f40bc80df02f605f478381cd004a10744e55479a90651e47924a3f94c608dc1cd83ad04a6161c0bd83a30af205f425a841d004a07341488a751e0e28bca418a3f1e49520e11082251f713c1e783826304be3f5a783c5870afa15e42c18f3f04c24cea53ac17d02f2037a531c23707360eb4129858702f60e8c2bc817d02f23fdc7858ffb1f5229d411384b5083a00940e682911f7a28bc13380df1e8108de1cd83ad04a6161c0bd857902fa08dc7fb8f0b14c63ea41138a75290612d253acfa9044e05ec0be8a39090a520c7f34a639e163fdc1cd83ad04a6161c0bd81770af205f40e5933d004a12d47f38485147a026c4d24a3f9e0e3bec781825f044628ba39ac17b02fa523211bc23707360eb4129873502f605f451f8223044a3c0c0e58025044a05f40bd82231e064cf42bc8587096a3c1c1d683a325ce0a3c77d8a7504be1aa45314a759e0e0eb41cd83a30af20a3c77d825f25fa29d2a46c1e7039617ec0124a3f87360eb41298735046e52342bc8587096a4b9c51f4a3982f605f451c8a3d00492906520848108fa3c4a520cf1d090a409a51fc3ad02f60e8c0be8179051e28bc4e58025147e271ca488a38939705e45208a3d139652460668f49090a3beaa46c39b075a094c0bd817d290710744fc80249e334b9c147423787360eb4129817b02fa3c9411b802503963ee411089f8846f0e6c1d682530e6a3f4c792817d02f2107420f9031209600cc32980631e323ee4110862903b208dc4444f198bf6079a11bc6fd046e07c4a1e8f588e6b161c0bd857902fa0734012841d0bf612d439a8f251e32079c7dc4f1982ee0884a4347358af2161c20e84b5083e520c1118623147a) (q (ReplayFast.packedGroup 6 0x3b7c7718eef22d63b2a262c17702fa02c4205c6cb016509de263903e82db01c497340838816020c8048f028107020c262816d01e640fa0b6cf0302da28e479b84c482db13140388f36810705b4041827708b63c4a13bc44b0816020c016802f1e4a09dc7d64f258896102c37dc17702fa3cd2041c40b08963c0c83380831e06131437d8f3702f23c2e03793b88df70eb41d181790522036c79b40839e061314225816d0c561a2c3978f0b0daa1b5c251824b0106112c25186550e5e1a2c37d82591e4a0a2c79bc0f31ee13c9622584a308e6015c0798fcb2a0208cc96a93f8810701ec07980829e17112c781840b02ee05f405986d301611c2e225817702fa02cc05884730436092c7d486291e4913167a88fef08163cdc7f5816d098a195c7ae9482898b3c0c0b6845b1fce00bc1d683a302f213143858f0b1e8201bca7380170032112c315839b0af21a2c397861326d21d3c36a86d71ffe11cc10d824b0c4a3c947d4470b9e063d4438544c59ea23fbc79b8feb098a3d7680180e91e8201bc0368fbd124e3e1a7a8c46102d93cde7a880711e823c2e205844b01c23c2c07490671fdd102e79b840b1fd600247a8c04102da1144385cfef01d228e47a0440b801201040218f371ed2112c0b6805702c63f8420594db1f7a3feca69896d1e81102e205870a9e6f00240b683ad07463cdc32d8f512996002451c80409ea305b479b865b1e9b51642254f379e6e112c0b694db0012534c0738f3e9e6f3cdc225816d08c2536c0f6800929a6039c7a68f5122d63d727c5c62b0e9e1f543c5943f0d0d3cde229816c9e3311cc10d80b69397072c022802482db05b478189cb1fe528fe12580450161272e0bc89cb0012039c9dc8f549397112c079906720ad111e023827789524eea0b6c27702da3c0c51f8f37088e3c6420f84350dfe011ca5d9026888f3c0c0b68a3f083e111c37f8047008601147f390350e22272a223cf0302da09dc51f8f3702f605f47c5933d088e016482f8fef1f9618747d74f8ba5ce3f9c0738f489e6f112ca808009277528fe13b816d1e06112c51f800900e2419c7c54a3f947e09dc0b68f371e3341d478c92e71ee13c6622583ad07463c6283ac44b075a0e8c7f78f199e3241d279bca3f0c3609dc0b68f37089e3fba804d06708953cde97380e71e7e3cdc7d7c055131128fe13b816d147e01dc1d683a325ce0a5492a4a3f80ee28fc2278f8b9fde3dc60738f509e6f161c2be85790b0653624e5c1791f5a3dc430e90350c8219cc49f888b26fe057480489cb1f1528e60bc93b884ef09dc00480f3098b03a4992427784ee3c0c262844b02ee05f407980b11f5e4bc4a0944c5a7763c0a13bc16d1e06112c017802d08921f747d6416d9e0613140b68277004e00bc0799503089509de03d844b02ee05f451c80f30166419c0588f370436092c473827701053cde23993852a013cd612580b09473112c00480431e6a523c2398a3925f64e1407995009e6b01140218009043628e4445892101ce52d251cca3902f605e447580e72936191421e852b25ce054c79a815d1e6d526e9738f4c947305f40bc805700aa014451c548f82ee02da0b6c16d1fd5504e23984a9270a3f9a7d7c44b0436092c4908fa882db015c225817702fa53fc225817702fa05b405980b108e612a410d824b1fce4e147d488e704ef09dc490416d8c8a025c0b68177008e0114a4d8fe71f523ebc05b821b124222244469389266e4ebc21e938f08d2170426a94129f5f011c7f3949b0c8a112c23984a3271e3fbc46e842b27124acc26d93ae898b3c0c03d844b1f5e3fac7fd8057291e009c262548f82ee05f405990670952119a262c645012e112c0b68177008e0114a4d8fe71f521d2c7f784a3016e086c4908889111a4e2499b84c49f5f112c2c3857d0af2160c07380f31f5e523c99d905f29fa419a9c5c92127164ebaa47c645089605dc38895052a024eec05b8027008e011410d8fad0c3a523aa82c64500ae025c0b6802f26ce24fc49e92fb271213169d7843d098a130ca094faf889605dc827903f0946419c77580b7004e0114810821b1f5e4d9c99c8920aa074eeca80c4a30952409aa7fc027005e00b47f38fa90952092c05c54fd80124b9aa7dc473270941d6345865f0e621bea3eec04520e91c2e3ee870b1ff51f763f380848403196c8f2827b003201cc3ee8200a9f301347fb54f7a9de3af2a76c70d1d2552164118e80a5732084740520f9096521283ac6370496079a833c4a32775416e39d862b0db1412e0bd817d0c12182c01250318cba1bea7fbc24325713f4e01e81289f7301b497342fda5f6222c17e45398c7614e27acc0391e4b4fe4473827703b1112e225905a9dd7011c24e93ba8c9b0eb41cd817702fa02cc05b8045049d112e225845d0c99112e22594fa8dff05ec0be81cd00ee0092326c4cf0af2161c256844b1eb253b479293bb007653e2225d4f71f7253b479284cf0b0e15e40be817929fe3fdca7e821b209601c422580d5206212b412c828104f200e431493bb20ea3f4c01d864d1dd6015437f81d8a0974b9c0378fd329fe3fdc0bc904b0502036a825d04b0ca6018c0bc9075097a483c06d444ba9da3c94023841d099e53fc7fb94fd02f605f40bc807101aa009414082b120ea112c833870f144153fea7b94ed1e4a133c1d6839b0536) (ReplayFast.packedGroup 6 0xe8c3318ef70cce0ea4762835b1e0e3b2c1958eef075a0e8c05e826705320bf66b286e51ac108064058eee832705b477382011dde1904225817b02ee05f42238ee30e1e1f540c98ef30c3219cc49f888b05fa3b6420e863506223b2419f849b004a412c4d98a4d0e561b622bec16d1dce19040be817903e209641338734867f1c3c3208673127a1bf4004804f0e963b7c37f80711d96225c75e4311810653e422542fd82da3b9c38786410c3219cc49f92fb08960bf48878ec91d721c2c37d419382da3b9c77786411dc61c3c3ea833f1db2186c88792b31d7224fc97d888b06223b2401c896703250c460bb817d0622011476080b9006e53ea0c9c16d1dce186c1d8858702f615f42c18039026e076c16d8193022e3b0219fc44b0c6605b47738eef0c823b8c38787d50a420cfa3eac16d1dce020c2258243006248d4764433f9dc63bbc0bb84491dbe12f469b8bb3067e1cae254809b1d710cfe0bb8433067e011c75c444782da3b9c1008eef0c82020c2258447048600c4764888b0c3a505a223c2011dde258422388ef128a1f52223c44b04023bbc395816d1dce1f6c97d84510db2181c32081790f7e1f4c3e38ed31dee529c3d987b51d8a14ac2a08345088e10f476f4961889605b47738eef0fb64bec22886db073615e44b088048e17009c024870a92c3112c777872b02da3b9c3ed92fb08a21b6430386db1116190422c8ed90e1a258476483111d8200dc9699385022e25b43bf8cee92db05dc0f58d0d170601140508eb892c305b4773861b007204dc0ed850305b61e443eb892190163bda24dc0270096076c1758ec088a3126c22847db927e1f560b68ee70c821c3495984591db11cae0b68ee70c82112c30a86350c6e18cc76c8ec91de60bf449f870d25650bf601c872b1d8205dc17e470b8bee3b0228fd31903e1114676c847309464e140198eb8806305b477380830896086c12382431d723b24018892084034c6c22541f3864607ca0b6c16d0caa3d320b6c16d0fb6195c2258933010505b62288eef04023b2c0b68edf0896020c39d857d07460ea42c1817d02f23bdc28f80d700da3b141ad8549065614c43728e008a3f08040b68fb91dee3b2c76f857d07460ea42c18ec506b6152419585311bdd1146777816d1dbe080476583ad07463af414c8267098e31fa100c16d1dbe112c041873b073615e4a7782010cb624cc75e8eef098e334440588191dee33543ea880482db112c041873b02da53bc1008ebd08a23bbc77184c10e2633420b6c4510cb2112c041873b1dc6147c0b68ebd09824c6c777451f82da3b8c765844b01061cec1d683a31d7a147c777829904ce1c4c6c1451f8cb23d32223c05f00c23f1a041c08308aa111a041c447083e020c22581771e063b3c227845308923b8c7738ed90e52186c28f86ff004e010c0228ec11d921cac77986330e1624fc9b386731dde190c34593a50e9e3bda385d2fb11164e1478c8f248a3f112476c84531dce3b3c2278ee30e523b2c323857525663af449e80710dfa147c32f94f3261a09642a181f100be3b1228fc07129a513164458920888f147c262844708ba118c4b0870b1fe6411482b896d25ce03ac7aa496d80d201947e7923d1ea92586004803b00811c2e385844b02ee05f479a8f028e173c0c22583ad02ee15f41d1858302fa02c4059821b08e61afc3858961009e01a403280671e7e0a3c8188549000e18747ac9021204e3f0c91e8f4892c305dc0be80b308e602c410d89610c363d649738f3692c34b9c79d470b9f523f9c01c870a8c4f018c4b644478a3e020c2258f031dbe3b9c313844708cd189e32280831e063b3c22c86271db11cae2fb82eb2465189e30d844b094605dc83380b7008a086c7648f25111624fc4b044c58a3e020c22586270e563c0c7678edf1dce3b2c03184c51dd61cc476c93771ddd1316395851f1e06112c233804709891cae781872b0895189e225862700d20104395c03b0989189e381851f0106112c0bb8f031dbe3b9c32286271dd6128c2628ed9016e0114959821b1d9224fc4458f248c4f3b9c76f8645039a112c0bd817702fa119c771841d0c6a011c2548025086602e4027806f0a46086c1258ebd1d823b2425f80352715147e041844b073615e423284611d9e3b7c771851f0e5e19f43428eef147212f40e68a1319a6202c40b8ef72652335228fc08308ca3b3c230844b0c56147c51c8655265e189a38bc65300c61bf49d981f08c4f1954225808308ca116c76c8f0302ee05f438b8a3f0c4d1c5e31594928a3f020c232845b1db211847718edf1d9e3c0c225862b039a196c3ee8f511da63d04313872b1dde1c5c25e8ae71f161534292851f1d82057c762472b8e9e1a2c9d28ed31d9e0e6c1d184130e56100c55d46279da63b2401c86290762161c0bd839b0afa0ea42c183151de6189c4469337026e17dc28181931d813d06225862b1e823d4632d932e9e8311940418ef708963c0c3ee84611dc63b3c7a08ed31d9e0e6c1d184130e561f242018e3c9e8311947698ec908c23b8c1cd83a90fc20c54779872b05ce325a79fcf41089605dc0be80b104963cfa7a0c5870afa15e42c18fd720be413c91e933a9e7f3cdc79d8f2511121bf4a0094e501d63cfa79dd02701d63d2279bc05901d63cea792c0390c520762789c17b02fa27f44ff80249473))))) (q (q (q (ReplayFast.packedGroup 6 0x136ca47549b89aa39eaa49c4e11cad523e7e780c51141149e27085950a4d520e3649316a8e35154228546fa58e4da2a33cd49112e3a32a2ccea710723a92a22c4db01f151063638806a87b1b2c127543387761142a14c81719d5505e0e892bca4eb121493a5413873e0c4aa02c7ef04260ecaa00c3d103be1e0418a53f9a00653d281fc5cb207d4b2e454826ea46702bc91948a1a596220a42ac85511414f7e1f7819ea78b05ec16792bea587034c96153c19c6e20ac71c48c391863ef2118c11f04614eee0e983129f5b030c1f78faca76701bc06c538b913e21da8a7c4e9229d4dfe9df80090f754dde0398202a437486c43f53718f160c5a99dc11b023e0092997c13306654ca621784b0a64b0f4c9e04fbd8b361aa47de53238a1a4b4a98cc68b049d4be602194b6a5e3025c2be52d5874e0e641d68fa4a5870344012520fa41e17da58ac315062e235e02481e690df059c43788d696232c4458a8612a583166c2cf8ba6a57b0b3c01252518f021fa291ec3d1257e4b641688612a46b22441f79382912701a444952338b62065290dc8651ea148363ee831aa4170a9c638446f8522419c14a446d88da11bc10c5175842a0a627d2d2d91f4a0eca85cc2a3054e33f2853c045246d41d602293d0a0cf01bca23504f8d0a1d1a825c2d1076540fe061819ea06b05040cc50319772114472850278bf217d43dc502187664b6410986129f970f447e55009998611445ac5003a7be333a7ffc3d105ee49427fdc04708653fce00d81569fdf0a8c64147558eaa184a7f5c06903fd3f9e10783d101064b0c1264fe1815e07027ebc42f09593f3e06285c9033d3f2e1278fc785ee0eca419c82f10663a8a7e1c12303293ef604f8fb989aa4aa27a0c6a91e813ec604f80f89f5b17140cf4f8b87ae02bc1294f87919e10127b8c3fd07653d76022920a9eb305042e2819c9eab0f4409180af03293d462cf942e9e9b184c7a481f906a51d763ae8936857f094412a820f057d3d263d487ab0c253d0604f822c9e7f043416183169e7709b445288ce9e6f0b347d84f3587a20ac40ef8f19841e093a783c6f30dea184a187c3ef061d3bde32394f0852f159414b4eeb8786519a771c3bd25793b7e32292f892c31e0c4b04ed98b724b1219fc641067d017e30c805e9da7133ca714ecf8cb65342765c057275d25de1e089769d931344a22419b8b8a066a762c5af28653af61df90b89d7301b4a204d6580aa4f1269bc03924350b2e0e482ca810f05d404348418392210260fc3c312d91bee1ea86fa8afb0f1c2be4a4d80724fe2119c063046517de01b85f6947f0f149914a398c6207a2499c65b126524960308924871718dc1c544478602111a1d1c639074528be026920c93970f3ca0249b38b6650a24b6c59d28dd259e2ce820728dd25861668123299125562cb8113078e0612490c7a90f5651a248dc3b9054e101244bc599285d11462ce84509127019414947db8aee06523ead37103391cd60cf828d01f51cae2e2813d03391c2e1548fb28dff11a42ca856e8df71dfc401466d85220a5404491748afb167c0c3454789c203e2293c0f910be218495d88f5214e067a252c6d3100d126e2e981be88a302740c34321864209a21c5c045049607aa19ac495094a1622199c33507160cca1c4c3891235111e081861e8877015496043a38096149a19fc61708750bf609e813f183d08de64382a3197108060bd817d139505b62a087b681bf1a2ca5e405f8c861f0c33a403182da3b9c225808300621ccc77786410e061f5402f87bf0fa61f343e38ed31de63bdc31994710e9e3b24498861d1d8219cc01a893f25f6222c0ed82db0f22140c29081371db1017e0b68ee70896020c1d1844b010600c43998eef1242037c0b68ee700621c0c2ef893d2712020c22587331dde017c76582011dbe2554a7b420180ee52a202fc16d1dce00c438185df127a1bf422580830e663bbc39e8ee303263b7c20f833f0afa05b4773844b010600c43998eef0c8205ec0be817900be016c7628ebd0a8e056c18f943c8327018c3a540df82da3b9c01887030bbe24f49c4808308961cf477187331dde037c77b86650cc63b2c76f84bd11bd037e041844b00621ccc100403182da3b9c0c9863f0c0608dc76f80df009e0bf422393d7127e24f401886fd27123b8c9d7833f097e3bbc75e86610cba01b47658ef727e63b12223c16d1dce112c04183a38c36187476c94f91d910bf60b68ee7032617d431f82fd0c3a18643368ec91de61f54a3887d31da50bf611b816d1dce037c76f81930c060bf40188ee3067e3bbc32e94c285fb013c31f889311d624fc9d7843d0ce60bf477784c70dd23af40f8806f1d95037e0b68ee70326520c22380df010608dc76f83a30c7e00c444988eb127e4ebc21e867505fa4b9c77784c71d79111e30d861d145d0bf6330865d1d963bdc3ce88e88063064c2ff85f502da3b9c22592fb1116114401886d881bf3b8c11b8edf01060e8c0c9948301be0bf21d1c06300ba53dc76540df82fa05e425e84bf1dde037c75e42fd804e08dc76f81930bfe17d431f816d1dce112c9d788eb25f6222c01886d908e64e142188ed881bf0a0406f423783260bf411b43118f3e24da17ec65f1dde0e8c3318ef70cce3b2c1d683a900e201d475e82991d8a0d6c133832b05f908de11b81930cbe) (q (ReplayFast.packedGroup 6 0x8ac0e98315073e55526bdd55707aa01fc48f880328821a646bd95492abf0f0c04d829f041640c4aaed38b045935ee03f955707aa20142c588030d32510448f832919fa35ec04d903110ee23dc7dc8d80aab707b41a95557aaae2d62137c3f1114a22ec1375557aaae0702aacc06d02a1555e1e48c8303760fe4209829b00fe33b40b783c72a92026c1058f5110e221dc44f822903a60c5416183f11189519e02393d0a80f1ef42a293bf8b9e06ba9c9c8231a953a364118d9080ff01fc0e04bc7a77e223600493d089eb0fc4063940680ff2d64a7e8bc70f121dfc1e4875b06520b6c641807f18e213d4a33809b0786082c14f887110ee21d44528863113e242c07c80f5045a08a4016862303b6223499b955101824e4c74640c18b320302aa8c47d14993a8e751939387e21b9c13644f581360f0c105829f288240c443b887510c6227c48580f9045a1a649d6858b1986336423e80c18226145a03fc3c906520b6c05e80c1018e02fcaa8829f041601fc73d881f1cf901fe04d83c307f25104818887710ea227c436890b045a08a434c862325fa15c42c581af026639ac0e1811302ca144c03f841b09ea4e4aaaac2bb08254e4e9c981daa9fb53f45ac53db878a28fc9ed8f40a9fb320caa494fd19da082c14f8f5110e2229466783f1280d53f6a7e8c82aaa7173c0a781aeaaa3031c69a46e98dd248d2aa7c89b10e20f0c04d9031045a4fe634c8806978f55249fc87890efe0f2419483f12a9e31545e3903f10fe2194a334bc7978e207c5e45467912e519c40f8e8eaa9f2d64a2083f1206221c495d903f17c140c61e1889720614fe6aa487891b122dd444b887125762ff41f993f8aa9b102488d554b8f3a13c40a08536aa930ca46385547854a0a7c6a4432190fe220c45888a90641544e43d9512aa8b05bc43c554390ee227c115554181de426aa9ec87107e24aec81f4e37a85233b22a3cc83053e31c2194c3292a7a26cc19485470efe5504a5d45478a8e550471b83290efe207c71c55418652520ca9e553f818e03e2a9ec547038154ee33287e8aa7312342b68512a55f13c43eac5c50fa903f695780fcaa6f48a4a9ac50b02d5545e2cc9516a9cf516c01d94e6aa674c5c0e055318cfa1d0aa97c5990776545e0898184a9a30194034828ea993207c71b42ff874e0bfc12754c7a9a232d27f7cfef196942b636490ad0825151e19495170a8e0abc107837729921b242b9cceb103e33a22a3c329123e33641e884a519861654a8b8371194a320c50c835d080e1044796828903762d64089809d030621dc43a886310da059c099813f19c2173c0d780bd0ae633a4a8785468ae71b24a9793ad298e15cc32f865d0a9154be36493a30cfa531ea2c83d110065324a9787790426531a144c7eb07a216cc4d99317061a0bec1448194aa5f0f44252931710060c2c108552d861a065211dc3d105ee08eaa95c113284d54a6219834d008e0932a64c3d12992200aa8bc3d12a2e549e1fb82af0825549630186090ded0c061e884a50fd60c02a90c011004604a2a8bcc8306520f442528cc32a420ad4674951709c20a6c48f8cd90b2a06c45ac809d0226060ca91c87710c653f407c54f78efe1bec34c872d091a19ac2b594f70fd1545e15a8ce90652545c40f8ceaaa43320c1e8841307ea0fe40dd8ca5200626cc98b877f0d92543ca86551fa8ee00f400a8128860305dc2d989b3262e1af41238fb706020652a8bc77f136606eaa82c6610df151661e887870d9e200a9fece05103e381a9f1c65b0d0d315662a881f18ad4e8e3648740a45302740c14329aa0a0ca41fb939ca3170f1c2285179aa2e220249ac3c712690c9e8bc832722a10ca69f18cb52a0a101ca8283f5065248a49fe93a303fe01cc1fa83f9194a400c5f0813b22c2202c8af4329aa0a0fd4652950507f2547ca8583f507be0e7c6768c8320062f8481f81710b96205c43f888519d6261c09d80db065245443fbc55502a90ca6a90826104b62054192832922aa463445894590fee426c8c580f30e62461aa90d17d22a60c940aa85452301547e20495049bff381c3cc8dfeaa3b53645f0551b859a0d42a8cc13b22a5545e4368168aa0b4f8c65a8ced2a0a54561bb9428aa2725f43fd423b84760eca205c40b049954169f18cb52a0a0f442095511a132438c077917ea113426484480e52181543e1528ce8aa1b2f84675896b82760d9c8be896b23d93ffe1d3824c8fb70f447ff824106121f6a7aac5ad1ea902561d985850129542ea7f8cecaa1314042c45507a40a509aa82d4eb2a0733b4a80c2b529ff206467454fd818e333aa2cc3d100ce516404054fb902e38e2a2cc1dd28b153de3ca8814a597030c81f86e72596220aa79c06700ca06baa78c1f9052153be14a828f0cc201a4a2354e7802602ca997c8bb10d14afe1ff92be9e6b1b1479a432f826606ba137c26f071e09a413580bd10164cbc0d7426f865a0cbc099880b035e02f413754e58f5a053c1aa54e382760cc27e1c5ad1f8553662e59378866704fc3d28332a8b300f4189483390665162a69c365194953461b68ceaa997227c44153838dce4e0aa64c30b049d530e1ea94408d671b2437d46b1840e06022f0c6b30bc21ac2a5dc823104e3a8a9ddd3bb045152de4118ea6a96b1dfc4d954a9812e027c0ca85b11cc1529e3658250a91f) (ReplayFast.packedGroup 6 0x9496182150129127e16683d307f605dca2994fd1c6d0cce1fd81cd28ba068ca8d41fba9ee32d20f0c14b252d06ae0d594f726d506ae9ce94f72a1a01fc19481fb05860e9c0f08d4d1c1238ec1f082a7037e0d9473f891b119e235445d886303560a3c0f68333065a3a7409993be83570ca46a6807f017a06ac9c982cf07560744239823115ae4b0a0f0c1fb29ee4e74a86849f0f0238dc03f81bf05a2501c03f86f5059e0b440e88f070d0207849618ab083c3047c0f083188f03127ca7b81fb074e4e7471b807f0522234c237449fa9ee38dc03f81fb29ee0b443c0849f03f61d6c03f83a729ee06fc9ce950d06520a5440e82cf03a2347c55a8e1f258608c470a88c3147d234e33d953a83f74e74a7b950d07a605dc03f832903f62c745908d4d1c1238ec1f083b9054e06fc1b28fe312360ecc46888d3041222744368ea3223652a4086811f02364b0c8be80e102d51dd6039829283f753dc71b94f72a1a01fc0fd877524a21834a03c5fb093d494619494f72a1a06fc9ce81fb07a60c5c3ba807f0236047c18a81cb25861bd458a85f90d022ac6a0392508eeb0f4c18a8317023e0ca462392370e8107eea7b807f0f021dd40fd849f9562127c7834ab1903a2ac20fdd50d29ee06fc03f83d3273a05dca29832903f6127e40e8ab483f755343ba878107a6184c33d87410e8e1b74251849f0462065408d92c3289e0a4c0fd8024a73b53dc9ce807eaa9b073c0e68290aa93498c90a822722353c2e14a8f0b0521551e189822b03cd54b603293b88e6b172c39a55118c6e1b5aa86d4f70381542e3d28814a9fb0b343c087751e99514e3f79452a9f74ff4039828ea9ef01fca72c3c9262553261f58fcea0971fb482554c78086011418c54b798e20aa467453fd852a0a3c9e0c661288d49661ea92a2906720cc9e08e3a911b223497b4f71a7762da404e8d2a8cef19dc2724e379ee24962347d45b0076004c058407fa96e06fc71b93fd02ee0ca41ea87eb00fe531c16683fd0d1e0eca844d0892a220384074911c8d1f16cc1ea931713661a3ca9654c780fe52dc71b93fd296a0dfaa5bce3707aa1fac03f8329080e3cb49fe85b3262e26cc18682fb2abe06529fec3291c6e247c641854707aa31c41058b592a9e22949e3c4f5199d4eee04d93c6865f02f4197539392d63982118c5b107a608c292cd4b71c7538dea7e8e37036253aa874d47728b6065271bc07f037e0ddc71b507b8f3a41ea85cc4fd0b113a364408d6d90da059a6a4c3fd29c92b5e0bb92c70b622b5a5fec22b057a0c4a136cbfd29b2358a115c3130c760c5a03fcd4900fe26cc3bf8d6d297601fc1e98d49288235b41f3826d13661dfc98b8699065208ac85c8e8d2726082c48d88cf11a2229444e84f5053a027c72350b98efe531a6b6c07f13661dfc1368e39299209b4194807f045635b468f820b07a6510470a8fb11c3d35261368d4927ca38ea7d8c3f1018e1bbc2e384d508d222b27b8c81d29f53a8e1e9809703164eea6a4c26d18af207465a4c55859a3dc2619c973207d08ae85c822b1ad91ba610586e893d3027c07c84d5199d25ae26a8fb084db09b403f89b30efe06c44f48c550652320c4f4954704da01fc4d9877f07a630cc105955501860fc41fa903f110622a475193fd081225aa619cd49103e352a4f4c07f07a606c4641826d13661de43bf9317123e1fac194944118e227a45f084130e7605dc63883f10c661a640618c33040a1a3c2da8cc319d6027c87487d321c930ce105829f207e21fc440889d117e330c04f822d070a33ac652879b02760d9c19849e9853e4c5c1fa94f713ca27a462b8c3318361e6ca1f809f06ce55349bf840924ce45f496e926524ce099c3329258a9ef0fd420480c3053e5434652538381864e0a136c26d2a154e0e9c1903e92f3185c0c94973910a0e4a136c97900fe0f4c136954912e605c41948c470586320c10583f1207e33b443f83c51161311e18a8637162925ce4b98978930b171c4c2497980fe06c45f0497399060fc4aa4826d0652151c81f887f113a082c0b8807f07a60ca467683c51e8222c466182c3062a0c5c517818b09d212c244dc987102909b6136869900fe320c0d89549053e082c44d8c59078a25cc4b888a509ea30f24b9c75b0ff6165c40b8c470f06315a44dc07f07a61d6c641826d0d32552444d80971f860fc481f8ced10fe0f144b987fb0b2e336244dc0c304160a7c1f88ced078a08b444d889f257625e40cf85610ff54f6e23683b284db01fc1e993db012e3f0c641875b036253dcaa4820b013e09b462c8c471866165c2d88195021a30f427a88a7102e0c7462b94270aaa313a136d3db2a92027c641820b29ee38dc1f880c3207e220c454826d0dc2330c34284e90e7d4f6e71b93db053601fc64181b106520fc4638820b17c2030c81f888310c622a407c826d099e1b84ab0c6850e7d4f6e6418e370eb60ca4a7b8c710f0a082c66193db19d9557e34783b2aaaf0a3407a54f78652151a03fc07f16b1363e2098d7b87f206ea115c2a3053e347a03fc1c1065235ec11595472aae0f5403f891f1006201434c858b0b5e557c6a48d2b013a1384194891f1a760fc4373881f1a96044c914887110ee25fc47b895729ed149e061852684570ca467e8d7b1b1e0aa404d955707aa01fc48f88031b121a6444b8877113e))) (q (ReplayFast.packedGroup 6 0xc7ca4895012a2a01fc64a8b5902220d741df82e50796086c2528cc32012167443a886d1172242c2b986c9275a200c2d5875b19b20bc417a80c1284e0b1c0b3816b1e4a01f40a1c88910ce050aa8ac2e507960fe4a488412aa030dd42095491990635ec67682e5056a33a414d807f192a2d641df83cb094a330c804809d09c2548a928c5ab292135ee64182e5079635ec652925100fe32541628b590b3e0fc41df816f05ca044475e836110e221dc43a88c511ee22e410482f105da1fcc0e98819049e093467486cb012e234c6615251aa020b926bdcd7b24a20b92266c46909aa1332751c1191d450b961728c70aa1b1b1c40054f5904e33a2a69d2bb29a54c1e4118dd29d8b107421089e91d891b362d786cc85cb0b940e04c578f561bc2172cb5905ca06ea3bed48f199d0b9662b82e500fe1df4a7a8c95079e3dc41e1809b28824c1c43a88b910ee23dc1ae8cc30b3a0444a8688d2aa1f16747dc550d8d32088c401875b05e953d662b83cf0efa510405b82e500fe32541e782b301360f0c03f930729ea0e34a8654f5879e3dc41ae82b301360f0c03f8875117253d41c781112a1d544e34c93acaa1f0bc4878875b025653fe2d58804a9eb21dc44f8871078605bca7f94f511891df662b82e50efa026c1e18ce9198640242ce86a510ee23dc469477da96e1df2a7bd2ed03011df603f8c9501360f0c98383cf0b5e2014403869901360f0c43b887510c6227c45c890b045a0e3c2b9875b07ee1df46748ccf19b2136c0888599284e03e41788ce1017a0d84aa98ca4a84b0f3c40246cd8d9a1dec40046f18b5e201c40286bb0d9a1bc2172c2e503754e0e1f79382a78f1964309538b86d210128b6c77d1001151e00480d885cb151c0e042df87fa554a114c2e505be45b41145331877a4f1a4b6d331271625b22a3cc710a8e2d629ddc74f286a1ed22a3cc57079e151ca2080b729ee320c1e193bb079e01fc14f820b29fe543c6dc811312da371ca128876aa1f01fc1e793bb053e082ca86c11129fd540e162887912d953fe1e1818121e221dc0959425913e16aca12822ca9ef10441e1816f18ae0f3c2a3944127760fe403f841305363254641900904160fc4a7b454796b2315c1e7807f0786026c64a8c830a8e33a41058111030221dc44f822d0d321a944038cc2a9fb0fc41f68d62a9ef0f3c4388877118a227c16e822d04521a641708807275a02dc2d5812b21e553d61708228a9a7233c48d54a987d622ec95d832d033207b405e828ea93703140cd4d6d9ada21d208ac0430229517e1f0891aa8bb087446253c790e221dc462889f05bb0e3c16e8228a66b0f140b788791ea1315ea758c5706ba33b45ac859f18e250bc43a88b900fe32541df8d7b194a0b1499a8cd90ab60df26bdc3752851315e6768b590b3e31c4a178871114a35ec14d8c5729fe0acc641820b278d35ee6bd8ced29fe50a46388b591ea221dc47b8ccf1f7a330c04d8a1d14321a143c286991242387ca03c75b0fd14946a809250a7ab07dc147539d841e4b5c9c9c24f0ee7011451c44f985aa1dcc27c5329a576132a983c11103014b262749328a4a30fd49834d7b83822d646768d7b076a0f2c2078c711ea221c404d816f194a01fc64a82c507da23141b0811124a2087488d83072365236e96488daa66b04649ea53138b3e3af2833c65b20cd4b26a2f8404a4bb0efc2cc811903093d661f58f589af733b46bd94eb1ee253fa928c3c124a23d428b9c04d22e54946088917590ea22e4176503182821714198925d03393dc615993129af735ec03f8c9518e2320c6768ca516b20b1410583c51ea20fa4aa24d7b838235eca8184129d474bb41784e9d801a00540404e1f8b3e0f1ca89857c9c2b094c1278dff808a48fa5fed50f19052da600e800f01652b5e022804306250cbe6ff879b0f4a3a6a04ad127219203848c3407f865e02544d9877f29d201fc65a432f838201fe197807f06ee15ca55ac0090251285e1ea8c4710110ca60c58bfc80ff0cbc03f83f7012a0f541948413142e20144d988030b5e3dc405b84ef15ae33a455a86d920b64b84899870d226d2b5e9e4949b1cb92ad634584ef19d24f2489b86e5199d2ac600980090169285e04a832f0efe15ca4f4c01f002202c237fc5cb07e60672353d3b927f91a7e1ea87890b562022265c3f329e90cbe03f83f7012a0f54159841306ee0dc41ae9441123e0ca455881b1016e3dc42658c7116b240c443b887510c621b46758ca50f3644843db85cf19b2330c08989e9065e059a265c3291ee233ac55a8ca518e203cc0738b5902de40c450b8a1b19b2330c438887710ea21ec03e81130b3225fc47e88f710da059c667813f1f721a9c34f846907da1e6c2e386ff102a132c27986ed25912ad655a8cd916b2044ca9a8896956b34ec6958b6902261664a9b4ab1812a0f54a20891f037616cc98b89b30d320c340ca8097194a3364661951d0b2a21fc47a88d39f72333a461c87b12311ee6a698cb48f031c64776449f8c0619748ba802486673bd43f98eec83f70854052933483c302d40ca4095a9d633b403f8095056653fa04acced012a315a0d5c10d0329047e30385ff0f710256676951500fe0ca4a8694f70356047c58e8b21037e127c04a411f903a07ea04ac333059a07841fd83d302ee0c5c08f811b031602542fd8b14812b) (q (ReplayFast.packedGroup 6 0x4f427e1c3d31f8531560bc8c549f67164c7d9558d839e093aac5c58f0b1a3842ac4c6370db9561e34c8082a7ff18cc9ff86dcab0b16442c68e2eab071e6c3d28e34aafb164c2c7858d17452e363cd8b8caaef422c85f80f1219155b62c9858d16a90bfe1e882fe93e720844f955659042331aaa1c1292a8d54261679508a96317e4a58551d8d821b1c219550987560b44a84550b8b6212b259ac09d166953d631b924ea8eb17d4a3a54a98b22164c2c78baaa0fb002c00480d48a3b147483e502187a24082a48c5910b2616345df5275a4ea4a02a37c865183d2906520844a9ff718d47fd4fc790fa067259ec09f01362cf2181c3031f8d4ed63208672a70701b4037951aa5974b2c9c152bda5b24af41d9538398f60a7c63353718c0217d43c54e558b22163c2c68e54a66308ac9b852cb854e0a8c63052338b7214ca7f9c0131fe5178e35483c50bc545e630685fb0f2145b62d5916ca07f02843529543183d25b605086a512d940c62d587771009260e09e8e8d0e5509ae37385cb02e20b141f682a12ade082c4c1887f114e2054abb826aa0070b14ab74fb787660cdc147434b869609c2748c1771d213d3609e91789d2316cca37478d8c761e326eacf4d1d2237527a6c7631e992ff600d800d03c12d0e1eb85b32afa4c5a4abc36122a9236e1f088da90e7019443945478016151a481c00b0012035a459c1e9002a17e416c4755a58e1d542c44735a65a0b62396c6cf0ef6200a378c8b326fa2002353c3eb2061187e2e380c72ad915ce2d592fc871f0efc1c744a585060d6a1c7c599120508a60b78171168506260b79331045206221c3c3d7246509b609d94a8818301fc0608c94843f027407e8450818353d467480c11969043e1f69490818315cc0608177043e0f2c03f810f0362540437887eb0b6626cc136820f07ee0ecc223861f032a0054353426d843e0f2ca8081b1071e2ff44d9875b24a232946418be104da4e0c43f8387116e542c66c410f843e0abc14d80c102ee0f2c40c881f00fe1bc43f584a50b6626cc98b92510eb61dec34c86bd048e06c420884091f6e0654ab282c30206043409684470022002418f8f490e6a320c5f086e707e2172c81f92cb270621fc441888503da01541c388b712ae261c1ab82f1102a4f349da852b19864e7c270810f0e591cd66418cc317c2400c27083f10e6952de1f8903e9d470b0c3ad8ea291130444444531fa63e133210fd4f5043d3d363b08dc698af22cc9be8802843f15cc03f8c95018233a410f8cb48efb51dc01e80150259087e10f8c71079a1bc44d992510eb60ef46528cd9058a0d8408b82f1116a4aec0d8951c8de32064676421f98e2206462b83bd079a0dd40d883f7143a28646768be113664c5c928817107e6172c3ad877b0ee2336408b877d013e330c37886bb02663d340ce82c310fe22c445b821e8efb0fcca5b877c98af52dc0d88c7119062f8410593828de30f3c1ba8c570de207e41ab5581879e54061fa9500aaff0f3c928557d848e0652abdc3b705e155e6024824caaef0cac0ce5575876e0ee4685493b838a24ec0f7557389f6162212dc25b06594e5e3319396aae3045ca1354e3a9b21e6c44088bf29c555be10583bd11613e2e3658f8aa9c70b141b094e2aadb1bbc26654fd87821fea136d4fd207e09b2ab5c6010a7d215642a822caa17045c8d5c36105e1306e00591aa871f0e3c1628c1b2a16358aab4c5d10b11559e0548194aab721fc44188b111520b0caad8268a8e351c47e754d587b25352ab2d2d907b22c72ab1c3d90765236e1af88daaabf18dc36a4ea3877e3a8c92e54eba8aa3eb2a74c01d002e0352a14c09108e14dd600d801501b10cc61b08330a5db1d94a134e918eca3a428bad2ed1d7940261d981d305860bce1df811122ea3af2176c15d217d0b96021812681830304a1481bb05da32d466794e905da32d43f583ff05ca0f64107817907660b0c03f8c9516b20efc0b785c729d6234c66190090b3a027423484d510e221dc43a88cb11ee22e47dc84890d324dd41278cd903a6046428282f2a9d70ac4a7a42ed80fe32545ac83bf05ca083c15794eb19d6234c80482af06d6044417648d387b21b4c70a825685db1fac1ff83d9041e05e41d982c3077e21dc43a88f711720bc4176875b03a6095c127824d19861a6404b859d11a555563648e15100553ae17282af0fd60ffc1ec820f02f20ecc161807f192a2d641df816f08261294928811106ba330c8048cd9199e167404e846909aa21c443b88750b8e232c47b88b9091214141785429837653ac67680c128520b945ac859f00fe32541df81111d7a21dc43a88f711720f2c15783ff041e20642098ce906ba0dd46528ccf058a0bb417881d30fe6093c12686cb012e3ee4661555385aa0d4a177c2c505dd13fe27f8758aa9f395c04e8bc0aa77006c00680b2aa6f006c05955238b86171c739551586c20bb2a85c2a5270552462e1950a818303040dd4d7b8d321d6c3fd4889822e2ee2433c3d9094909be17981d3049d030606081c081f3094c1098700818335ec67680c101f23292132c3f906fa104a07cc07f192a0b1464183f116b20efc0b783f905ca0f2c2528cc3201204441b0809d10e221dc43a88c510c622e4178875b100a200c2b886c919d22ff4270826f04ca03e2060cd7b19da0fe417283cb032e) (ReplayFast.packedGroup 6 0x1c0c3278461205a583481d8edb2aa219bc3a6893f127a25749c489251f1a585428181051ee6045cb02876cac2b1e34230902d2aa2193c381960d0cde118c76d893f12ba40ec3a6876b2c0b1fcc81987dd2bc65852a5ec703297a19baafdc61b0bea18dc42695fb1dea41e47ed946525d23bdaafdc61b0e9a1f0c337893f25f62574af68137084e1dacafd8eeca6ef18942fb94651efa140c0824f9b80f211847cd937709da4f5e7fa9013073a0e943f58413080658729bbc7392c093e6e9eb80790e06193c959893f127a4bec37e9389124a4ddc2318ed5294a1e944748f9aa6ef193c38192b3127a4e24492861b0e4224fc97d8f9b90160e741d287eb09da118c9f2961d1ee2104caf1873920ee3e6c7ec8ef126ee00a4795561d996a52be40d8cbaa7af01e41ce83a50fd6402c40590370e72104c7f48403197613b440d8cb49d43118c0b18eda8e43018c4b44079901611843f58079205a41b4a8290690e423fd49eb8fd1295e587c3c6961d20de1fcc754940f0aaa3a9475088290f4a38fc1ba8e0cac3f3f443ca83a50756404c1a98325194d52be2318ee9005e1884a5786a10fe64e3c83788dd0f1a1bf4a359012a95f1fac412881f0182503e2ae8cf28e431184a8290690fde1c84a578fd08e431c8414d8461073a1fac6788927103a205c2318f95196e33bca80940eaa0b578c7fa87dd1e4603b49acc4631dd101e6405864f0fde1fac3e39359206e186ca8290770fba18dcaf186d51e563ff423980330e4e01e49c755058c361f1c32787eb0e3219bc49f893d2712118cb0f8ef0a7af1fbc13d9504a6b31f1c32787ef01ba4b8437b82590cc24d6449e93d71f8a186c33787190e4e3f54af18fbea7af1f1c4ba93d72c17186c30b960aa6b31bf49ac861b04663f129acc6fd0f8e193c1198fc508c63b349ac8fbf2bc63d747ea8f090e3201e40145359805e1c9c337893f25f633bc9c7855d26b1587e97d864f082e52940178cf1143e4e3c3cf869d126d52f63ca961d0f1a52f29fdc04927f558763e387c120dd586e33e8cdaac3340f401584851e65585e33f8612ac2b3c540768fe89b0716142bb84af0fba12b2131c2631b05584e1d7839d03c607a431b8252ac230984642560f8b0a15dca7c93ab096557be3df87ed2c1a57bc81e560d8f7e1f2c3e1900b2bca40ea357c6890e0a1abab05d0332bc63fa2b04c80b1df1581e9cf81f483e3072c31881f0ac0b202c83655db8fda198caed5603a8723ddab00c1611f194c8e809900b20363db438d9322abff00bc91655998fde1fb420f9598abfb25243ae86aa869f15141a755fb8d3a000c49b55f9ab9a57de97495ec869f1fb4332834f0f7957d63f695f18cca1eca082c04902093f763c68fdb2be63f7402f893f25f657b428195f0abe71fb43ef95eeabe317dc7b383090256062c0768f08abcb1fb43f595e4abdf198c2a087b2abdb186ca3255eba0a61f0c82a478d8fda1fac18587e50f1957a643d8182abcf4ba4ae555e586161e32a88c6370e91503e7748ff5109e039c7ab53c781da3fd29cdc7332a2149363f687b30f6a14ac18f8eb09f6b4cb475c4eb1a49a25320f8c7ef0fda107c9e34175808a09043dd417382e605d475881c51091042602b86451f8a3ed481e8109281e177a084c0570c8a24f437e938903e2194421e8259063e14aca0690370c4e04247a54fb5a8d64e6c7da55e38e7a54427dac6471f6a503ea0787032a2240caaf0c7ef0b0a0ec42bd8577207a408c20f9396a7e31f2c9f8946aabbf058c7bb40298052185c53155dd82c23e5aa88c7ef0fd6090ca8855db8a821ef2aecc1611dd1575e1b28e3ca97b1f4c3e3901ca6c71fbc32f8700a4931fbc3f681cb083a18f430950198fde49247e0900b0c8e4d9c95990190e0652f2924c41f0fde16143f683b10af615dc0e59249272e184c31f865f2bae40dc81e87cb26c5575e30d93670cea1f2c84152498c6e18ec9d886471faa3f6c38e9248a763525c9d89078abab19143238fc8aaa3186c30c903a8cef554423e8676aba7018c28f41d984460762ae8c05b04be147aae7c3771ee1573630d93d6ab97191c33a55c988fa18849d78001271d4d0e2d493430a51147e323851eab8f172c1f888910dde221444d55c5822635b4a8b55c38d961d12374c0cd0dd14a8e1ea85a52545570609d937906c23a32adfc02f0c4204da9bbc0450482079c2fa93769bff0c2c6ff55bd863e1bf447453ab848228ba4a6c653275524e62428033129a24e255ac015156956ee1d08412ab73060cadbc9010bad56d61e78802a88716342dc9443284d56ce2d38194a8ab24d4a2a819cab633af4a2a872aab5f1b1c8b655ad879e5102aa5c3bf03094d6e037935aaa471714aa553a3856a4e8a914c59d245152ee41494ba8e5b0f64396503587d640d2a2bc5bd2a454b062c892c092c30f4c4b04ecf8c5a3b3a27fc3bf28ad0b5e16b84feab570eb404186990736094aad4c02d00b145be036916e8cdb553433652a7877a4a9a4b3c3c312cd569e00d8128ab4b0f0c0c355a3872a0d52ad0c3e50e55567e03993cca7bf030c9ef508da112039c07180eb2119567607980f1210d566e00980090161566633386129ff712a47fd55978b1e163465f45e3813e178aacac01b001a02d2ac6c1cb2b19564e2d98808a98f531c9de55918b22163c664558f95ae)))) (q (q (ReplayFast.packedGroup 6 0x3cc78640619e1e3cbc79180611e0107ce2968049005210d4233864f1d3a04a2030c7d100c207cc3a586271e124424795464f88fe14f40248081009e01940c586279e1e3cbc7918efd0fa212fc484452d805210d429644b9821200a46c18435197e12e48d4852d8a5a119a25cc0291b061fac66484b90ec212ee663855d1036330a25cc1090052360c3f58cc90b2e14f43f78eb70a1241bc32284b920f21f7431b86d51e5e1c0c88744b98c36191438d8673127e24f497d9389245a572400084bb097210f42f0c4f12482509a284d01b141e1fbc3f683a50756072c31886130cb6195c1a98fdb210a0c9464f44b5902e331a084c0291b063de42f084b5021232fc3f58cc90f1a3e043b08767198e32342ae837702e512d60148f790bc2360c2bb85810a0614a431d8509096a3df22f0c47d08fe3dfc3ee8efe8a131f84663854d19824d3c3cc8f82896b1fbc3f58645096a3bfc88787030e361b547bf44b58c361f747ae8f7f1ed611f49d09496821300a46c18f7902123db43f6839d074a1fac25a878b0f7e1f847be872522323bfc3ee8f5d1ed6104c3a48403196d12d60148f79073a0eac18b81e9007e011476180ef1dfd04261ce85770fd60eac2c086370c7608ac7bf8f810a5211f465f8cc90ece3232082c6eb0dca287c3ae8cda805312d408287eb00521f3467980539036206467584ed19dd00a62ae846100a604143ad87e90f7e12d430c86450052133c1ce83a50fd619d449f893d25f64e242f08057294a042496885c120163acc01795ed02e64e3c2848505082611a4af188cb202a24a43f985d719d917862ae85550ab6118c25a81050eb6014c267839d074a1fac76d8eab02e6104caf18781066633c46768cdf0e7213a4a2b95910bae14147788cd51252130c4654173a7ca5872084c6450cea24f49c486fd127e4bec4a2839d074a1fac0b993e50bc23f14a088f8d0212104cb0e45e1869e58020b9c057082e05842f0802f1d5e0d3c0b944b5820a014c0148461205a41cc25a86270266151426787eb0ab615749eb95e320d21fcc66f8ce719da14242e18ed925ea175a313cf9526b2058480944b58052118483980532026041425a8627069e3e5423195d88c4f404c7e89359249a197483686271eae05847ca85450a5f040475c44b5a02640b43ad839d0aee0eac2c083170a523df4174850d19210416082846100a641bc3f5863b0fda00a483987d70f16193c834902d0b0a15dc2978ff51eba3c8c25a8485198e205c664452f853614ba327d5e30a5f155c9eb410580a600a41ce83a5020a186caa8960b207a402c14d87d708261f4c2018cb8820b014c0148105127e24f497d93890a5e406c75b903b0bc2118c77a45e18c8a00bca328161294a3b2c9c784f10b8211a42ca89148a5f014c014853d0a5e402c7508f728a5f14f431d87ed0fd614bc3c58503026e57b401b895e8a5f14f43eb901d1f06058c2318ef8820b1914339881f0ce9014e01484610f1a014c83790850c8a55443ef89751fb6041449e924d0ce619743869080820b1f7c4ba8fdb00c6191437e9389087a14aca4687b680a71e34014846100a641cc81e86452aa2118c77c87cd0bc219bc49f92fb0bee51947c18503020a14ba2f0c7190e4e00acaf190048a5f118483986451f42118c77c852f02ba3e0a297c4631df21e34aa893fb06120dbc31b821b00561c64015903d0f9a1fcc337893f12924bec2f0946527d65862029c4610fbe238c297864f00a63df2327c76b205914be3ef89750e061e3432295510a5e3f14029864f1ecd25d63f68665068a1ed2297c7030f1a1f7c3f6852f129a14ac3d987b70cba0c7c4ba495f88c63b0a297d5510c8a23bc4a2852e91c71f7c23087ef0fda014c471864512be1ecc3da852b0a8a0c7c1a28f8500c63ab44a686f911e20964b034f859f8a3d9c7c285f700c24d1a4afc4610fbe014c2bb85810f1a14a447186650cba257c7e28f671fb214343e694ec92bf19743c684610fbe014c47195510c8a3ab418f87b70a562534477894512bd3ab63c6897591d2554432286fd127a257e3e6866f12ea1c6438690772bc63ff2471d02d1efa1dae2fb88dd0dfa4e24471863f0cca19747e8906d00c6253446f852b0ed61eda471c7ed0f661ed42958345129a3f42029c7df08c24fec18486150bea18dc1be8347068a118c029924d1fa1014e32287ed0f6614ac21a8053087a23bc4a2852f249a1c647ea476b863e1bbc0fa464f8bee4bec49f852f8f9a19ba296c03f00f30c2474e812c80533e6c03c87030c9e118420b878d08c658140148ee91dea186c3e1866f127e24f497d93890bee24947618ec727f6041428195fa805301e47cd96050c9e118429693fb0612185431b852f297a24fc49e92fb271251944928503020a04ac7cb802903163c02297d3fb0c6e1854184802f20d214bc7ca892511d64beca32938f0a061214095818b1e4514be3c6906f27f617d41848105109a4ddc2ad8fd111ba56f41be452d80f23e6cb02878d09da193c23085770b0214a4296906f1efa18943a685f70a1a2374471938912be5294295855f0f7e1dac3f9950520d114b601780570f1a0d7432784cf0c3652f449f893d25f64e24a32938f124a5294968859508d214bc29696150bee3ab4465886902cd585675b8f811196045c49485d700fe3252b02c4630f1a) (q (ReplayFast.packedGroup 6 0x64c2fa863b045640f41748fc5249a23a42aa922a85d304349f7834f2646057c7c6422b800a18ec81d85f500f240b430b8645005240a438d8673127a4e24086839d07565834492843906223e347e29109109a3d2c1159323097e0ba4647419380f200a421a8467000a40b430b864520521c6c339893d0d321fbc3f68193207a583418884391f8a19e49d28749144510e69c486fd11d21e944a643118c2e1914814871b0ce624fc20b9037097a1a2421c8a110621064e0028079205a185c01490290fde1fb40e584b50c26199432e8fc5032640da25ac02900f2001481690290e361a646c18a0f144612042968f1480f300140148d830fde1fb43f581cb0c6207cc03c903d0cae184c5158a0f0d42288a03cc6310052001481487ef0fda072c0f9807900c21c2481b86552a4a184a03cc1cb000a18c40f987bf27c61e6c3cc8eb11f8901860308a232c2e33ba030c6850cfa289c30940058052360c20b87ef0fda1fac0e58005006e01e431080610c6212d423e8cc9141e282c9c7861311ba18fc33f86550cae19f46638cc50e121a6c8418797108512d6030863100f200140148d83039612d43c6900f02c6119477244b5821a1fbc3f685770fd6160429490630a1a3a8466f8a150d42586c309406180f2001401b810d0052360c2bb87eb0b0212d431d85290a12191403090630a1a337c65f86a125a5018691692e900c1142682c906f08fa143465f44b580f2188400280370052360c20b87ef0fda1fac0e58509096a416423e8cc9141e282c9c78cc50d36184c46e87090c7e1bf48368843274a19747e890730f4223a225ac50900f200a46c184b508fa1c6c66244b58c8a01e43108005006e00a46c184170fde1fb43f581cb0c9e3d7425a8f1f0e0a12143b590611992283c50588dd25f61a6c309893f10861974ae6879720c9193e3228079000a00a43f6839d074a1fac7f8871d25a6140c28690630f161e342ae8627882605ca296cf5d0e91142638180790d32001401b80291b061fac3a48f5d096a416423e84bb9992205c25d44b58c421914339893f25f648b43b58f1e80f300140148d830fde1fb41ce83a50fd6072c03c905d0c6e1b7436a82430e063fc40f990590c8a4b4c281850d20c61e2c3c687bf0c9e403a0f9c7ef0fda1fac342867d0c2604265158817144d01e600280291b0601e408481f3096a238c2868a1509ae41a47938465008a14b226bc7ef0fda1fac0e587dd0c6e3c8c309867d0da912d6086839d0aee025c23f8195197e044c5a841f38052360c03c8109000a19140f9847f221e32fc394870f0a1a4004840939b20f107ce00280291b0601e4084864511c6143465f84e125a504263f6839d074a1fac31d878b0f1a1efc3f08109223207cc80a8f271eba193c7fc41f38fde0e741d287eb0fba1b7478782430c9e3c32084c7ef073a0e943f5906920261b74121864f1fe901e6002810d0052360c2bb85810a5201e42a6810903e6156c66341f38a9a042421484d103e510a62ad855719d507ce2ad8cd282131efc08481f30f32155c67084d1199907ce3cc8cc0821318ec3f787eb02121f7436e824303e63ccc078900483e71fb49a795f50f663fd47e8865d22d641b2084d069269e00aa03cc5030c8a1c9496940058052360c08480790a06189c002803308fe283c214855b0a9a155c46e92fb198e330466186fd127e1e6425a850903e6191488784d7197914263f787ed0fd6072c31886130cae19f436a802a896b14f403081f3235214220f9d0732bea1edca468fd0800b189c08480790052360c3f5800508fa33242ad84b480c3191438d92b2800b14f43ae87810a0600149fd83090c6e0dbc793906904823fe476f893f127a4bec9c48137084e000426a92d0800b14f4471875d0f02140c02481f30ab6155c00287dd108a0182002d01520d21f443228cc7000a33ac268890883e707cc80a8eed20d21f44afc41f38fba3aec0f98f2291c741e43ee8f2e8f03186c312906e8ebb14f402491a90a12119429645098fd611f466487f30a11189e084853d00f201240148d830756418c3ae90590c6246a451c8627264a41743c084851e3e3d747f888e31dca039ca638f528f031fac531475d821214f4014906300f2360c3ae905d0f023fc47558f1f12be2452755c7eb090a298e3f98cc88f03140c3ae905d0c8a14f4831862500921c74339893f25f651943b587811dc907ceafb94c080f304240148d83086a07cc03c8a631e3e119c29e906300921fbc3f687eb039618c48d4862720ba121475046279fee189a750ccc9141e32fc30987610cfe331a531c53d0052418c3f783af0fda0e943f581cb0fba417448a8ff114c618c43f98a2b0c26196c32a8fcd052241841308c8894c710d42334915805210d47ae863108cd01e60f981090052360c03c8ff1122a3c7c4afc24102b124560f980291b0604243ae905d0a7a418c31287eb090a1dac6648cbf25f61d8449f84652b9a416203cc04900f200a46c188e38eba14f402488e308ca4162471d00f20ba418c3128645276224fc97d876b0f033c7c040801329011dae0198a628ebb14f483180490c6e3fdc9fd86268c9f104c2014627a01e3fc41ce83a50fd6104c3e78403880605cc25cc55d197107ce08484b908fa11fc0f98465009214b6318852d0fba3d7477680f31ff114b675d8f271fee) (ReplayFast.packedGroup 6 0x11f43b588e11296000c3818709038d000e3f787ed2942414432a873715ba184a000c00500023b84823803f09063c6c04080050006413403495d50a59120e24185068a5b014c38d8005221e408a283c053000a408c823803f1fda48ec7e48575068914162608f4e896b1d2425a4003800a408c02984cf1b061f7401481f31e363fb4381924b25f624fc0718f4f000644249b3905080075754887400180a6133c6c18001000606b47768edb0fba07cc23c8ebb0e061904887448380a6133c6c1895e88f3107c02984cf1b061fbc3f681cb0fba18dc0f986130e0618fc32f910f1e55109e20f87ef0fda072c81990370c6e197c30940038002014c2678d8320d21f740148f2301e23fd2000c1ad08f21a6420f8053099e360c3f787ed03963ba47788edb0c2e1c6c32f841508fa184c31d8ef509061414a0e893f127a4bec4b1922d084e000c00095fd0bda141c766851f04b24d8a283c65f295601dc18f930d0a5615043d38ef88a0b3ba43238ecd00ee47943a48cc489071f0c3e88ef92be63b5223cc0530e1206b47748edb0c8211e47688483221e3aea241c0531db611f437084cf1b060ebc1d28f5d02ea17d431d8ebf1dea1304241930d00ee3b3414c9478890715042aa8ef90f86392a23cc053035a3b6c23e87090dc21a642678d8305361d0c66241ad807e141a029c053035a00142418461208d100e31f86550cae196c82890551f921a243a681c5108507be40d8cde80a711e40d681ef000a120c28280530f1a414c3f587f30f9a33cca0787df0aaa05cc82a8ce706ea1e946554053800a4034828839d074a1fac02987391fda104c3e9840280a71fac678881b102e014c2ae8ce88a0b1c640f7448580aa147a241c44f035911e60d68479089e118c32081ef0e0a185c00290231fda3b84241848525f624fc77b866f1f921efc4ba95e52bd512163b58f1b048237fc9f09053061217dc7bb4483805e19043828617073a0eac959893f25f61dac9c28f1b08e6090405b832927c111e60d6844f03de185c002902312723c6c9b3893f25f6118c77095bf0a0611e42818dff20a617dc7bb830927d911e680681611f1e11e482985f72c0511e629e95de83df0014227904d0fba3c6caf18fed03de3b8401f80e3068b25647a741ef8fba3c6caf180ed1fd9071ea629050835b00143f783af0b0a1fb41d8857b074a15dc3f581cb1b064104814841f03e2416424281ad20ba18dc36a80290d7256649cb8ff10c7e197c7e6829120ca41841309367127a10fc37e8c810f4a07ba0d6c485043640a4002904103e2416430d8415083e1fbc2c283b10af615dc0e586990a0a418c29681ad20c21a243828641067e24fc49e894925f61ab43b58f1f04821d0c50f88430e9a1d7c8328c9703be4e5a0d6c005208207c482c850520c614b424290290c361fbc32f81ad0e061c7437c8ff1048209ec78f8fcd2bce1daa0d6c485000a410432f81f120b206b4807850520c614b4814861b0bbe24fc49e92fb0ed617dc78f8f790482071c32386431f9a419403b81a71f220584a3b8ee4838f418c82c900f0a5a193c807905920c614b4814861b082a1fac832874d038e52ac7e681c512d20c9442192eb0d3a32aa0e3c3a507560d4c1aa8077248d06b6002904103e2416428290630a5a121410d90291d6a19e47e694ab00ee0c7c1a29065035a41848f291091fe23d4c22a80e71dc906b6321874d0c3610543448705067e24fc49e88131022252497d893712c61abc35681c7000607243d3847909061fe40d681368cf3001482081f120b21414831852d090a40a46c1867903e2416430d95cb127e4bec3b58f1f04823fc438e95d127ee3d4a33cc67903e24164323852d0c363de42fb92fb127e19bc19f870325c2418233cc1f120b2191c0e2861b082a107c3f785850fda0ec42bd857703964e5c9fd861320ca3de432f874d0bee4adc8304505800a41040f89059083e40a43f785850fda0ec42bd8577039618ecacc93970c2618fc32f90610e0a1e348328fcd0c36403c9f884551dc912168148005208207c482c861b1b061fac0e585051e3e17a482e84850ed64bec49f867920c618ecacc8cc918d23f343518ef68cf33aac81445e98fde1facac44505800a41040f8905920521f7402293e120ba079c16d863b20c614b428283091ef21c642f44505800a41040f89059008a079c31d90630a5a1f7482e90291d6a360c3f5900f0fe6332467984550aba156c23c84830aaa3b946768cdf19ce16f40b08505299a14d2327cff10fda0e743f585412bb61ecca8084028bd3186c2fb920f25f617a47d1452d8f861f4483295f3201d14263f787eb0e5e1b5225ac7ef075e0e9437b80dd0cc20a3a188c7bf1fa21f343e98fdb2bca3f02174cae30d0a205c57041f38fde1facaaf4193902e2ba203cce49159219f430940298fde1fac31b82430db900160148d83000a40a40c98f730a7a01e481686452aa207cc78a87dd20661c6c339893d271208ac9fb8f4a8457017425f92d083e700140c98f730a7a40ec02480292052360c3f581f31fd23fdc819848114c507ce002802901e240a203cc0050052360c3f787eb039618c403c903303e61b520c9c029000a40a46c187ef0fd6064c81987dd0c6e1b7478a824301e23fa20c9c00500f240b430b8645005240a438d8673127a1bf421a87ed08ce))) (q (ReplayFast.packedGroup 6 0xc9248657000a116482c4005800245cc185800524921974014805388b20002014c00129f24eac0019173145e1fac830960f20ba1c141a6855700520152026c81b19e1001600092490cba195c331800308b23fc482090631f9a4164830861928f9000e000845d0006000400293ab29f23bb40778f26800b001400180f31ff21f740778f0c800b000c7768ed10fba03c475d4003899e0004924863d03961a640018149000a0134774871b02ea014c77041759da20ebc1d295990cbe3b343a18ef105225842029c001145e1a641d7839d0292094c20e863d2492000c002804d1dd21c6c30b8053011218fc21a81ad1d9a05d4ae9865d04b23be449383591d8d06b6001804d0002492431e841d0fde1fb49d286652c123bc2029ced11dd2133c3f783af0fda0e9475f95d11d9a199c9d28ee10e863bc414a81c704c5013602686990292001426791e10969013634c8149000a133c0298743009a47840e38cd0809b06b48288149000a133c34c874300a63344000844d009a13041a240058002052400192490c7e19ac0f886550cb6001422f8174838f12fc25e8f5e82eb3b847688ef11d9a1a2425e826112a6237a0a4c003099e0004924863d0fde1fb40e593ab2c1e052422f81f10caa3b8475d8ef109021c2425e80788293052400093ab099e583c1a680030d321fac22e85211d763ba4240871b066639920a4c00122e64eac267960f069a3f0c51782b50aae070202fc4d91c95001639187091fea19547fe4003899e000400180052c1e0d342ab871f0fd60156678881b19d1001600180012492001433084490c7e015402f871b0c2e19cc674893d271203cc26c8fed11be3efa02fc00108b605d202ac0010006116c2ae81750fd61c6c678881719dd000e000845b0d32133c0018557069a583c3a4400380021a6426780030ab60d34b0787848007000400193570002116c34c84cf145e45cc1a6802927561d22014c3af073a094c7e182b503810016000845b0d32133c002960f069a156c2ab80530e7e00a2029c71b0e1241b2014c7eb00523aa44108ea480534db441684dc800b03cc000845b08923fb47fe8ff500ae185c3a54003800228bc00185850aee1a6426784b3014e583c924804d083a15ec2c081cb08b61124002802900a61994037854928a2035a029c0f31fea3fb47df89791ff900a632e854928a24842002c00100061544224845b145e16142bb8699099e12cc05780a72c1e4924026841d0af616040e58005005219742a49451037500a62bd83a50cd215140d781ba800b0004924863d083a1fbc1d787ed0af60e942c093a50cca0a542a48073267a05240ff40038a9a0d32000c1cb00a6133c6c18001000607c4002802924aa199ca5580772b320c7c30a863b00aa479413c930d0a56150402f81c701d23d2a0e3c47d2bfe237497d8963127e32f40e3908109823d820e3c1c70982420c321842c838f3d7c7b187c3067d017e816906f20da3d5c8398415005e11f49c786890c9213043a69337158e17ca02ac003005252ac03b866703e200041d283ab00aa4c342a185410a9a3e541aa815d1efa012418493ed2c2501560e580030052566431d80050002014c38d80552bfe4bec49f80f32002177c02f87d1200a57cc7f1405580a600040798fe88053001400181f10002014c01481750e36185c0e38fe91f8a0154242898904b24d8c81b41c780a60014000800303e200a40ba871b2bfe4bec49f8ef71f7e3f7480c417581e63fd2014c029000607c40008053099e360c07480ef1eae05d47914029800a000402984cf1b061fbc38d861700523f1432380551dee121449e82590dfa19440e384811e2a3d740ba85f51e9635943809036838f0c7c0018053099e360caed95ef207a331c3d28555198100a6000800500a61c6caff92fb127e3bdc00181f10622177a002c00100a6133c6c181c7000a40cc23f8f2701e63fe40ba80e91eb500160e3800303e2107c0008053099e360c3f681cb0fba18dc01481f30bd21ae4acc865f000a11fc7918f2b1e1a3c2430d8fae800b072c00186372b32014c2678d83005207c40008005205a109caf08fe91f8a583402a8980838f000c02984cf1b060ebc1d281cb038e40cc213863700521b84acc8fe905223f141308c7c838f000c0f8841f0002014c2678d83038e41a401493c709ad071e000802f0006014c2678d830c364e1446e92fb0dfa24fc0e381f308f21c0c9da41c78c36000c00081c71faa191c02a95cb0ca20c7c3cd95db0055071e00180010396566431d907900be00acaf9834f2bba4052001c00100f6014c267846700020014811802f00a6133c6c181cb0c62071c826862108fa4e3c470894b0006086c17490510e3e0922174c7092941000e002902300a6071c826847d000200bc310938f11ba1bf431884150fde1fb40e58349246e004430986570cb6100c82a8fc920a651ac185900c8003014c2678d83000a1fbc3f681cb000218c40f890231dc2000c0e3904d08fa0924828807923c21412124c7ef0fda19543098add0fd60ba20e3c00503e2408c3188053099e360c3f787ed0fd6072c3ee81f30a123c6c828847f05d2184c32b880b20a9000e002800103e2000c7f68053099e360c381872303e64132001c001000a07c477082490436408c3188053099e360c3f781cb00523d748268f1b0c42) (q (ReplayFast.packedGroup 6 0x98e2e982630376174ca928079111d098e40d882104c616f4471844d2a4a004400f817907f206c405984270fd61c44484860310ba4b1c2d595210c1a26ec956881115fd18360bc87eb12120f3c22681b105120fe413185bd2a4a008c30695812b9e0b642eb83b3125623e41048a0710ca0fb438d8991077e0b140b7839290bb0f3c2e98d8f0ae24eb440286990fca2b844dd8a551dd62ba2388c44d003e00440599525056a1b2497793ad0ae22172213c2890ba6109c4e087090e222a5415a83cb06ee363a42ec8e32a4a1fac96385ab122a1cbc42e4915879e1fac471844d0ba6549400895b5122a0ad41088d8f0e920c2c3f18572922b238c2e995250c12007c10c83b31212363c3a482fb0fc645e2484c8e31211098e471844d2a4a208413188df883e0064008841d11bd2426a92841f0032004420e8737292918661e4861891c75494398844d11c611e498b890122da133c2de88290512268c55287971559180e30486030e01240641488211581238e30486030e02223ca928731275a16ac1e795b50ba601e42268f710fca0a2426785bd104226ec570879715fd1c463888ae31382296c470c5bd0cff56dc60f444daa4a1134398881b14564c5c33f48df8d0a5252226d525089a223e40d8a2a90fb16f4384485d8032107c008841d292911e641484789087208421347a18c1217ec3d086d8902716ec2eb47db8c0617ec20f8019002210743ed4811822643d2401c9b50786164cadb81868ff3000412747db8d0e52521acca1d06b2209456e89b5022648a23e8c3c312d91f0e00083af073a0abc12744cd818a13323d3c8a1033d117e157845e8f4316bc36b4797813a14223c6c5930e111e061e486108a5b138c296476f859a551a3b5d517022654d23afcec90ebb175c47b892e8e9b51bc495457387b21a6c364857322f11c8e1ec92fc8e43175c48095168e3729fc5198c1f13351c462c8858f15c51c3e08b95c08e13175c48084fe8e0b21f42eb46f98b5214a237bc3ef2b61189e342945b08cd18461bb84128a4f137c26c8ac886030b1417942898b26163c4d2426b8a4a0652125c079143a092c00f860910ce086415d826b05120c04ac084b5944e20dc511428993660f6c0bb87eb05f60a22180c3db02ee1fac011860d05b20a2620383b284d7219c15d81b107b6104c1fa8289296a27ec50189ff138a281c1358a22849701e498b86990b660f6c0bb87eb0c1217ec011860d0db206c418084b5032a025c79e824b051255fca8082d907660f7c50a89ff141e271451182a50a4d0a26513881f1445092e98b83db0b66065412581770b6e101c14445b7a826104a25ac079262e18242fd86d9060226cc1ed818b0bf6008c30685251262223c25a43019366008c0088b4308120c04292812c80f3107c00c8011083a4c5c03c873d0a8b1ceca4a4079ab5a26cc98b86c903620f6c2d98627032a287437b8f7108260f7c2f485b700460044292812d296a180c30487010a8a163403c85d712524aec4f9819f1f9e030c53240798e06184430485fb0c1a133c26c84df00f21d1a37bc9b307b616cc31381950bf6183449846d58d0a0df2357c00124251ab636393168d3b1664976469b87b21b24401468987b245a233fc8671d8911362d7844c8cf3497490285128cd7568409e8e8c8ca3082c06692348c9f04ec4ab44d389a64aa2324c5ab0c7f1b249d642e7a1e643c487682e704461fea31ec6c91e31189e008801f2b5a520c05a462387b6065230cc37122e1178e1e485e28bff16bc92c431787aa0c5a2f6c791136517a63f581770b664b1a2f1c2cd06e20c5a2bdc2cd06e20fd41a845778d0a1d222bac4cd11fa21c22a2c9e3159e29a41878a468a5b13645734509822656e2283c70309dd137640e88231661135e4e0925713291136210841d2845108e2d287eb0842108c22644b5ab760932249c2af25dd11360bc844c890711a42f1447990362b1222fc3f72731076631181d8889b17342c44439904a20a455d442d9456206c50e442790362cc2201c6090c0617ec30683b11622206459043b1904a206c595435995f2209457a434f8b4651321a2c2b124710cfe0e0833d8792573a199c0c50995033e42e80ce86232c6c2ab8afe85d321d4485851084c72b842688ae8849328a40f9c81d141107c619e9350835b17d42ff86d882eb045c0888b54829332440898b4a820b187433940559ff60e8c0ca40538c3a3b7a014c5a52849001640d8cf280071f3438c94b28003000422c8055000641640028003201e014c83186190fa200a2029c005000218f43f6839d074a1fac290878b069a1574b07862680530014001900f0002492431f9173145e0e743f583ab0eb60c5c224852320820d3422e84172c1e3b947f880570cea24fc49e9389275e00a483086610cba3f343909064805319ac3708711229e04146784005800600040299249000a199483287ef083a1fb431e93a510164182002c00300021164002845b20b100160028003000200a422c906522e60c2c8318fcd1fe2492431f86190f86572c49e86fd27124b349f98f531f2211742248ee520825294295916e8053001400091730616015401484590002000c8b982db20c63f34b0790650c321d34224834d0f864104281876f0872256a02ac45b000100a6000917307620e9451787db0006124c82c40058002) (ReplayFast.packedGroup 6 0x4ff2421c2952a9a16b2059c013001202ca1b1c14106c61e741f588d890230b3494b48038b2e231a2bac57508a11dde151953e8e371c6c0db8e048e5b4a9c43f471b836230742df83cd0e5a37ec2c6871b257624a43bb85d68ff3216c1be472d903620843968e0c8fb716fc9ef47a181365574a18477789b237ca396d2511c151c6e1f98fcf1be51c46a1387110e551c661ea88048cf3166408c86788e2f04f495747119216220236ec819104e32ea36bccb70d73207467840118112010c008466d945e53d4258463987b2535439692fd0d7a0ec2313c68b0cbe0ec2309c5bf1f8e175a306c65d11ba4bec37e93890e2e24fc30395cd0f7e444a304c0471ff610cc31c8808847f1a3404684708023004411f4603802240822fdc011282d17a600892bc8ba3004481845b780224cea2d6c011258515ce008923c8a8b00447d2452d80224b52293c0110cd9147e00889208403004410045058022527a26ec0110d7112d60088f06895f00447a444a38022514223cc01128c51136008943e88730044a344427802250ea211c011276d10860088776883b00449b443b18022184a012c011004906961e485b6820b194c03181a5085604121acc52328e50a26021940a84cf44441aa81fe844f00041448fab1e1a089c7fc405b84ce016c28f42eb85d63bfa144c00106b20a247dd4359844608847934289844a3c1213bc7ed0cae1eca131c5f50f65060e0898182849700441fd820f059a25449e2817d2b562b5c012938327a907861e380a125bd064e0c9836b06d232e20c9cc8b06da32620a4c1750291042600882010081008e00693e6803f20844148e1680331d3caa94011803e28740088479120210e400c81c0803f007c21180110bb217a40dc401f8aba042200cc3db28820782008c193143a004401183b104ee098c00c801f01ae123c12581ba84ef09dc0088023032628741d884b5036255fc433828906b20c46432892b0b7a175a13bc011032614b450e426b87ea09aa0f3c371269501e61fb82af25c900460f38193143a008c15a83cb0bf6004413b837703d2223c03c86c92b5a084213bc023056a0f2c0c98a1d1b1e520c44741e7832628744218023056a064c00880790d9256b4ada8573079608441858d8e8047008c4c88193143a079c267802304ee0c44ad68289083a175c4958865285e521c38485090e36247c523441d8b7a2872188c193143a12d40c98a1d004610742c981e7099e0c44412887d1519107641289b4862309dc37d87a124b10b9e08882e684d70dc49af402384ee16cc0c9807904d60f340f38a1d0c1217ec011801125fa1b642518195025a52d425a426b84d6064c50e8177062216b496381b10839107e1f9872a84d709ac0f3819300f213ba135c41f0b5a0f340f392fd1366128c135441f832628742ad8842883b17442a78842880705c41f98c3283cf064c50e841d03ce107c21384030962108425785af003200442a2844c884f079c0c98a1d084e56b4421841f00321074313442783ce004400f80b108421074a8586090bf61b5c21387da889b098c8278842884f107c00c841d1366516c3f084668807108420e84af0f4212c21a7c7e12b69079e2fd8011084e0d3c0f38058869f100c30485fb09ba1b6421382630022007c1a793170172113494f9299226a1c3456e8a4f014226d2226c34f0c1217ec26e86d9262e109c2018193143a113438c8a4f0b7a089c401444d84c64a6c2268707149d1136008801f044e02d4899434f89ba0d3a201c6090bf6137436c84270326100c98b95b5275a1f842d5844c89bb064c46f8a1d1042289a226c193143a0a242de882115c229544dd8aff085b027c28444278326149c50e434f8326100a188c7eb04ef064c21641c7875e1fe20c9c5db0bb217740c987eb00324b1c97382771425064e2ee8263036a006400f85d901ae064c9638311069e071c83084c71ea50d3e131841f20a21414820431195da205c2ae8ae88327007c00c80d70aba09dc0c98aec84ef098c20f8ed329c209dc82f426384c6287418881b704c628741a787f10aba109a1a7c263143a15741318a1d06220d3c2ec85e8869f1374562431184c62874a928421083a0c4427585a3069e12bc36589e8884f137440b8ac0862318345078711089a0c441318a1d2a4a18242fd8011083a007c2ed85d90166180c36e8a41258e027420e84271e4e11f478a4711889a0c441318a1d2a4a004400f860d0bb6176405987110c070ad43014711938218242fd841d0dba265452086a9013e3c9c963460d84c6177450e4311862218344d2859f089a2b8a306c3110b36167422689c08623004400f8311154a268c059809d04c6287455484d5084d180e00c8041258e0e741d784d780020932226c263143a17642ed95250032004400f87eb24ae4b1c05c839b00821ccc97e4311889a098c26b83110c06208c570460384c6157450e43118776114443888751216208c188429789e2044c14b431182de28742a8855d06222c2c08985c309e20a5e14b88ca89af269426a89a6889b007c00880b304c6287440e842704c62874a92844d134a2b8c04d9257147911361318a1d2a4a027404f84d6884f177478e8f1f0bb61764963426384c6479c131844d084e54920f0c0230022007c0f044278046004400f8479120207861ed85b3296a520c928812d03c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f44a9840b05360f7c15788671e260bac50689c3131e0274173401d83520f640e781cb003a0744190840708120fdc1fa90ad06c6252c49280d50182520417188250042005c0a8871b13d617f43278a888353003c00e82e1016224040d480b5031e073ca2087b5018106a6204804081ab005c00e81a901a90b8630582e1039e238c40980c091c7182c17081cf0f6a204e4099440917b0a7c0638fb28c17073c1908363081224040dd45fd926227aa170c7eb0c1617f4170895b03a20f3c190840925b215e49d686d90e7a0acca748efa90270f6c0e047b59052209455b43df839e2862187c5bf061d0c561df845085c301040e8c1cf143220a450441cf802e16940e7890107b6074418a9257124e06540d982e107f653a41ef947709da23621efc401056d0b860e7831524ae06cc0e889010aba0f7c1708823153e27bc52894d329b10c5618a81d08c1f091c98b41d1839e06dc50441cf8c1e15740e78abd0f6a207c55b41cf8bba073c3f583cf03a224941b184090766003c00b808125ce3bea3dac9250fd6003c0e7801703a21ed440981b5079e272c1b18f7129d21cf420480811df60eca3dac9250f6a204e3078a088f6b10441b1462387aa3152308ca6f296e27ba307c55d10462892302c3ff056d0c562ae831488070fec1ad4363839e072c1e7824d00810c860bc87eb12710c56411882716450bae26f84e315b10b9e3ed80c311410b8e0e881cb07a20c4a170c36d06ca2a7a12ac2550e7a0932130d4eb1ea108a62788678839b16bca8641a1813606020adc3d32b650506170956e825f136440940b98b66188a020c0b900820fdc4fe829f13f102e602083f907ea02e40a0839503a2072c1bb83150626056c3bf812f07ee0f7c4fc89c313fa28a410581710b960f1409d937923da030c190415b802e4c520a0c60f00820fd430287b5025e0fdc1fc83df039a005c01081510282270c2e589fd144a1e6c09d91eb04be09840d04141938628943cd813b23e104be02083f5140902e605c89570aba258c05cc04107f2270c05c804107ee04bc0a08a2c825f008402083f5002e0fe40a883f7003a035409789f901860a7ca8c412f825e01041fb8017003a0fe406a83f5001e00840e58a35154229dc105829f2afe0ef4061840322ca04b41709144825f008402083f5002e0fe40a883f7003a03541ef86050c1e1ed40978a35153e29dc14f80c306d6101c8be412f839a030c0ad829f025e28c20add17723020cac8a9414187ea0fdc52f8a5d02e20fe400b802102a204ec0a0887f0dfd05061fa83f714be0d8416283bd07be22dc4588ee3080e47b2097d4e314a102e602083f707ea0fe41ef80b9025e295c54889f515420b9c538412f903605042ae804107ee0fd41fc83df1492279454e8a6b05ce2a1205cc1410aba1d6c02083f707ea0fe41ef83952afe20144d985af0172292454e8a6b150a26bc1148af115a60b1410583bd10f225ba05cc75b028226cc007801d00820e5440285af017255fc1fb83f507f20f7c0ad8021001e04bc2de82e3139e29741878a7a85c70ef417189d913be274c4e6898b12de0b14105954485c70ef40b882e31352299c54d8acb0416540a171c171077a072c1758a5f15322674105896f0142046443882e321d90bae0b883bd03960b14173899714c2497408c80a110e243b4a2e90f082b701041fb83f91462271c5168a43132654f492e41418eb60504014815b14a22084524415b828201041fa83f707f20f7c0ad8a8f13de2a7c53782e782e20b14ab7887f296d056e3ad8029072a20843ad8a850eca53fc578414180820fdc1fa83f907be238c4af8141165a2a444fa8aa114e20b140b8956f117a20841b1894d0a962c320a0c3f507ee0fe440b82e702e20bac4af860f0c0a1ed41ef81cd002e00845478a6f058a55bc43f881b129a152c0ad8b0702821e9481a91eb04be47c2175ca9f0ec629da173c9ef0ec6273a113c4e91fad010611389690082206c40b8b16808301044b482270fd62cb44108b1c844f0b9c308804112d2003c00e8937036e02c4113869912da0bac40b8a8e85d7072c4ba809b1c3e0bac7824975902e26da4b6c7eb152226f404d81111dfd0b9e02087eb05ce25a6020855d0fd628a44b1c81b1431184602087eb1452255c020839d0c21255e40b8a2485cf295c40b8a508083003c0e7801703a2007417383cf12020ecc04180410d32201c05c42e792ae10344fc83cd07920ed4007801d131e28a42cf80b1285e522443d897d131e167c500800f0042072c09382e692af073c0e889570765257e4af8b2d15221d94580495f92be2a043b08a8e844348bc93182212255257e3b1876715f5256e00780170101255e0078017003a05dc058804092a7073c0e883cb2b1a561c1d9494d962e2a143b18b1c92971b4c1ec958c92730fe41e792d888170f2c00781cf0396007415a840b2b1924de0078021036e049a498c0c314d924be06294448d4f1e9435343318f4a0cc2493c00f003a495ca2080b4924b003c00e80b110ce2da2490d4d31f9d24561558404921304ec7c4463d856218f2480c1770fd60f6c96c48e394a228c43b18a5691bf0e541a84331858a0cc232cc65928112366844908d2b3a427407690e6911f223c85791f702c64682447c88f214205848e0488f82be0574864487d852a1414147485d8166) (ReplayFast.packedGroup 6 0x206c412876d12ba24fc3f3866f0892117422d90d48fcf17ac2f2866f0992105420b855f130a49cc3f3928c930b115422990d2862f20a42c685c3082a106c20b85d7125224ac488831d2466144428787990f4a1d6c4c28117021a2afc54b8a7913160dcc18b498d882a105c78b84491e211d7626f875c9317206c561475d8b1a170c20a84191316025c3ae8488931720a44c289a10b1a170c20a841b0bae24ac18e8511021a02e440d898990522b0a4c2c58d0b8626142eb858d082a106c20b89291256244418e92330a22143c3d2810d022e1d6c0d8899f0bc626624c2c58d0b86200c20a841b082e175c494892b12220c7491985110a1e1e9408681170eb626124baca8712c7132403f494b8eb626ca48ec11712e9200e264841b083205c44b185c51296200c428891d0b1a16544d88ab3163e2b541e69441018126164ea85e313a1260620d84190b86232a4bcc41b082e10642e18799299d240620d8417120125d63b2851492a727dc57580c512a525be920851092c717144a5936f2b4125361dd8369040e3af2190c13f06411326264855d0aae2534411896315f925a63b2867892c7105420d895f8b32044c174952e929b15744a6895f104613224b0c86525e1257e4f881b31371240648089130a69256e902951689932534264895b12be06d44fb495f92c206d44a6895f0aae27824afc94d0b3e05bc20d841912aa21c446585c713b9256e264894d1586275c553895f0b8e167c20d841902de232c43883c70b3e0614089895a899325a45538969082e10642e3896f15721b9426d84c912c623fc432894d13ae219c2ab81b3146e2aac44b89a092df25344eb841b0832495c2ab8a3703662aac4d08599112e05bca014969929a10544e581b50d3227744b492572b5a27244ed809f09aa122c47d81b710f6307c4c64969836a25344ee89ed09b625a24b6c911120d25a60da894d13da169420b84190b8e1b9426488ff10ca207c4f892592afe27440db89e124ba26324b1c94d082e10645518aa71572275c2e386e5099223fc4b1859d12bd258e480816f12bd25864a681b5036e26324afc1b31341254e20b84190b924c840cf48038b8a05c420d84191006254a4adc5571555254e489894a929b15742a88557129a0c744a985c512af252c48c8887083d254e20a841b15de2c244a98b0f0ec2165c287495392a616542cc8ad1135a0f6c0db8aaf288220e4582494d8aae15442ae8913129a15844a58aef161216644d681b710462aba4a6c5570aa215744a685c90b8a2b924a6c91302e2106c20c894b15de2c244a68b0f2482254e20a841b0a1e14443ad8113136626b24a6c415083610643b0907f1239252e20d8417027a14d228bc3c92751145628a85630a2d24e60c59579025924c671b88291c6e206c498423984720b8249bc51f035d048e09181b3103601fa091c1b300fe20a40d883d3059a048c7e18937036638ec4b08930926f1a7c3c4920c9263208472042bd859a0af418d4927841e0e5c169824f0c9e01140124317859a0c5a492c20f05623852480c4190836231a471c36106ca36c246dc82919ed22f66ea8dd31d1e1d9c753482b808654dc09447b5851602249d947558d96124a374c20b053e3ec236ec6c90e891b5e1bb957f02551a361cf92da8ca31b7436b40118c661a341d8400f801e0042313c00f0c4d18e600786388497003c1254061801e01822e8c00f0ea916de00785d08b5b003c2db449f801e127a1b1c00f06c5147e00785ac89bb003c28f44b5801e1372257c00f0969128e00784ae88f3003c251444d801e11e221cc00f0899109e00784388843003c213441d801e1082205c00f08390ec600783b0804b003c0124249a8f620120f9c6ef0ca10106a16812c801f003c51481f31452092402086e908161ed2409c73b262d18461ea87908493184440982b30491204e00787b59452206451046118c221ed4060855d1442207c51247b58c22003c3da471b87ae0702308c611056a0922308c71b0c211ed640d8825164d18460078a2912c60adc0da855d102e2944308921b136d1c6e0078a2904921ba60db89628493003c124469d87fe0082332c7470d161d222fdc1dd0bf5193e15892d68c7b0f6cac9460b8c5a18ac4004157801a00240ab45fd905632da2b3c4d91179089e2d48226830716640c141e18b3a078208cc1190d3914f60bc92be85430a84374452d8796549a0f3c3f503cd0afe1d082be847f126411f41c7873a071a0c4c3c30311127e3f58e9087bf0fec7db43638cca127a194c3d306510d7e1d4950886430edc46d430387d6538a175c36720f50b761c282dc8477000411d42e7878a3d02171c3f113090b860008302857f0ebc29641d1904a336a0e5c82519dd035641281cb01aa065c24d95ad0b1a336cabf882119dd073e16a8758839703542c7859316a20f6cacb92512ac906f61ed82570da602bc1c3853d057d06a61078f8a81ab164406a882119e503562c880d5105232ea06ac5d50b1a164466f95910b262d7c2b38563079a209467881b117ce035464d95cf1f863d54644809718ee054614f82e681ab03542a78ce681ab0fcc09e872b0faa1e543d28cab07ea54041ba829b056a0acc63b8c89077a082c061955a80431facab1401d86be0b14abd401787b218f2007c1cf0fd6003c00b81a907b2007448092d902f2)) (q (ReplayFast.packedGroup 6 0x30c475e887125760ccc72242f392c618f45ab86ab231621c40da92bb05e60ccc6664901a9b20ccc6f742f3a31621dc47b82f317da3ef461d42f3867a30248c5887711ee0274159859f079614b4107841506ba306416282f303a6093c61d86991f711aae2cf86ab1af206d461880c3099621fc4328ebd12aa24d44808db71c9e04341e5885106ee1e0c8ed46aba31621c495d81b50d5625da20ac3cb082925de8c5887111fa2fec30f8c3a92eb3ee473b49639032338a4aec33d05660f2c365820f0eaa4e4c3a44843813e082c14f822c85cf0a7c10582e6868b0ffc0bc86cb07a2083c1588f35068a412c0e380ad095e4f144214957822651524a9d2b10af9252e31e81b71965252640c88171d3d228606180c51afd0a36265828d01ed19a645084ca83fb19f40fe866883530ac40d44921815e529a48cc0971f85243615183e304163cec48d4417855e105a483c4d909be3912480cf51231634a2464d04b0f6522464108ce4910f138c26f8e5890a30ad43c0480399460fac3f3c13b0c251bfe36587848d5752dc1998d7e8c7b18f4670466f8276380a31ec81b19cd182639e93168bdf09acacf81e68b6f12d4493456f8b6618fa12dc87f110222c445f825a8a1f501c3fd44878b7a106e26880cd88d2224406686ef222910661c08356882f0ddca724415856a540218bc3170c12164c20c841b082e18f42de816f1196241c2b7887b090e16dc2f795ad15be105460f8a530c7e1a6c2d5875b0a1e2bf231ec8210c1117be20b88030c1116de20b86090b6e208459745b79036182229ac3cf0b6d13263418748890f182441484170cde182220bc4870c1214d42f7841710362094594856f10f60c5c0b78419083618242c985bd119213fc54983c906ee1e0c19e8a7307e2132452c83c30416061479f8392899315bc43d8609062e13fc54983c902fe132415a8d8e8a6b0c5c304859302de106c20c85bd1196241c29a4487890e21ec2b7c3170c12164c0b7841b083216f42b74487882e55fc18b8609090e209457b95ad159a307c52286b3062a2a0a29ac1130dfd121e18b925d0c12164c0b78415083610642de8825119623cc29a8a8b0df6496434c85af090e2b6a29ac4172b5a0c5c30485930832106c2de816f1196241c23a892b082a175c287875b0d3614d4a178a3a8a6b137c30444178c7a0c5c304859302de106c20c85bd103614d44658ac310e21aac20b8aaa8d570c5c2d595af0d122a8c60f8a36882f0c5c304816f0226105a31ec8290c1117c61b483e5124117962e78479035d14d641486aa814b02940558024862f182440d8609062e17c42f281b10fce18f429a89e08c7b10042de8415083616344d9875b0a1e0c7449585d709be18f23f3c8210fce2144ad681710b7a20945928af7296a105c08b8a8a90a356b4abf88039042209459247e78fce05c42de880310422b7a401d57f296a2b3453e8117082d1f9e0b885bd083610642c788cb12521d7626f85d68bcb0c5c2f88609036227dc1f985e48be318244c48609105217c237fc4150836163428845f18c120c5c20a841b08321bfc551858f104226cc98b8abf0eb61a64a1685f115551bfe30483170d5a1aae4128ab88c13132450d45f18a1e243447b848789be121a08dc4fd028e046c9a94317899226c418b89ad104215544dc45e595d613644a94417882a106c20c858d12dd0c5e18b85e5082e26ac30485f11341182641485e4882f0c5c2f284170c1220a44c586ab1555182609e86fe8bdf206c58144178bca0c5c2f78609082e1bfe0d889e10a6a206c4fb4535aafe20844f84417862e17943048417083616e429a8851125a20a455586ab158616442eb84d9154d1aae1ed92510cdf208455f463d93b6275cad684e313d918264d585f1105226822f8c821137255fc40d89be8bdf105c20d85b90a6a246444386fe8bcb0c5c26489b115e613242e185e512ae279a2f2c4c90be213242f2942d163117962e184c90836105c3cc88230a662acc48c81b1110e107c4f343178992200c18b89b113ce17942f785f1963e13240d8881d156517be28185eb099210540d8896315662a1c1f38369022e17bc468831d129614522f7c4c91236219c52545eb87b616cc30480b900960e8c21986350c7917962648317136217942f585ef0b2a165c56a8b1f09921ab406045ef8992105420d8981120e144408b89748bd7105420b901f08aa3b5a2f2c4c910060c5c4f389b10bd616542f284c90362209c55945eb8992105420b85eb203e01fc54381171ede113c0c5902501de26322f5c5c3082a106c4c08901120e26122f2c31709922b5458989b10b861794264841900fe2a1c08b85eb262e2c7c2cb87670bc117ae26486990d8e25dc58f45e589922b5458984e91362105481280ef131a03a4057807f1e8e0a2454381171edd0c5e281852b099217c420a85eb0bca17bc20b875d062e1f9c4bc901f0abe115422987bf1dae40ac412866f103624fc4a4895d0d5603bc817898d01d203cc7a38fe5048e0a247b7811702c61db480387e5207125e63ae87e7062e140c295844912f126160ae851092f3209420b845b208613242af87bf12f217ac2f285ef0cde24fc4a480ef131a3fec824881b0d5525e6224845d1db91f9e2c685c30a0614ac2f88415083617ac2f28417130224044bc89070a22143c08b815f02ba) (q (ReplayFast.packedGroup 6 0x8663668901013255fc4338187088e174c2f889a504322094744877d8b7a1422223c5d3030e25da10cd54f12ee02744128e58830f061c04c81b719ca208467041f183e225242578290830f026448089612b5a06dc10c89611202061c14d877d0131061e0c3890101322584ad681b70433241c6704187920202644b089b30b6606dc0c381770432200c22393ad0fd6512c11f9568888f0accad684469007061c04c890112c256b42d9863f04325654558815303164eb49bf815910062284486d14522a6057484c480388221cf44474219920202644d981b701724d74480809912c20864159877dab5a06dc0c38447aafe560467089af1219086648080b9013225842d9863f2b5a06dc0c3821919c220844c242198432240404c81b7030e56046708bdf01aa200a19cc015001204b210cc099120226cc0db935d12021fac04c83cf02ee25842d993ad0d6a18fc20483392b5a416c39e841113660e8c36081872afe52d4096877d0016008c10c83b3088e128c1ab925508cd258604c81b7018225364128ce29297351441b8d46921b200c5ef4887906e39da3bbc8251d111b3641088251d3d0ce600d8103067117c64bc88871d31061e0d88098820b12bc3a24099920202640c381050be232cc4118ce48be313ac2d292570d8e200436687710fc21d2439f84af056d04164808099030e041492b8996820b02640c381051966240492b89810b4a15742f8894b0d324bf41ea8961121a0f9c4b3877692971ddca19859d10ee208c47b8974921b2d9c68483e712191dde4118bc48be3208c72d43e5a26e202c89d42dda27244c428690f4820b240404c818724ae32cc16e81b3020a0a9c1f24105820a0f942f888230d56396a2f8c8231ced100e0fc840287cb208c6a341059046314a01cc0390c52041216eccb3120202640c39257132e2404a1681b3254626cc3ad93170d32495c1f382dd07ca1ddc1b485f11236391473488d11277027c08b92a68eef36dc6de86ab813e19a21f2c3e70d56268c68442dd986230ec5f68c09188a027c23484d506d21654246930b1235061e4a5890101320b743bb818718a239d41f2893b2576233c4a68e9f06da246c4338d44929b4a8c4338dcf0be235120c3c94b0eee0b7404c890107ce219c4ca8d45030e0ee45e1809b129a4a8c6e786b186d2044435849b18136523a4a5c8270eef38cc3bb855d01310b7616e894b136225364118e9e92970b7448080990b4a4a8c4d88e591cea373c4a58bc3013a50cc2ce887711ee3ee434c92fd07b226541f3894c92974a8c6e783b7036631441f28fcf2576233c1b4894b080926c641382dc93474aec1db83691f0d24961ec9250921b16744a642dd9c66384c16e8c271c3a215e06285c906661b9498f42dd9c66384c04c890103662e6470e82dd0eef207c71a42dd8b3a02742d292a31b560c5443b88f71f721a6435292fd07b234720c3c1b30133061c71889a3120201fc6e687771ce6026462783e51f9e21fc43288231d361ab4ad78bc124ba3a1a04cce7300fe373404c8d8b002e350c15383e70d5a2f0449295af1d0e16644a6409980fe37341db82a307c6031c3568bc102de219c6a1820b01361bbc27a8099121a229c44e82dc8eef061c71889a31202395c42b8bc10b3a39cc04e943310ee135443187771b1601fc6e683e704ae350c153894c90af39cc492807f1b9a520c6a1809f054e0f9c1db942d262e3a1c34c85951f7223ec42b938a924b208c74d425787b21b24492869a830f268c4808257105251041da86ad10ce2e6468e85bd1c3a164c04d818709b256da12bc9a3038220a470989010b661a2468e809f09be26cc3ad93170d3216f44108e35285a52d46d58e270b1e045c2eb892b11ea0c74a9c401784ae005c1ec86c70c9e01141a2923e935f16342c78e4e935b02a401245f383aa075c2f949ab822e144a4d4c11702cd269e04f86a5045926962c9858f17491af636786bd0761268e4d08e31104e3a624d0c829104a38ca4cfc765022e55ea4ced5831bc1265e63782a7196526564cb8994933742f4700494b929632ca4cccca30f3633924cbc2a7055238ca4cacd1d055635124c9c3bf030d264605993b886bf0d7c1d9498f8bea07a22f9c8490be526364128bc29317351c3cd8d1293132e345e248a19142537a4bbc977178526166c68d4718a60c3c72d49819302027c04e8b66930334a404d8ba492f3138ca494977904a2f02480c90119cd258e9e58fb88cd31354062866892a702744a946ab8d562fb24b0c36d06d237424a5c2ab19c525263f6934c927739d47e78c50920320741794317862e24ea2f9c3170be5212618b8848908f0c5c42346938f3637ba179c63d129632cc5ab82f3129206d42758693120215744b0490185660f2c365820f0eaa25743a4824f012e02b42be8a3912ee21c430c92bb120125864bb89611ea225e4438408f811e054a287c7490d32137428746ab866634ca349c2f30c7a25240da8b570aba1aac2ae86928d5725dc4b08f5110e24aeca5b86aa92c3205c6a3469389d606d41e582b50d961d143a4865512ee1c0445086930996094c4b0887e8dff0ad437f49498c7a15744a442f385e6258c31e8b5705e6462c43881b512ee25e695d8333102e39da4bbc81718a5258e40b8e5a8d57205c6c642f38c7a258c5ab859f0d560cf417981b51b6e) (ReplayFast.packedGroup 6 0x1afe01d89a28b6f083c2db46bd91664ff2326c0830c9a56aa132c7490e8a19ec51c8a2d0e010956a798a1c84a721ac436831d125a4a842eb4213a78615220d4c9d70ba6155407c821304a61af40d486cb0f861d5405383f7055e083c1e58179068a034c1d9892704c9094e2aa89d7042609542e98253037509564eb80f9042614b42aa85cf03621afc12a89c48d7f0fdc2478a1508bd1af629683f7055e0f2c247845f0cc2213435f93bf041e3cb40dd83df0ff20e1a301c20f29a2083c4f58a0883bb1fac98b85b303b903e607c855510ce0012211c43108cd0cee74086ef1b290ae64128c5a81f3174c07c81bb13ae15540e582538ade0012108c81b1b3103e61298a2513ae03e42aa83cb07f206c420982130d7a068c301821084ab1b24002421187960fe420982650572284c2a393bd04aa1d0451c821084ab1b148f1833b04aa0e9c211806f06b50ae63a3874526b618ac33e833b057212d235ec21313ae0fe416f83cb04a615541328413144a03e4301c603000b208400246038fd61a6c9d194590ef20bec33e86028a7f43048f7815d236d0cee3d787b1067513364f38d85018a2ffa129c9d7056a084e2aa81ca83bb092435e40f98aaa275c1e581dd01b6151c41881b1277a084c32a808501f1084e4eb81dd01b6151c41880dd0ba60f2c0d88a03277a251c2e7853f0c32133439882530422084c0f485f50e01133606e89fb0cba133229fc5d313ae0f2c2aa81dd01b620c42a381b1277a0fe450180dd0826251c2e79375017a1b84132853f099a133c39882530422108c18580710d36152427b877d11fe21944108a208efb55944db85bb2339133606e874913f61b1432f8549140e119a15cc2d506b508f664c84ff16b907760ee865528c220c451289d707960374ab587010426093c12987730476275c1fc839f0aaa0f2c2e98407037615bc0c5854d266108ee0e383cb1f96104a0eec1dd01ba275c2e98a050ade0b7c2a689f709b2137c65e41dd90622894370855513ae0f2c2e980dd2ad6077411e8d8f29ce0df423183cb1b1e1d2436286c90376101c2e781af04760ae412683a70f160c6a11ec55513ae06c42b7854d1caa1f6c38441dd8ba613340dd883113ae0f2cab580dd03ba1cc43628627047a23620eec9d707f2173c0d7814d142615542e98831079613346c7837d144a03740e387491f96133c21181dd04a2025c2a6957d10422d743be8cdc899b55ac2aa89d71062037437083cb036215bc4f884cd0e921b14313823d847a28a2266c4cf0e12289c26647db920e13362df85d70e0a24a495d88fd26f21f6c2668d608a7f4b7432e853e93e323642678709144e16fc4f84a3190363a12516c213263128ae1fa89489453119c2a695288fb716fc3ed4a278b22163c4108e668fb71f6c9bc8d5e8f1715343c54797aafa398c5e587971d25072e41081ca9063275c15a80dc905b20c441b882d19e120c6677883119e516de0fb85b702120eca4e2c2af041e0f2c4e24a2581063c0c326c6990c9916de16a81f90b6d288e3b28c4c93d3031c5ed433b867627a23cbc5bd0f2d14262c98508944333cc5ae895519b9241e4108906943f206c6554a1da8ee12dc18c4a1b8b1e03545ec4a19a30e498407390c8835306a40dd41cf89f61ebc0e74a15835e1bd442649c5892627141274a13803600349ba85e494234e4c1294a0f90363a0a35fc7ed0d7e071a506c8250099282e157820f079647a42494a09896e0932503c4f70865281616f81ba9407068c0dd4a0182f64c724ffc81b17cd27f640d8d5c93f71d1c332870093ef39544fb89f9903632224fbc5bd0bae24a447e870517b6187c5ec47058b7e1c143ed49f5822e2f4a4f6c3cb13d927ce0c5888e93e3175c49492bb26f21f6c63c49ef904a2f8a4f6c20f055e14b4126863727f527aea68945a8c6f094c31b824c93d350141d849e7818e030c62049e587820efc5cf49d99ae620b46b849d793ae27644ed49e38d0a1d024f0c2c5022246aa4efc81b1c31277640d8db293b720a4a5749d9a906479a390c5930e4127564ea883b107a20d475449d39052274a4ebc829104a32da4eac9d5106e20c472049d59c7a20b471f49d39036209471f49d19042209471e49c993a2272461249d1818a031c5fb49cf8e8e1d1433d84b485470aac1518c84939b208474949c9818635a234ec20f0d39271e70b809d1739271602293bc938305ec85c49bf99be20c466d49a5aad6269438046918d2250a2471c9c111c626fc6f248919122312a4e0c8e31381270e6c380c5180127061b683691b4526fe1b58d9a937b26f46d88e410ece38b24ded3d91b661d846d449bb86ce32724dcc3d702ee0ecca02820f0e01238e1b388e28da30b341ad46bf8da21afc1d841a98352036a4dbc82119a526d627184d909be392249bc3ff126d26b613c94a2934b0b64a0247d98b9e03443ec851e934700f405c4997825a009405180b8932b006c3ecc4fd0fb106f60d481bc930b35d44c0d2bb066525e605189ac8d9f1b3c3c8497785a600824bac20f056209324b3c4d909be383a4b0c58d0b1e30ba483c4d909be392a450c4b50f8522463b38761181d200e40d882518b91c2640d882118bd17c644882199202086404c85d3030e06ec34d86b3056a1b2443389a5079e0fe420987e30e92133c5ab85bd0e12324a223c3bf28e1)))) (q (q (ReplayFast.packedGroup 6 0x3724abf8dd6866f560c3cc8de485831ccc98b40f98f320bf2008c82901f2004465640f981f20044129c825198903e607c801109b232f207cc0f904a60cf400885bd10360b040d88cc92afe26d419b8b7d106236d219bcb51077a1c8465f42c1903603e4129801124860f347b887b11991094e4108011198d05d675e88971b69053e5028b648023137c2e9825302ea10b44eb87eb0352173c07c83ff02f213bc36b87e723ce26cc98b85b307b61dec3bf8771035a1b642a282bf00221a2c4e082d905be053c3d680d101a60b048748291066e223ca40809f07c91b5e0ba89d1085b1554216467f85be053cac08375135910b60ba82530352206c410882513d614d474081b10f2e281c2d595131dd505d633f842d02ea20a42de86d7262e1a6404f858f0bae24ac47a8fb9195d1b5e0ba91e68cff05d44148a3a885b05d44ed441b9052206c6924175883606a412980f9056606c405b83ff0b1e16f441088e111320f3c209867f067a1b5c62b81750bae027c49588f516a605245288ec882eb02842168ccb192205d47758a51a1e2088c876467f83622d742c7867e91c3206c4708a4f83622d7a470c58f11c1106e0d4825301f206c42de881b1042293c44c841b168d293e0d48b6f1aa60cf43c68d0e93530d844d44a4996d64cac2848d3c850705e416f814f0a2e0a0c2bd4a3b8352319a348c691147611c244cc7eb0b9e05e42d58899275a1ad44ca4a29872e35223d8c7e51365094e2e981bf04a627bc07c82530ba628a43d889fe945320845f242538ba6094c0df47e790522094690466990522084691425384a619a441284df0b7e163c51485d68cd31f9c52482530352560414d8a4b013e20943348cd0949720946394a4984a628323f3c253039514d641088251a9d094e07c85d304a614d43d8c3cf03763dc42d993e88a6b174c07c82b304a6291426f858f10360fcc3f38caa84a703e41598a25000a1ec441083f304a6137c2c787e71951094e04f85d3037626cc3ad93170d6a1b0434c83cf1ee20d743f582b307ee137c2df858f06e207c41d382150a6a326466e81170bae094c494892b02d64aec95380e7099514d615983f70a691ec641081a918e914d620e85350dea1ec41ad92cf0525291e40d88211aa529169aa950094872fc43548c5c94830fec9d44535923e14d40fc837c947b027c5b149f18dea27c251dc217052128e600085b6946f20a44128c28946b206c5cf49d18ba652ec4e84a338b7e1c3a15cc821057128b64108bcc945324a495d9379194d27ae41089ea944f04ec1f588b29443083c4ba95ab0c6e00040f84a1b91f222aa503c821104a2f2a4f5c8251d5103e62aa80f893cb2794495886513d6307c5a449f7903620946cb40f981f22084643475f904220946ca42119042084207cc0f90ebe286c50389f72afe06c406a8960940f03e43af8a07143b163c2c988211751286e07c875f2952281e0d88a1a8ad7137c04e81130a12060c2b5856910ee21d447b890b091a144c34c8a06942b307c050955c92f70f143548c1f014221c443b8e1f118a227c4bd49b5835231a215dc197248503e62aa81a901f220843af8d2d136a208415d49b5986e06c45d485671c950aee14f82ba90f3206c664430f82de50bc1e1887883cf07b40f342bb83e6392a07cc75f01f228340d485bd104a0aec18783f90362072cabf878109be2d6c66d842d0f1a3432187c0f903521d7c50683f1104a0c3c4da82bb2b02329c3f38be2861f20844128d4f061e316a07cc55501f1284e3748b52883702742848c6c81f31d7c07c81b101f2208440d841b0ebd121e1f890028837106c2b7848717e61ba46204487861e121c69c441b8b7a3a1420d8c5e81f3208407c8a1509be16f440d875f0ba606ec1fc8a13143a22645108509176a1ba45b64a219cde1ba469f4899879e1fac2e783f902f213dc48f85ab25fa20142c486b508e2024404982df1131287674286e91aa5285604f809d16d928260cb81ba9407280c72649f793ee52a2503c75b2b69281675e8d02940755fc72149f7aafe55f2350c09f16691a5634a8470824b1a843528bf4823b0474092802493e319f43a349eb96c2279e0c18cfa93cb027404f8b608d2b1a541d9499f86da267a4d3c2a9134d07f622181fc93c30efc4f0421983520862179c7f105e5275630e81da8a2f0fd428b433187da0cc2419c9d51065275e4e9936a936f0edc4f242578d66095a2f8c1a90be126ae15794e49347186c922492d838e3f2a198c13f06611e861e187a084970f4412549078b26175a24fc3db093d1d7e414875e91670444a2a483d983e34623afc9670ebd10861ea8421100913462688e208fb720ec41e8d94885b163c216478b8fb635c23afc8290ebe1e2c453c81b1c491e2e3af89df13ae1d7c40d8d730dd234923bec81b1ae51d7e8f385b307b6275c3af8d171ace383c2de83f10dde082c00f80c7053e13d445689b324a2496445385650ada1d6c7088da5063a26aa3afd1e713ae163c48394b5262e1a643af8d691a32369c3be85bd04160a7c1de822d25e6175a3afc58f0b7622cc3c5875e920f07ac45988ff904235c2459c5bb0b1e175c494884d91fa187a418c3c30e411fe64128dae8fb720dc6b747c3822636a23d7c82117391e2e67b809f1acd1df6707809f1a3107ae4108e22808b07ac02480450171) (q (ReplayFast.packedGroup 6 0x21f44c8863d9206282a309c09b21d9137e1ec88090d3e385217fc2ff1c2910b61c08a4106fd095610783fb12ed094e72d88371cb107f61b081898ef63af20a7c56310b1017e09f813d182901360268b7d022e2e8a026c111022636d200fc01f009a094a00fc25500be053c0c4801f285a06c4414958a803f01340a7801f0313095402f858d0ac6053c0268011031250b44d785eb12c204f41f987d50f4a37a441481fd2b15017e410814f009a004412a842d296a061c00f805e885b09540a783db0b6620143ad8829009a00442168187003e50b40d88da51c22045c4b39442803f06c400f442d829e09542d983db100a1d6c414804d0022137c216942d0bd6184c0fe8da5184638441f9883c8c27184c6028c2f182a55c419888c1121d184e09e841f07e6184c6da86d91b39184e44088bf10fe0c74ab883311bd110b626f8821009a017e216805f0c25137e0a78011030d095640d804d1991053e414814e82eb1acc3f1414f809a053c2c994a92afa2e4cabf8a1c829f05d42dc9243009a053c12a89df003e2e4c359891f0fc6345c7088ddd112e04fc3d284d189be21c212ac04d07f20624428825509a20fe4428833d103635f469785671c9906260269564829f05d42e981c1009a559443c8b51009a174c0c4814f10e222ec6468331193d053eabf83cf029e0ad434d87e51b1d0626abf812b079e013420a83752b0202dc7b8829b18fa0fc4646811118d2026c10581888b1f026c688456b842a00920bac04d002233020a7c175029d134640d8baa885b208461b421986d20edc202404d9052004410c842d0ad601342d983db136626844e8925924a21d6c4128daf1c56045c268944288ef0a5c0c1847f08ee25ba2b5d1e7085b13bc0d8842c89bf2444962442d80220864026842d0c7a2094abf856b16b616e42c784df0bae1d34524456b8b1e26342b587768c7b163c3668535140e16e431e8c1e885b086402684ef104a17c42dc83f90b1e1b5c3df842d06ee1dfc37d878104860c6408684df0bae24ac432922916b510b62dc8b5b09be163c2b5878d08590a5e438829710e91b5e2f885b90b1e137c2eb89291256219418e8a071d7a1b5c492891f139924964108dd6809b209410c804c89df004410c8a0d2486061c4d9875b07b616cc2c7882509de28dc4e8841f24a22492277c011141a061c2c784df104a26cc3ad8613057252d4abf84ee924b496443f8e2b1b5e0c74ab8483d822e1c42277cc0d09de3122309c13d07e6184a3bdc1111ad91b663d292ae85a3209450742cf907a2e520cac5ad032908f609f813d1825086611e82cf05a206c410c85d3296a05ca23ac13f0f4a4b1210cc011043208f416782d1036216f42c7818708ea4c5c4d9942d0d321d6c49289670bae1b6449588f50ef51b663ad858f0bae24ac47a831d2ae21b62492cd011a36137c2774475859e0b440d889da85a308f4167849b0022061c2de8475296a0b4223ac475002255fc2f581fd030e16f426f858f0bae24a495d88bb083e2f541988bd283fb113433d93170b660f34ac0837507ea1eac399873d03fa43a4470c4670cce0d5c2b8c35305a6054a23ac011030e16f4168c4df0b1e175c49492bb083e27fa14bc90b052d0b3e10c823d24860b3c8f3429782de0a5a167c8e104aa11d4492425587f20f3cabf877f06ee1bec92c8781188e1cec39e8571059e0b443f482550872198c233834d274e0c6223ad57f124e11d426f85bd0b1e175c49488bb169a0cc45a54927aafe5604159847509be163c2de8b470bae284c4f2447589be11d20c4c18921e511d62de858f0bae1e34495886508ea307c6834925aafe00442c78b570ad6335a470c011120216e440d8b5f1036137c2c785d71256219460f8c768fc70f543bf86fb06e60b346234797a65e26a211ec219000a08f43cb81b10b7a19a498b86990b1e137c04f85d7125623d476481ea8f2f08f40088187104216f42c784df0bae24a495d841f17c908f600880050ba608f43aec91f0abd08f641085bd0b1e137c2eb892b10ca08f231ec86512561d722f0c81b145909961cc8412843317842c7863d0d36520c49286b30eb609942de821912ce175c495858f0f2e2dec23a8da88f2f0c7443284ff0f2d099634d875b0d662494a4183d90b1e174c15a841504ca08646c784cf0b721f8c2eb93a3125224ac370897f10ca0c7408788e116f211d46cf48e189fe55c45c546dd8ece55c22dbc2b10b6d18f6008863d0bc21b744ed45b787fa0f5c0bc820f0b6d1b760d883f91202214440d84df16be16e43c68c9a8bc317c400286890b561a6c3ad86c9262e1b742dc858f10422e74716816f02261784a21942708ee57a448746dd800a208436493170d1216ac2c78cdd0ad62d72132c415056a095c35986890af20f6436486dd0e9255541328655074200344d2463d8c7a1b2498b92428c7b00442e9881b0c7a2f9c2c7813d07e6137c3094899910a261c08748318552348a3f3c371222d1ec62b781ba8f5b0e0c22846d782de13c40c181130dad1e5eab88b968a7b085452044d787a2083c26b853c8ef7027c7dc8da68db3346c04f8fb91c3516de2db89490d8a12d425794f08b6f0ac410783fd07ae05dc327824f038e028c2db83b3051e034c49346d79e421442277c117288511d618e88650b1e13c4089818308ea11ee23d8510885b) (ReplayFast.packedGroup 6 0xc3417d810b0a3e10c409a846710ee01ec4318a070a6a026c07b40fb85b603241e480d301a202f43f583ff02f2104c14d82730bd210c4233813500f621dc43180fa823b1fac08e833481fb16bc3f593ad0d76108421f869905b603240bc83ff277e05340998283036214ec24a8151053603f44998341053208240cfca070f4214d207ec46700f603f40cec4e309b24ae207eca070a6a50c404d80fc82a30b6c06483c90ba6363c0a8835d08ce01ec503853502d2142ca184185823606c42f884cf140e14d42c98311286105461a09449052504d6ab6813502a2044c4108cdc82a304d40c283c3104231d209ac82116b9046e16d80c90ba6026400881c107fe046c118851f03f61792065c5f90bea1ef2064c77d01920844052813502a2186414d83c90ba60b341fa825d003e14ac79681bb019626b40cf880307de1cac0619327033a220c10587951152079c134419f819608c42d883c9059a0ddc19495470bde137427484b282a304d405282110192036c0cf813d04ba007c0a8852b02aa030c274915b09b2261a0cfc25d13fd054612e852b02aa05420cec3ef0e2e156c4df41519006030c09e82d101ba036c377915e826b0014064852b0ba61d72065c2cd06ee50041fa83c902ee0e1ca0284a30bdd032606480cb0efa03562eb8900819317c4052877d019211cc20084ee81930294108877d0196035448080c904ba094a064c91f079217fc2d78807284a1a643ad8187026a252c2c985bf02a2032474441518542221a09acbc316ce0a845d740d5879231440c3890116820a942f88bed0fa213e49fc8c308197035415c40c98786082c1f781710226225c438887710ea4aec44f890b033e06749bc85150a260324065813509e6231442082cb0392239c4248a4d006608ba06ac77d042203541088591002256b40d487050b2617542a78a4702a224642f0459183520044ad687050b2216343c581ab1a811c162df93df257624a4ad6812f1042155451840d583520354416854f264e0b4415084d90fb61c1206ac0110bfe2694061829f07de16fc9ef888311524f4c06a85bf27be4aec4948705025e1c4c95c46978d2e0ec215cc211014a0ae440d81a9002217fc5fa8c4303570fc437781aa85731df405282b9014a0044ad687088fb716442c68e948f1716442c68e708f1357c4a8d4211842227f43c48211102a56b447f4789902a100410880a509de355a108c81b04220974644477d814a126a3afc8290ef908461088788885f10bc9648d7b268508463af801f2b5a0842133c2670af51e263c487db0f151e2600f94c313b220ec3c4485189b235a2052c0a51156214447fc8251ab522ae42880a5003e1d7c2ff89f690a302944558851003e56b44fe4851803e56b410895ad10a206c440d8b7719fe164ca188865125623e60978d86915b0f0c26c87209157029440ac8291aaa007c47f85ff0ef915962c985648f5320846d8457f8ec22dfa052c0a50f5215fc40a883590ce007a2bfc7a9105202942bf81b1104a37045c185671a192056412881b1bb11ea641480a50afe175c05285ba8baf56b400f45bb9036326a2bfc01f0afe219c4ee457f8ff2007c6808da70ace27743568b7a8acb138c38545298afe14a2268c4d12a2d14a62d4842f0a510dce27484c883570a7c10585bb018e13649e988ad1156159447c812e829726ec65c4145866e2672091c9d30b5e20d2087c799172102964d080a50792007c08785af288249640d88a06821f206c52740a5803e02941ea85af288220d43d440a59052268451a801f136a2404453881b07e2174c49889d30dde031c0528f550246106c6f3820b053e26a2052c4d90b7a16c41e995851c5e175c08789291256379c4bf831d06e620543ca8f370d0a052c0a289af014a06aa4dac5d3126206a42a7841b2b0a082c14f88a709ea286c09747a98f52007a4d7c10f284e379c3ad83730fd126b62c293da9343268400f8567134a206c2b385d3141a00140b9885118ed26a63d282e2934b0f5443385ff288214d24d0c01f104220944c383d50b5e219c403944124b2353c34c898d853e13e24c3c81b19a921461fc8850906b49644e94789906a366219ac5af06691a7e1ea87a8866b1e2434f84f7066a4c124bbc03b27a125be356801e8f5351044e844f984161e8212fc7a909f1097692c85af003d096e0b8813b04b6066412f825d26f50d269be83490e8125a61cb936492cf01d40a948cd82024e9a087c475119a043a4b0c65d07611e4e0ab879289bf16ac26f492782261664a8344758b8611d2492c3f30f321c5a487c80b2449237e105879905c523061cb88de8f2f0f0c50a4167866204fc3cb40cd8b9603320a7c11102ce053c0c448a1992a0b146524899835a51b20a7c14f10d121e600a80092a8521669a093d2907b0ecc142835a808b0f6c2d9933300890e3ea91936f206904661c79205023120de27889688fc73ca44058f308f1b1704a1046f5856a193410783f70796288451589911e160f7c37a88a08eff0f1ca38477b91323d623bbc6810d8a1d223a6c9171f791bee3bc84388db310e497e463d891e3c2c31e46d7841e0fdc15a83cb0c7e1b2434d857904763852173d4b729960b9a352d4830381134e2ce86a50142307c48b84d28d6700a44e58633079e16943f583f7055e083c296864d004209240da81b705f6))) (q (ReplayFast.packedGroup 6 0x1468f469f800a34ea34ec0051a951a260028ce08cff001464a4679800a320a334c00518e118f60028cec8c7300145d34637800a2e022ffc005177117f60028bc88bf7001466c45f1800a2d622f4c005198517960028cea89cb001427245e1800a39ea2ebc005176117560028e6a8ba700146f845bf800a333a2dec00516e916ee0028d808b7300146c845b1800a39722d7c0051879164e0028dbe8b23001473e458f800a31620d0c3c30341163603a806708cd0d8e1a083628ad7208c40e8bcc8ad31a64362808301a511de089859909e217140b88476857f12bc15f82948acf1c5c38887c51305159644285cb1135153e3f687ef0761081e1dd82072a5d14f629e8b47013e2d4229ec09b29b914d62d28638844b258c30f42218536088411182252219147e0028e611cfe1ba46c945158a2a301c3b08c108a2b1d8c511433f867e20c471e408d811a02d2285c00524151426274847089ff42fc93080ef223513e6074917c89c700145f044d9800a55d226bc005196912d650c80eb01e6426a252c4a519be1d8c64844a58ec21d9464d449b8e5e2842218c89118bd106e2d980c1800a0302197c81d065d0d8e1b1881d103238f21b1cea9104e39021abc817104632ea1a0c341105e17f21a0ccf1107232ea19fc2ab054e353a12bc5b302ee26cc98b9435047e095a060c68901810cbe4118dda85c70014983407f800a01fa15dc00500fe36b212bd381087108a60b883c1058a25cc81a41fd800a32920f7c005065d074600280c08397082c17141bd877a210a097c20f07a2135c2fd824c82474fa41ab411d894a2522057c0af037a1b4c24940a589be029478581f703f2002c4ba86370d5d034e10783fb129212bc052c2b1041e0fec4a484df03f228e425a824e803f083c157863c8023270c06380c318850016414800500220474091801e80230044414801f000a04742de81cb01a607f40528257025e1ab4ad781d103de22b46d441fd83fa04740028829180507f60cb811d093504be08e8005025d07be08e80051052369a0e8c11d000a20a45bd41cb90521ea2097c8291a01047600880050682175c069c0110b760016412800501a620a465b40d3839606c400289ef025e04740e589b30eb655fc069811707e60cfc2aa8186839704bc00281cb003e219c52541cb825e0f3c00f85af100a1d6c4038699023a55fc15d800509b2034c4f79431131a08a443a886506c6253433c88b9125619fc2b489e1120e138c653412f800a283208ec0050395034e0e88005800a25bc8f385d7000b276c00280d30566047409783cd036254040f789ff1466287a097c005025e07ae2aa890083570dd4a808a29148904be002812f0dfe007a097c01f08620474a4881eb10ca24ac0d581fd025e32820d5c00501a60acc3c28685023a0dd426e87e90eb604bc11481aa83d7206c27c41ab903639c208ec55b0009034e08e883501a6276a08ec82901a604743af896f023a034c2de875f11b60ef40f58b71003e56bc6b588510e41047606984ff023a25bc20d411d89fe25bc06981ab023913fe06991e683d7034c0f58821105235c20f5c0d30ba624c44b780d30cd213fc2b3882903d513fe41487ae81a7034c00f410f821e2622069c0d309fe56b44fc40d381a60f3416d82b50d960e1c7c58921038e01241d383a1082646a43a0898f137113fe06981b12b5a13fc40d8c7689ff56b414f881b13fe07cc66a40d381a656b421840d381a6164cad684ff10ca24ac40d88f881a7034c37f95ad103631dc2b38cd489f350bc92e8d4089e756b40e044ef827a454a134c06702a503ee07d826889bf0ac497244d9904a2d6a0fec59303f912561cb95a28863206c5af44218f860dce0888117172d07f609f81fc86c720946424341904a325a19fc58d0e21048e09187f8867b1b2426f41238246274217fc3a705fd0cde295833683bb0f5c0ee43358b3254aa194c5c328310c462cb86dc85a30f3c7b8425582f60952167c1790d3908461088d5885970e9c35e42b982f21f620f8c3fb03e10a8649c812a83bb05dc0ee428382f62652124c7ed049109a651e8b8884bb0b3c707410f8f4a043a129c587135908c62d993170d6a10820fdc6a1167a2faa0f3c06d0ee9072693d8531250906a60be853c833f0d8c10a88c8830b1cdc14c40fb813a163a008c011003d032655880b88023061400882db0192174c07d833d037d03ee07d8184833b0fec0fb86d0830b283412e81ca82a30f0caae95a48237008caa34011803e00442e985ff023604d60d88172823b20a4453411b80220b6c06485d3067e00442ff8a0c8217280409440fd869a03f2082c2a718e503f6025831a8023007c00880fba986001206ac4e913e2109c1b9810480c315ac9fe401180c200442dc82db0192035415785350362281c2c9943110ca24ac483812f09c64ae206ac5d310661a7c00f406180c206c44e84061a3ce20b400f8011123e1fac1e482db01920ffc20981790b5e201c43388050d320bec1d98209033a16e45038535033e026c154850919b5004608d806101aa046c030801101a756b40024061803e1b34416811b0be2061407e85af079220143c393ad0d761de405e81b1033a034c50385350aca208403040d38b5e0f244028787275a1aec3bc83b102f2173c16d80c901fa0344069811d087e068c05e81b101f6) (q (ReplayFast.packedGroup 6 0x24c1d945b98a4a4eec89780e101ca43442319284890f06fc243850b0f72026403f84d707ce136420288cf117607f4198867e890f02f42f083ff277e53ec10484870a17142c26b448780fe0de43dc8fdf09ae0f9c26c8405104a4e42181c6f908421aba064c3db24a21ab419c80c8837b18f403f81d1037a0c0c24383a90c7e162c34d875b0cfe146e8ba89e0890f0744181856f2b5a1b5c3d787bd0f861f6418a887111fa22121c9c6bd03622d1a181c303037a0ea2181c1fd02fe0744ad683030e421abc18a86f90b3a21dc43a88f7117227843ad95b50d323ee435d43038cfe0f0c0e895ad02fe108405b816f079e0b141b081110612060443a92b511720bc43ad88050b5604ac879841121e208741f68392837b074428d863d2b5a21e403f8303037a065c3d895ad090e1c243748720890f065c3d885cb090e4de443f88652afe1a4c4208774890f172c1b082c526f221fc45b88652afe56b40b884870d5e1a7c18a8117107e2d1a0dec7af0fb21ef4a5b887f10ca227418a87c329064c5c369869903790c0e43c807f0b9656b40b8888726f221fc43283030b721fbc36e8487062a1a742b785fc86070c0c3cd82112b8e164a443c7af0fb252dc4418853110b187c2e9487980fe065c0dd85b305a20f3c9f4837d05a11bfe47a809f0b2a3ee42c942e385c61bfa136c3eb02e22314104826c90b3205c34e4855902e1642428c2b12621122623484d50911212685e8e0a8e3b1e644c544a5894a1c746794587827a04fc60b405f8b0e017c6f548439032207c62f4811979a1d945df42638bf2098a3f1d16324391e0e3b187651d2915162a785448e5b19fc1b585e4893b167c24e471d8fe2129466e87671931088611095488e2b16dc0e046e98b261ba41084421813e026c31c437388420dcc5bd4189992e04440c446cf8e2a1c9c8ea4249900a4bf412486ce8e330f5cab3470782261c1237cc09d013e2d1a358c6790d470a7c3344693842216f492e87748cd717c404e85e88c2b207474145e789e2257a2bcc86706c5052e2bc814a88331b4420c431b86360b341bf45238a46233223fd277250211fc895458780be04ec618457986da0d9465445618dca36122a5c36b1305149e4b692c489fb0eec3584189992e045c5dd414f829e15840c444f789ee13f409645158b4a1c62256c7990d2501069518040893b0fccad843e187c20d9448a444b86d2045c335411b87ea0dd41e482cd0bde046c9af44318862354440b8d4e8863206440f8d52875b19e415981d0875317c40d884e287370f0c99f822c86130444a7b875c843f138410f42ad836e2f1a119c1b716e5077e1c6885482fb247c64b417b87de030c42c8fac824f049c8d191f902c642c2093c127238a0574866412782c2057c85141258a2a10c2084c12517d61a8c61c40cb948630d2037c13d027e3072018c4eb0e91000e018839b07ee104c01880830d320eb40bd839b07ee096420080cb04361934ad5824f015a489c6ff81090a4e01b40378071024e105c0ef830900063d947b48f750466225445782ad0e061c749ca8f7a800737fc041869902fa127422d874901061a642bc839b10120ea40ae8f9d00063e4a1d4c6990af20e6c4048ee700063bca0bec0830d32161c2bc84ad09ce3cb2093d5ab015a020c34c83ad0736093c0bd81770b0609649ce917303d2049c37c86150292020c7b28f691ef63b0438e8484819705f40bc80d7006205dcacd8f0280630abc15985e725ce09e4157803107ee0a04225854b073605dc1d4806d10f2204406587b70f062c522a5d34b02f205ecaac854b073605dc1d4958e8a971f8c2a5809b02ee05e45998b4d1f3e2d5a2a5c179179e31947cf8c6e889700c4157839b02ee0ea497388790a963cb2018c2b3055e09e41d4817d02f20fdc01885e7259e0d42018c2b3055e3cb42f382b3055e0a040bb92e7109e01c4032959b08961c1c38680308e0f05e464b8ca717c60d84484444b9f323bbc0b09016806317740188707089500c62ae85870d3200c4421845b0e5a4042421c46726122262396c1611f250e3e64f8cbf17b20e3c6634313875600041894457836e0f342d992fd0d6a1cb405c845710851cb61e685b325fa0434402875b0d3256b41ae81b109c619fc33c85e90cd252dc04f829f0e59210e20383cd0b664bf434c95ad0fd606c40bb83b30586138c33f86790bd219a40b883f3013e0ef414f91ac90830b141b0937910fe22dc08b883f8b660f3406088050eb60bc41de86688bc319e406385be8b634f242f084d50b6120ee1e582b528791d7616281112a2918d62e983610b250aee31a836d06d60aea31ac75d06d201fc36e462f8c5e18d43a44835a53a44f423f928e906718f4418c8170bc920b61cb8ffe9053171409e8956800b00144444825800a2282410c0051179206e00294d6885300142144677800a19da3dcc0050f7120560028fee900f001467e4803800a39823fcc0051c8d1fbe0028e5e8fb7001441f47d9800a358a3e1c005171d1ef60028da08f5f00146f647a9800a381a3d0c0051c111e2e0028e508f0f00146fc477d800a38a23bac0051b111d860028e9a8ebf0014605475d800a38e2390c0051a151c260028db88e0b00146e346ff800a36b236ec0051ba51b4e0028d148d9b00146a646bd800a2fba35dc0051a691abe0028d2a8d43) (ReplayFast.packedGroup 6 0x6bc05e828912ee119c39d837f029607ba006c3ff02f2180426c855726e206cc34089f1035e3d74139828927a20dfc0a58319001a0f7416c84a520360eca093c017093212ac0bc85cf024e19f421f8422824f1b0c349842680c3005c24c84ab0d961b0c2748179036a0acc03085cf09d227c434980d480c30acc0a6402b93e24c3200bc4e9002e0184a5c812703620acc015807108be566a093c01700c213a41ff84d90b9a049c0c281af0836196439f418587fe1a0403a884f282a2142093c1b309b101862a885090bc900aea0a95312619005e0c282b300c2005c2748703005606cc141402b8f6e052c1bf809907fe1a3c34081c10b9a06bc144946720ea0a040158127111e0bb429882d723be19dc8f942eda18e47d40ae91be85af14c425e91fa805700ac93f928524624a2c93c84bd0ced0616030801709d20ffc0c285cd036a06cc1bf814b0d1e1a040d780bd051207be0f787b70a960514153871d18e907be02d82ed23650616030801709d20536381807f0e5a0df43db828303de06c494292670d1e13ea00bc345002e0ac4107837d12021edc0a3814d0e5a07bc28491ff027e1ea20a6c2b1041e051c0568017068a173449b855701aa1b7c16b414787fe213ca7d406188461c0c03080ab008615342a8801d00fe1fc41be86df10421cb400291c680c319f438183ff092e213c0a6814708f2511c03082150309125e34b85510a9a007403f87f106fa4fb436f88210e5a433c8e3815d23f9108e34b85cf09d21c0c0bc8467084615442a68497094e00743f8807f06fa1b7c410872d203614ec4e089368d2f173c1ff803b108a489c0d746938a9e55ca340cff302ae02c233dc07f06f918de28486058f520d8436e45eda25e03c494245d581e603b4893454ba50a13ee07990d089e70d5c65c881d19e5136638182828947334c4118cae857703a4072908a857303ac07890e484af01d4a0a40458382015403f86ad09460ae4022860907020aec40d8257013e0b7e23f912308fa449a15cc0b900fe1ab402a82b926ba26ca15cc6c10d6a16cc3f88703003a01540bc87eb05be173c15c80d1024211c42c484fb0bd901160e0807f008a015415d866907020882251c6ad136614842f5411d8ea604720cac3d303291136088854a869f107c48042e5813a543a171d53b05c900c63658030839b4a2475182ce82eb04fc1b295c480ab1fc438180550aba0072091c13d0276328a064c969024501562ae81cd0d821ad425186c90d8e05d422682e32afe01540d88303016e04ac00290ff101643ea02ac1bb039a0b8c1ba86c10d6a128cac0873b0fd21dc421c87fd02ea1b2439e84092afe0f3c3638055019243a42aa88e085c707343648669039a1b240ba86990d8e0704a1689b30eb6135c26c85e907ce0a9c04f82e30e0a1bfc468867108090b8e153821911a20a9c1b482e3254d07360e69257082a54ca0e6d317089a0d3cad681cd0e7e13ac0e0434f89e616941a7863689e74c5c9d681c1089a0d3c2ee873e869f4c5c1a786930381073633d8681089a0734a20877107321a5a226c7f10e06157400e84f30cf61cdc22685d489e7181498b87f10e06157400e84f3082a0702338c4d706d219fa279c55d0c0a4c5c27986378fe21c0c00e817522da4c5c002812b0f7e02dc18190f721f2185c0e084012b6a1f6c3eb930121fe250432186708c0b1fc4381855d003a1cccac08605285a0702302c7f10e06157400e87332b021b2436381750c0a07042f585b307b60324226865f21d2119a002c0050e0e18da349c7e1283d18163f887030c0a177400e46058bba1cc498b87390bab56040e045b9a62e56d4a0f81c08b2302dc46c407980f219e2133c2cd07ea099a2a4c70303a1142640b881f003913de1e487e688f7167418e811309e211ec46344478be219fc2df84470bd1121e27180c50b7d106e0389414824b106c4108125036e2ef220dc9bd090e106c3b38cf2824b3a5c20d88210b3e3af443892bb103a26f40da812507e63f3c7374487903a3a5a20dc487083626f2243c81d1bb5106e6e18ddb0fea372c410841b170a06d4a8b812508eb2604438441b836e2082195cc970f063aa43b38e928643487c3f99222850700743f8893084af1a84411869c837b0cac8aa41678c3e1f62025c777095e273a00ec63d037a012c12b82830b66030400e405ba2fa068c8f6401d89ae059c0e883e70432234446a88b710c6007419082c50d5a016c23a899f0a9a106a23ac69d0b2225ac3f7441b8d3e1e2c4b585d48643208c3d4401d87ce086446883690d5a4c5c4d9942d0d321d6c00e86d30f5e24ec3c3401d93661d6ca1683e70432234445b801d05c7045c2fd416780fe1c843de836528be233c4888167285a1c1423a855501310a0e0de81c084af18f40de81c10427106c285404b8c7a06f40e886a50095059e03f82e280b702640f78320809718f40de81c1090e06fc025942d00fe155404c85fb0cfe059c0fe404b83a20b04304807f008a204c15d837b009607bc3db9231250e4a1430e80e921a21afc0c8925b00b64a2a025c1d1009602e42e7807f0a9a095a025c9b300fe0c1c2e7837b0576204c2d98177017a1fac2dc87950a4a04e460d82130506012c30293bf0a8614ec284846685071fac27b93c3025a15241418449089e1b1c25842138d7e115427b82128b97))))) (q (q (q (ReplayFast.packedGroup 6 0x53608a81b502990dbe08a81b502f607cc173c81717c90a0e6008bf518be237c62141f3828204540da95ad17ce08a40a082b5022a06d4ad682b3002207cc119c551120107ce0f9819a845306dc08a417b822a06dc0a095ad022a06d40bd855312022f9c29d82b5028256b408a817b0aa624047d681f390fe21945af8111034231da0bdc22903e608cc1058115036a05ec5ea83e9058a4cd408a81b5036e2cca114c1f30466082c0a081150aa605ecad689010186098411481b7169908ce08a855302f608cc0a095ad1202171408a82b318f2289c0db8b48846704540da82b317a105ee08a81b5056605ec5e8817b028256b408a85530a7624020bdc11506ea0fd40f983c1028256b42a9890109d60a6c105823302e20fbc061872b02f6556c37084dd2ac108ce08a81b703e606d414d8b330416167c04d95a510e2229427a8bda83e70504ad681150aa624040da82b5056606dc5a381f3179e167c37b41f3893a2fa20a6c2b301b5045615a811503620eb414d84e30cd207cc2df4115829a018416d83ad02820ad414d85f10cd206642cf820b01363d441cd88750d32242c08a82330bf61d9cab886890aaa20c2119c5f1056a19a4030814d1ea221ec4be859f07820504159842f0852566c97b85e106d610448a34115822a4b2409541e38be219a43098199822217c20a6c14d02830ad414d8233028202dc37c8199075a01840f1863d00fe015439685f102220a0a0f1c0610df2166c2f886690222082c354839a833306d415a823302820acc0cc81cb01b61be405b81e309da439a0f1c6f90ac213545a98bdb18d61674a9e95a483330eb403f84e307e2111a0a0c233056a06c40db83ad00fe138c0a0872d00aa0b9c3344141836e0ad40d881e309c60a6c1598233075a10442a5836f01b6030c1f7817100fe43941838159228e426c0ae81990cd219fc0a0887e86df0ad404f86ba83c70a6c15a8233036206dc1d6854b0d7606dc1d682b502fe06c403f84110752030c11982b3013e15a49f081e324120dbc83e908721ba058c87245698466027c0db83ad056a05fc0d8807f08220ea406182b30ad215cc06d90e085cf0b9c31e4573a6fe0c1c0ac914302c6425a2b4d16726fe44322a5c4e3018e13541f785c90f4e027c3344233997a08cc15a829b18d217a40f981b517b108ce15983ad04660acc1d681b517f2152c4c288708a970ad41598cf90136152c2be8d7c8ac331f426a8c7e8a9756b4159854b112e307c0d08d77123e52fa2a5d5ad056a0acc67c831519ea247c4f3453b883e21fc43281b7056a0acc6448b491ea23182156c2b505660ab21e2c3c7078a2d1a050c0a10d521232292c74f12c103de04e80c509aa03dc42f88612576219428ec7ad1f9d0a9665b82a518f50e7e158839e8a2b494c3f1426786e2099a025c2b1009505ee14f817a86130efc184422987d608a227fc2b10ad10b6616c8a1689f70efc3ae42ff872e0bfa189c39d062513e628a807e896b4a8c03f442f89d210ba12dc3e904b50a5e2ca829689570fec41e41c3838617ca1cfc3fb14710b2e1cf82ca894f05bc4bd409181221a4224fc54f0ba1125e2a78572864f205c71143259046207474243238b2e167c2ff41bd864e06f48b08323232106f619281bc864f0c9c8bd4489a5fa184440044858c62235a240c20f07960fdc1d944798d2a16220e5c1cb13d22f420e5c0c3018a31fa084c7a50395032e08480ca88bf00340dc4345896a286427c90be857703ac84a423f89fe1754abb4095812a0aecaa090e48463114c11f89b30fc206cc0db85d90bba1544232823101320d14411882719dd08c698b86c90e761ad433e8231093e0e040c98099068a117c933925f09fe14c4558959502a647b222fc2a7087f208c63a423f93664c5c1ed85d90fd6149428e823f2b65109e0898e2c88471b9c2b0441d8cce196c23343dd904e30aa1a2ccb917ae249465843199d26044c5e542f5992e0dac1b48e3c85db120493a42d98b4a01fa0f0c061022205fc18180b705b20bb4879836b0bca015433485e903c218f2176c66900c2044416c82ed0bca0efc0bf8303030221ec4be82f1147e17a2178c0550c790bb6030817f060602dc1b5852522590b660bf80b70606018408883750cd217942f481e102d618f216bc0610bca05ac3b1863c85130184088817f060602dc03f812b051243f43b285fa851305fc03f812b00c20444181836b077e060443a88b910ee23dc3ad82f502fe0c0c05b90f10b7e19a42fd85e9044616647dc416b82fe01fc030811106d60a0c1e781ef077e060443a886d11721c0c2d593ad100a1ad43ad841d05ea19f429290f121ee1a8c358861d03f205ac24290ee85070f3c20890f3025616ac292880483df05fc0f78143037507be20a81858bca205c0a6d5ad0c79050e0308111030a552c43a886d028605340b541858b16167c2ce863f1005053615a83cb02fe0d746c7414380fa065c20a821b063e01841df811100fe1cb42f285e90b3a027418a887710ea23dc45c890b029a0bc417a82c7028634dc24485be82870efc08892ed123a57140a18f24829b1d8c3b2863d0c9217ea093c1c72012093a068c20f0d8a15a4068887c80c301fc33f40178c5e10ca006c70300c200342e68282801b049c030801709521b2c36186c709d21c0c006828307fe06ccacd8681261a) (q (ReplayFast.packedGroup 6 0x118c85a80d9243a116490b844f243200bc30d8645271e11cc02b88ef017d015e0038459242e118c85a80d9243a57b430d802f271e1654281800f00ba4894227921900ae19147d38ecb087a11a429585c109e2231c2af89130fbe14dc0b09214817f251405f405d801e001c02e80e189d2074202ec00f000e118c85a807f08b2485c227921901b2487402e916501c2442c03191a502c6485407f95ed0bee045c91187e50f8e1b7207fc61b0c8a4bec49f80bf8a0e19ca031c18b05c501760038463216a036490e8459242e113c90c80570c8a01748ee8531087a23bc4a287c72b9901760038463216a003c06c921d034601b402e92150f96058c2f291a50aaa4f3202ec00708b2485c227921901b248743e395cd109e24f418f83430dfa23a4903400f8bba001e06c921d00b21c9400390b500b207cc00390b5001e154406c921d00ba481c05f910b00c64864224818d02ca485c8ee802f021611cc4d14063817e442c02e9207000e42d4007855700b2036490e843500ae119c7fd921f0c2e1d2c03140bf800e42d4077805880c74424910405d800e42d402c814d000e42d406c921d0c8e003c2a8805d2432112490b861b005e19cc4d1893d08e61bf4085843b23ba09644b2405d800e036485a921d0c8e017400785570aba10d42338ffb243e185c339893d0dfa10ec4748259063e0dfc0da80da800f0364003921c80bb036490e805d000f115490c864508ba485c0078551000e0164392910f00c5017690a8059216a07cc85a800f0aa2058c0b091a50a5e4772007c05d2432115485a80bf00e2003c90a816302c246948ee81a32931003e05f8109242e017490c8455216a00bc06c921d0c36016407f893f25f6492c9c28137221611cc2818455216a042c8ee8543001e157c8d287e50a1a488a0b2c6410c8e48843da920681ff02fc02e921901b2487408492170c36016407f92250a82106c8b193b5244103fe06c921d0212485c30d86430f8e19d205fc05d243211540ff4063a44e442a02ec0590212485c06c843508ce0174003921d0c8a1a24031910b2496443c88c88dd0e06145437e9109240e23a4306879d2449018e02e810901b210d42339227000d01762aa854d0a56042406c843508ce4874322921700b2018c8b2805d04564d2447588f122164e7c01d8191240e07140408e9d00fe019c096872d23ba469490a803701fe0df4423831f017e07d2031c52b01b2487432292272216492c9a488dd00c64e24903938d221212f4910410988ba42d4084921502c2058c8ee91a500fe0d62084c45d216a036402c81090ab607440b287488213117485a84492432015c06c921d0c8a0424295843d11e24e7c0de81ff2212481c474831f0cf507fe85a805903e703a48b241bd88ba42d406c854d00b207443a181659ff60536077910a8213036490e855f0a42488c3e6842881b3036423290b481b30364230805881b30364084855d0bb60534315862d0c16487c190871f19e105369ca86872442195c487410983a2036622992190e061a14074916501de442c084807f029a036491084bd1d9623b448284e508e61cb4085921523ba0df41a3890e81b3114c90c845b242e03a48b2814d01de442c084807f0d061a1401784cf00ae1cbc90f862108fa4e3c46e9389087a14ac9b091dd0a62489490b802f00ae157c08585a9044e4aac06c8525002a00249fa8528829b192c32992212212481a084c5d90bb6042422992190aa2116c07491650d0619f434284cf029a4d848ee414da42e00bc02b8fa90216036436386b70932240424f8531244903662398089242e487c3a2862122124ee406c938f240e003412c88dd0ca60c7c37e81f48213155c074916500da4774077910b021205060c58ab482174fdc084c15d234903d643994ee812f18bc970408f837a04542a881412b5a24041148109022a06d414d813d0336220c431808f02aa103c2088409029a025c15680f51e7245540b185572282010c11a810a829b0acc0a08115036a0424ad68901027a023c0aa84eb056a05348ad90df01de425433680071fd6115422e846522a245648ab803922b9023e0a095ad120204240cd887f10ca08a40bd82b50566023c0b2959b04ce07fa0b2c08f028256b4480810903362204436887f10ca04f4114817b022a13ac0da82b50566036c8ad90df01de059484a810d0cda08ca047c1412b5a2404084819b10fe2194114817b022a13ac0da82b50566008c0478965108a3bec0f9858508da145c0ff41f382820454275822902f656b415a81f32606148c119c4f703ff2d2c6318f511935023e011959b011d042608481bd822a06d415981ca821304540db8141022a56b4119817b022a06d45e982b3056a0504ad68115036a036c130852b07920ddc084959b0236099c0ff8bd5037a503409f915f17a21bbc5ed411b82aa008c9e6876e82130acc15a81412b5a04540da80db04c2094c295829b02360554084809b21be04fc5ea4109966e2cfc0848b3a84a70ad408a81b5179d046e1e48141022a13ac0da85a3056a0acc1fa82cd0236094c26e84b284c30a6c173828283e728bc37187dd260505ee2088115036a0acc06d836f028256b41cd890103e605ec08a82b505660b6c6438c7504c206dc5ae42db8566050408a81b5039656b40f9817b0ec60b6c1b5918f0aae1b7a1cdc5510229) (ReplayFast.packedGroup 6 0x5040a388fb029b21ec2be85f0828f11a4027829b09da133c2468fbd0d32278c34e41418ba61aec2eb83ed06120874253412f86061ebc3578639058a0fb4184821d061d048e27681ba823f174c2c98635058a0f0412d404f8dc213b427484cf00a6013a056c49301530f340e3820f0152120412781e9059617e439a404f89da013c27140538b7e014c2f440a18c7a17a42df87630905014e2348052809f013c0d886e109d213b426780ad023e031c05b812300aa028428f86cc824706c40638123025e0a7c33c412f83620c0c14d88590d3a1b340b58288818f07bc2f840a1853601841e081b125821fc40d584150b7e17a448084690b82048c08889350aea21dc06388f70142201a091c1b1032e16f414f8392823f06c4381801d258201842df85e90be2044449a887110ee23f447b82e50fe6146c0b340ad89d213b402783f90536018438180ad003a06c4398811f092627140c6411fa5820c0c2f8899310ee23dc08b86d30d5e1aec28d87f305c9045e2df8fbd0bd102b602781b10e6213a4276829b144a01840568303022e0154a8083b50be204440c085bf0bd219a43a6863c822f013c0d884e909da0a6c5128731015a036605b85f10156034614485e4815b0f2c0e3852d041e27141ef40ab836217c4181805d85ae0782027c73109da013a029c5c7018a4454199404faa6605ca013c4ed004d00f60d8807f0255003e027800f006e009414d80ab00ba06cc5a7811301b232ec4aa88751172242c056803d07a2322c18880530132154c65c403d841e0ff40bc83b3007a1942056c3c7041e0ff41618397059a0b5464580ad0ece034413740d983662d3c0bc87eb0b4a0b3c1ec89511916497443b88f701b20bfc40440d9841e05e43f5895111a6047a02ec0ab009e003c02e8c6701b22d3c04d889710ee23dc08b8cbb0b4a015465c8123191604642a8809882470f54a6192fd023f32b434c82e5195d045e055804f102e12e206cc1b3009d02ae15380ab00ba208c63a8055029902ae155803702f2009414d80ab059a2544167803d0d7102ae027803703660aac00780ab16b6325c1b480ad039a33c2056c7f10ca102ae92b881d1046503a027c50b006e013c012403d87fa0e743f6803c8113245c172400f8156003c2ab8cb0801f0224153800f015a31dc02a843e815b003c055808924ae337c2ac80890156003c92b882319e5003e15580ab011201740078cf12522208c0b240ab811200dc14d850b0bf618f4107833d03a102263f881730112156440e8cb08113207465c80538fe20d5a027c71503a100f606881c6806f00dc11b88152596036492b8356806f157440a40359e6a034a012c0270bba0092013c1c1042605ca012c027102a142c1078025024606fa012c027038a00d49138027004a01fc027884f00c6223a01ac0270f72142c40a829b006a25640e2823e806b083c3dc800b0012240c09784b70e360932013c0350aa200dca2d855d004d00de01e803500ca15742a88099029600da01ac551006a00f62ae837e806b00942ae8099029600d201bc7b700ae46440759284806b1edc02b9284804f052c1bf80990f6e015c2f64025804a009c01a804f0b62156c26c40358aae009601280278536133c01a823e804b00d401384cf028e03cc027855d0aa20264012806d00e242ac86385310f6e4342012c04f099e00dc0a38089004a00f49ba404f9fc2142a01ec4cf028e15740de857900b900de05680ab0a164b2c02e855d08bd009e01380358f7215740a54027806a03c4232845d08aa00dc15c9123224a44a44ac8065096e186c013803d221a43cc029893f25f6222c09b811713a900de22a845d08ca03ac913945b230646148c4804f02821914394861b228e00dc2158672806b03cc267829b028e08fc9fb909f023e116c224834d1ff6432c86390b7219a00d4029933903b1047e07984cf028e0a6c11f93f7213e431401b811f2196119c394861b295642ec3238673134624fc23e92fb1116433409b87dd022e076c85b411f81e60a6c267823f028e2894833811f102a142c03f81bf03820ffc1078773031e4b94127872f0b61047e22990c7011215742a885d90bb6026442790ab0a62434432b9027023e11c424f41c580fe0de2097c23f025e0de20dec089001a035a0b2ccef055632e20a3c29b028e0d143dc829b0aba05920a3c29b02ca0de42ae807e82470a6c1ff8147035e53bc2e6807f03e5039e15d90ae80b30a6c03d805901ce03cc2ae81bd02c901660e8807b0536048c03f8059068a07f41b0867e80b30a6c03d812300fe07cc0e2870311b2039c079837d0f7e1a148ca87490bbe1f7433c893f00b256a414f84c483e71ee41bc83448247157414d807b02ca06d407380f30245071607380f3037a0a6c07380f300f6236403f81c50376062c8a4816302ba0d148ad87f706f907161fb81b1031a00344ae855b060e00148a4418d831a02da0dec1b502450636107885c824715742a887b702aa46648ad80f902462f7a0b2c37f02960d120a6c81d18ed042e4118cee8213207466a41058df613e201fc03b007e20b207fc215041e02c2070c7570f65036615182a4817f1e64424405d80ba0aa41558c6680bb041465b40578f321e94654402f808e119a007ccb10556336a003c007089e486422c921701b24874007802f01c203fa017c00f000e))) (q (ReplayFast.packedGroup 6 0x1740b241aba166066607580f122c254b4883407982ca01e40c6c05d037501e60b2807f0c6e0744381801d079604540d883f900c217c428483bf262605bc2cf87a910e20c041f682c503a62314104883b00f10616030931310e2074445d806100aa0cc40f540c18b1e00143d0403f807e1202043c84318b6205c62e406380f603b407989f3220501760db805d00a620ca02ec1b700ba014c48083cd0362156c03f84e30cfe17ec2e2870f03fa018c0e8405d836e014c2aa883280a703040db807f03a20f343f88087262e01741fa841308ae05dc2d988050c661fac0f882092b5a1a640d884e30bd216fc33f84d500a5039e07390a8818316cc0db80c082f7386c3be92571c560f642d2886725fa384434c8185172e0b9447d887b062a05ec6d441858efa219c0c281b317b90616708877d24ae215c7154181aaae132a0bdc4b5103e38b20b9c423067505c62ee846682d701544118bb4829b1be4693809b1741050e37a852c822f0d941b68df481a3169436c400583a205340d885f103de05340688185029a06c42f880d1000a078418180b705ad0346002814d2afe18f40a680d1082a0742068c14d01a219a40028259075a06c42f8825f1ea2074443b88f701aa045a068c14d0cd207440d885f11ea221ec4be86b1011e0f1c2cf837500fa1a1400f850e800b074406887f1026a17c419183c700fe00140958165011e24d443a887b121625f40a186df1042157c8dd87fb039e007c0f786990e921d1434184af0d61050e047840103560bcc03083110bf503460b281b10be203440a181ef0d99050e0b281b10be2045402a95ad02860a2434e40d182ca04540d885f1043618f402a95ad01a100ce2cc811309e2170c0b783f3083e56c438b871110fe1e7c432831d0306144423d862500664e3c425876c82cf0fcc4144165829a06fa0acc07108cd053609a81c081fb03f4219411f823e11e20a3d11b24c203948be4135836607440d981b109ae04d431e80551046179209ac7f1036604d2008c8170021031e0638d1682830c6c1c0412f888a52e41a94127903e0f72091c811170d047e2e5858881b318042fa81ad091103361b9812b137a471a05fc0bf1335031e4118d2c815b015c4cc40ab88fe0bb416f40a587760ee45a340a1884e2e72043c549003901f60478421016e00f2031c17b2a01017604781d080b70abc1fb820f0796123c785800312064b5c12682e123c5013e1ca9436808b12f425f918c807b01141fc87810ab606c401e800521e1011652284e303fa121c871932d2ab204ec880402783821c0c0478027003a0bc40dd80c701b1009e047801f004e1a143a4869900fe17a42df867f0be2022418a402780fe013a00fc4ed09d2009c022808f00fe007c02d805d009f1fc402783cb018e0df46c7405d8e0600740dd85f100c2050c08880b7060643c402e803c80b7011402d856f09da007c419405b89da13a401380450362138c2f485bf0d5619a200fc4e909da01fc022808f144a1c0c02a805b03620f34522801d00c60fdc7b8801f06ba19fc271811f104a07f41e0826d11e5018e26785e90b7e138c0668678803f06c400f87310159016e27484ed0cd6011427684e9004e023c02a804f082a133c3818a09003a018402d85e90be2138c4a983f9017a06342f0405b8bd217c40cc895321e227b42f0404f80c217a42f8811f122e0c52022c4ed009e135c022948327c90116043807d09da01fc274804f0ce2009c0528055262e0e043989265037e01140318159236642fc0ae844f0b7e028402d40a589da05ca050c4c724bd021e276804f09ae18249f2407d89da16fc27484ed0bd213b403f8671004e135c33f8679076e0f8c202884d119d01e632692c100f2018475e88550a1221dc30288f7024e1a6417287ee80f314242fe404f89da0702013c027009e13a4276829b00f2142c30c867f069201f405b83030be204441df818110ee23dc33485e90b7e047c17280550376088c055812b03c501f603c829b004e13b428586190cfe0fd435884e9144a133c0d883cd09c6291420980a10fd626cc98b86330d3207c4104805382e219a42f485bf00a60ef404f846906661bac06286ed101e0a3443f807d113a22c4043822f05920292050c12301421792091c8590d99047e33485e90b7e3ef431e4079804e013c27484ed00f2205406380a9882a15bc41940798536289405485b700f102a606381c0814b0b1c0e1407987f60f5c10780a4804f13b40fe84ed00fe009c33f401f8362007a013c4ed09d2013c381801d0246009c0d880a906c20b141e084e3027653241f5825b10fe220447a88bf022e0cb40f680790cd102a627484ed06c20b14381801d078204bc0918027036201fc14d8a250ff216bc08f85bb0b360fdc13688b512e20bbca7e8a3f03a61a6435d80a904a104be2768141025e16fa0a0c4ed03f904be013812f09da01fc27487090e06007409181b10ebe17249bc887f11ea3ef4390888310a6013c30f801f042104be0918027036213b4381801d0fe204bc4808361058a1a9c271401f87ee007a097c4ed0e0600743b1855509da1792091c4ed038213a4276812300fe013c1fc829b025e0f2c20981470d3219ac0a085e8828f1b543a041418e060074960814111f63ee42df41418e06053400e412f89d213b403085090e0600749608303025e) (q (ReplayFast.packedGroup 6 0x65c08b81b902fa030c0b28181035b01e44804181811e0fcc395887f1102219445f804b0302462c40b8e4a830339347428451062a0e146e282eb0c3237da0bec0c3022e2edc40b804b1769030e08b816500aa030c5da8079175e24940308bac818701240b2863f00aa0fcc0618d271a7201e46998477089a34c448f8d048187059408b80c90d821a641e787eb011e133c06182d102fa059402a84cf06fa27c4082417d811e28940f88209197a307c3cb887101d64ca2061c049038a18fc0a6808f032e036c46c807b02fa030c63f417d8786132c0c0887f053e21942288d74822f01e402e8caf030e05dc0b283e702fa06b4ad0887f2576227446788231c96207474287eb01820f6c98b8d390d32027c15383b912360a741168219022e36141048a411b8506b64118135188105f60b2810980aa04220b2c1af030a074c0be8bb300a6059403c8e75104606b425a942d026a325c736844b187d05f60e9818502fa01e473a417d83a633142ce8185035e075461f847707e639b4ad8817c83ab074c0c2807f009652140b241d389c206140e98c2d00fe059402588391c95074e0c281af03a62e84029882702c9074e0bf81970fe201e4722881f0066392c50181b8830b13540c241af835e13840e981d5035e13547418c3f17660f1c2288871257601e41a741d3835e13540e9805d0c2a05920eac07f02ca06bc26a861503a713840d7ccc509b620647264157814606ba09dc4f10226060c2cc82e880df01bc700813b18a102ee0ab8155026a02ea0e8d1cd0e4e46da0e7c0db010b073c1e583f700060abc1078f0b0caa02149ce849b2635021610782af07ee105c4d580851259073e06d8903141600061e582af041e093400084930d320fdc7f389aa8233046464b41cd8256072c0a484a52299071e0568cf317ca2d7430c85c3101a04f44598c98838b56b431f80b68387023c3a340c798ea208c63340ab8156031a0e0c3a504ee06f208ccb5b19de336c08c8ce2837f0c941938e24822f045c71183671bbd06f61c086d106fd06ee024840a836b160c2c08519020d06ce40b8c2083630cac0c491d0835b331426a8e80831b382c4138de4830b136c662417185ca23cc47d92bb10f614720b2c165198a136c707416589c2135471040d181a2059489c80ed21ad059607980f12121034688f926d01de430a002c0d10009056e97f8004828b08c40024131a4e20012018c031000904863598004822b056c00240298052001206bd5b3000903264e580048183495c00240afa7ba0012054c5a10009028e2e6800480ff06d4002407d89ce0012036c5db0009018e2d380048093169400240418bb20012010d40929720a4a00fc0ab0099007600285a702ee083c1eb805d003a0104874801f2b660e1c38c80a312f200841fd894903f20b4c12a8545000a1774002855d06c60ac427f84c880430014a2385f50bba10742ab8432803f008402e804b00820f5c00e820f00920fec0fc8a0112f2007c15881dd06c50126002802100ba06cc02083d7003a083c0bb94470c0204c4138949d00910086002805d009606cc1eb817707560e94a4e802080830014020855706710106002855d000a018c00e8069070e01740fb81b30bba155c2f5804080c7001400e8069070e01740fb81b30bba01dc0bb8467046201060208062803f0f5c107801f02420a82010c20f00420ecc000897506c5018e002837b11c6154404c815500c604fc09e823d05fa20bc6104063a156018c8f64049849a012400f404185620d8a00ec005003a157402e84f2803b0074025804100da01e62a8800480db001435f805d06f6238c1eb92570366026403680810aae0ce430795b280db1edc0aa806d23fe499c11e82ab00dd01b60aa8145017e03e415591ec808302bc020800502ee155c2f5823102e20012020c00500960f5c2d380410aae50d44024041800a01742a8804b003a05b41bd88e3008202b4012926680830174025801d089e0dec471820f262e0774123827d012900f62ee8004803b001410781b307f60074057803d285a14d42f580410d7e240c14c86550cbe05c2020c005007a007429a87ab285a4c5c12a83fb07ae083c2d38041132e56cc123828f00da032201ec01d041e0fec01e80618aae001201ec00507ae169c0bb8248803b00141fd83d7041e06cc00e95b3014600f426f82b109fe126c147824f244e035c8b9807102e100f602e803d06c5012e2ae8004807b00141eb8177041e0fec4a4803d0bba012a01ec05d0ca1009e148841b051d00760bb820f07f60f5c4a4805d004e00743284027800a01740d9949c803f083c8f492d6803b137c25786c50c9d001e3ee90a70e910016013801f02ca065c00281b1003a17c403c8007030a1b4a003c165036217c40308079032e00742cf8ebd10ea22e4438816f000a142400f83c5000e00f416284fb07da517201ec00503f9001e2f8809b03a205940308111003e01fc08a870300fa00f43c2868508e60e2c18384a9000e46d48dc81d503ae4e3c97485de80f305940d885f100c2065c00e859f1d7a21d445c887111761fc4002850900fe1ea44f08331104215343b0401d83a21c0c00e831f000a03040b280530375009e0c68164803f007c00281d102ca02a40dd401f80f207440b28115003e07440d686cb004d06de3a3862708cd007e00f8576835b) (ReplayFast.packedGroup 6 0x6f415b8747128e0044051806100f23a7430085010cba04d434781c30e924b2c01b81270f7e05e427987eb00921b1c0a3858900aa50ac005884482fb00f4063803b037a0adc3a480370f7e00440308135035e18042fa81b709e61b1ca8e854702f906be01e80c7007606f40d741c3807a031c01d81bd056e1d1c33081ae837b00dc3df803b00d9031e33e8465006e049c3df803b002204d401e84f30182041415b8381068a223411f405586fe0ff40de40378022070c0308055018200ec01b813500f202645ae8c871972031c66e83e3014a082c2cc820701f60c3c1ae81930eb60b0c16c41c3809600ec27941bf979a044c74b403b80fe004600881b9007606ce35681a5809613ca036c0c109e500ee02580110372036c04f803d09e600ec060806d09aa024e6638823195901b696582b722fd00ee0f984cc802301e402e808f009601840368011012600ec66e890100762f9427881c726e5024e047805d009601840368901012618640aa80db007a04f40e581a500f604cc5ee41a580961edc03080db03964584232951f021e044c0ea409381b61b7c0e6406d80da017404780db007a071446c808f01921a6404186c1005256b406087eb00da0184020804b00ba00f474e84652a3e493c4fd8601286a14040d285890366024ca1540d7a40242cc0779106800f00f400380d7090a544446b41b38092015424486990fd6023c01483cf080e020c9c38790822b035c08a83811181066e1948bdc827b04f40f782fc81e324040f891a1233e03c4875418b8b8a04f408985990ace0e0c07d95c50f8a13420b1c09f19a1057e3b98239214d056687a815d2205011604f804524f607749414045808a078493e40c3903e030a0a6c1bf1c160db46f140438086569c058406580ca0562099cf4d0335049e03c803b824e053401d836d06ce207c6f14127807605341a087cf0f921efc1ae881f06da0bd471985c3123e13e471587790266249409341339c6604d410e81331735053601d836b103e325c671807f029a336c48f881719e105364928be281f7256c19a403b8fa61f3c01d815f01f60324014814d269e070a07dc7bf06da023403081b3295a198c01e874f21b61d1c07d87ff04c61e443db87eb013e062c9499045252a13040b191928317027c01e874f21b61d1c07d87ff04c61e443db87eb03164a6c82b84c702c646520c5c09f097e12f40c541b3936613e4095837323ad062e13187b70fd600f43a780fb21b61e443ff8747233641ac0b1c5b518aa290406d40fb8e9e00f486d934f0e7d00ee3e987c902be03ec3e7803a81f7030401e835d011e56b41e7836700ba104c05b83f501f644ec89e912108ca424a0afc06106ae24041b3836b00fe205c0478c9b0c3206cc4928dfc826704cc0f5403b8f7e00eca61819280770db43df808d007632b2046c67d020a064a01dc0c100921fac01e92a500c200ec901815f23b20e8c41a818b105500ee0209071020e00ec86c816323b250e41d188348077117441a803b0119088608284f2843b0ff43c48f3683d7149c19a414d8d160532093c12718b6208c0f5421b813200a448042198b061d620e4c531039212fc8c84215a3ea03e493f421383120cac8dd420987ee0f2c30140e387ee03ac07182092265084605f806f23e1082601d945b29a2017407f41c3807a070a0b5c06f02d5074e2a18154839f4ee40e7959a837f0d9caeb416b8f6e02fc859414d8c661492091c1230e261c949374123a4d21c3493540c3904e32e2054c1230f1e15fc5c2409f80f202a403f809f042202640618b9500c2386c10488370182369c68c84f9112e1d6c49340c390460842054cbdb042201e40548061042902a603c83f30152084406180991046113410981be8187030402487eb00f2027c10887bf011e56b40e2802901920f3c51280c3029a1b04020806102d60fd430c87910ea20b5408f416b84221efc01e87b7095a44ea054c09f167e01e404f8211007a2ebc3cc892503a62eb440b88230dc202a45db8b95038656b406081c500524d3c0b5814d07c9085610a88171cf106fe6128e1b124a387204fc05d0422208c10887bf037e04d4612817f0422030435693171a3205ac7078699013e086403c818684330fcc3cc813d083e1f5443f856d0ac644fa10ac215102e39c210ac817124a310a109c91f1b4d08460258cd28413205c71241ff80fe05520fec3a104c907e64288295289e0e6405a80d68023004426641f38022208c02989c88207091408192f883e3076409e81ef827e06ca055c251015507b619781110ad507ae0938c288157088405541e980c23fea0f1d47529621eca0f0c4c12309077625e84c7230d076e8aa918700be13542c341d985fa19bc62941cb81ce01640e5915283af3a7413441d5a282452c3e382fc83a70fcc2b2841e835f0adc4fd4181814606e20bec2b70b21045e5a28f5117e504263db865d0f661d5c1a840c38212030c0b5804b02fa06047118503102e045c712418180fe30b4620809d0306205c43a8c43121600a403c875b066a30ea0bec10902fa018470d417d818601fc0308bdc82130594084816b080201840df8117822e059402a80c100f202642e1817d1c1e386c14b825c82fb170c4118e4b1cde0a5ca19416b8186045c0b28b3f02fa2edc03f816b172905f603f881d17290416082815a8187)))) (q (q (ReplayFast.packedGroup 6 0x4741be400d807a236451286df27fe12ec17d874509aa0a1c78f83b28017001c002805d00c2012c047809f007a00a4005800d0976236406884d512064cb43e08129227601e487a87b70c320522006c00b000a00a4003808f013e004401e88730976135488e913921ce1f3423280e2801701fc0024007800a01fc002808f144a004402583f7007a001c3f58049019200a41e789f1001310e43a987510082047a003c4bb000a017404f8be519e62d741f9877e800b0694008804b000e0dfc1fd8381000a00f43f5891f020a056ca6184f907aa1ad44f881a928fe11c42168273030201e402487eb020e055c0dc400780960044003817901460ffc030800b0012052c16681a50fd6012403c810529860f54300811f11ca0872004c00f00f60044004800702f20ffc005800d0146012c00284f300c200f43f5804900f204140ad94c307aa1ad44f880b7012a09cca14835e801f002c025809f007a004c86484d5001d004e0088009000e05e41ff800b001a012c002809f007a1a3c009800f89e6530c049400d807a0ac479a89f10cca125a005c04b00da018400281490016001c03080050256012c0c98009002200f484f91c109e6003c07480ef2366451c8798281016e1b1c39f400b80f6001c03080050256012c0c98009013e004401e800f0016012406086f10d1e115422e8013001a46cc8e091c3234e43cc8df91bd01ca00e48a38279235d003601e800d0d8e0132009c4d50df2449a006c0af003d002e36f80cd025607b419791c3238e26dc05487cd0ed60492004c453000a06e400486830022003439b828b0e5e12bc009801107fe028c0bc804b007a116c0d280490b724e0400c800b0121004e33e804b04420e02006c03d001a1d1433e804b000a11940d280c1011a041436380b7070208fa006c0090346028c03081790d0619f40258011007a09e439d81a50092122408285b925fa116c303838127022304a14800b801a12c2004c04b00121cdc279867d009600f4046810507020112004c4650cfa012c01e8009034a0234a6183810689002602584f3000a0304082803a800f06e4002c007000a012c004838100220dfc03a844308820674a568014800f012c004837f07020b341e98011000e0ac400281b3026a018c03c930d261e100c01b8966801300140258135001201e400883fb2972002c7da82570d1a04ba005d4b900220fec20c93cf0cc60382004c005009606cc09a809f007a052c03c816d03a6026402b928523fe135402f4007800a00440038009000a012c0088075088601dc2208021004a0fec08484188013001402581b3002200f41bf83fb001201c403580770882009c10780f8801300140088007807a01e40154005809606cc09a806302ee004403c8013001201cc00d800507020f4c874800b2772001c011803480170f4c01e89f100c606547e1800b0352005c00e854e800f012c002838107a6006c003801100f2004c0bb8073059a514c031800921d200f44f881b3026a4ee401185ad08e202d40a0804708ce01043419381057d008e01e89f1289e06a42a78097003b1a0c2334005802200f400d89f1009601e40398013001204d4027802f0156064c00284951f6a008c0408344800b00440098073026a00bc055801d0366018c05e835505aa00140d240ab826a05dc1e9935f279a046c18984a0809f004401e801b13e2012c03c807304c652b4070854f009e0f4c1258b14809f012c0088079007a006c4f894ad136603843d9826300e6004c00481b302ee00740c981e503c61d143a4804f279e0a144a4818f08b602aa027c13500c600447da8153279a069c0278bfc8037012c03c8073002600240d98135002200f415880b900360e040c9804504f600bc084802302a60204aca8054805f15c420c401b80220ac40398013036604d4031803d07a643a400d802f017b054c01bd3cd17f900be16680110806088200dc3d302ee098c00d85ad006e0af405a934f005d006e005801b033d02e6025807900e6004c00481b3026a05dc008803d12064cb4439827304f23ed49dc8419022a098c05c838105f2216c1828fc3061a03f40e084668173546c030812c80e702640d98135013e00f41bf814b02aa1edc10a806100e602f402b838f09aa4a12039c1c903b612fc8fb401382ee004401e839507420e941fd842d0296009413e827f0089002603080130012012c03984f300d204d443981b300220ac455889b301720b04a45868d252e031a039c1b3009605dc01e84f3028a17ac2334013801201e40258013058213ca009c1b300c6010403981351f6a004c0bb801105321a341cc83af042e047c23881b5002b26cc27940098022012c03c802503ee06cc00981af0de611c401e89f100c200240be8418801306cc00480170022012c03c802503ee0054009813502ee00f47da82690b1a013c34180d301f32ac446c4017807a005a012c099026a0dfc0a581550f6e009493380f923d906be008803d13e200240098079009606cc09a8745112606bca1581b706fe052c23780c7047e083c3dd41b783ee0a441d3821706b605f6020817c835f3ed401181e7279a07e20bec06302ee098c24f4147818a13ba063c03d06fe052c0224055807a025201dc0b7009600f41c08193012900de0318194802300f401d80c7037a0adc33287470e0205f401e80c70076) (q (ReplayFast.packedGroup 6 0xefc005c00b00fa0202005c04b10ce00640058e16802b02a4025804f008e0f9c00a805b123e01f404440158096013c05480470776000407d875b026213e41ec809100ee081a009c0150152012c251800100560c7c0268013009e011c40587a30f3e05bc1dd806100de028c02d91cf2a5e179c2cc80fb00d601b402288710c4a00b412c878d0a0a11ac18b91b08027018402584a309b6013401583fd063e005405481790fd600044138e2d0142004c3d1806b00da0114016825900e6536c28291cb239a07448d8843704ea07d401c82050dfa36c48e8893d0ed219d2026c0150152012c030806f009a474c05780a280df012c25180a90002001c26d8867009e011c02d8077014a0f9c07d82070eb613e4048404d80960004295806f012602a4025800109461704027804700b60134278952f118614ca049c8270027012c25180a90142004a026c0a90096000425185c1009e011c051805b02de473c278952f0b32130ca01402b8152012c000852b014e04fc055804f013e011c049802b029e016c48f804c81570004054804b0a561edc00a84a309b6018405591d3015f209c05040ab8002012c3d280a6802b00f400a80ab015d00560548015016602d6030812a8167012c000852b09f21de4186821c802b0ff401e80a902f21fac0d1810100c204aca1c8fd3059a005446c40ab8096128c26d810d0152000429587b7014e04fc05592010176247c3c940ab8002012c053813f015214ac05540af800202a402580a7027e14ac3db804f013e011c049802b00b6247c3c9837b23fd02ae087833707760f841b2886e815302a400dc04b003502a602e804b0185002e34c800a8003012c00081ac813701fc0434099903233ca000c00100f20262044c4a3009e00ec02683bb013a0f9c00584fd0d32006403b402180321a6425180a90042002c17283bb11f605ec43d81828103388c0278e1709a6348a031c089173900864138e16800301fc000800700f2219c01080628003000403c8062800301fc000886700f20082007c2a90786026c00781df125d008673b802118a6351c1f9800e800300f4029807f0192000400b84cd01b6020402291968153209c4e34089904e011a005c08908a10006000800a814f00040c64037800200da051c0010631027e000814c806b000401a409780020612043c001010d00c600080308127000405f409180020bd2047c0010311023600080ca810b00042184081800205ca03bc001067d01d6000892280e7000406f407180023b3a037c001129d0106020938080db0004971406b80024b82031c0011d3d017e00086da80b70004749405980023a2202bc0011a8901460008c50809f000471e404d8002325a023c0011795011600080dc8077000466240118002316c7498011179500e63f58622806f1b7c10940358dbe06c2019c001023100c602480d8805f062c019402d80921222004c04b001100ae1dd8174804f012c3db4025830e2d02011c00117c500860c38bc4803f00045ad401d8002336a00dc00119dd00660248722802f219c09040158002250a009c4db0dca473a008c1670065003e15489b0801b012c00080c3021632da005c6990096002c6628bcb1a9e307c43b88f705ca3a02005c04b268a1b6c34c80b700f2018400584e1001e2d1c6a38d3f0b3a04ec2788183084a21d4485800c801f012c34c86db00f201840059345016e003c5e28011177a165427884e1268a1a6424688f311f623dc4518bb50b820e244d383911195004602584691769003e15484e100c201e4025859d0786307c3e8903f09a61e5c385821f10e221dc43a802d071a083402892bb11ee242c245848d084a18a42b6800d026e3a2c46e872b019d003608985130eb613e4095803d05b9002e9a28d2d1752396c72982a9078603ec2cc875b02a213e4014838d1b7613f470b40098012076440f800100dd00260aa87b7007a48040aa80090f6e10448ff8127011e33bc5f28ca919ca1c4c3bd40098f6e055401e920123e203cc0d5400780020592002c1550f6e000405f821100de00140cc9200800b05543db80bf042201bc0b580f32401000601e8011000a023c1fb800100fe001c1e580310eaa083c296895d2b860214053828f1076126c06a8079073e0c2c17b815f0f6e0862003c079000a000404780110012018400383f700960174a8f807f01ea00f434781fd06ba01ec0ff95ad1202027c078813d02d221a443592bb12222194a4d819b022e06fa004c00700961edc002808f03fe0004ad6890100fe017401e80092b364ee409e80e700b2015c8f84009800a001c02587b703fe0004ad6890100fe04f402b803d01ad001e0258005011e1864003800500c201740a44007800a023c30c8061000256b436f805d02561294002807f011e00f48dd91d101d603cc8a68873214900060008011000a0fdc02e808f016e02cc107852d00fe050c02d93c127720a3a000c00500fe0044002805d0096001c296814300020df2003c00500ba001c00486f909750026002805d018214f2003c00500fe002c0088005011e00f4030804b000e082400493ff08ca1d22004c011000a002c047803d13e228941fb87eb009203241e78008800f002c0088005011e00f44f88007144a018402583f7013e23640938903047e103429c8975001a012406486b500f2041421c840b1f6a) (ReplayFast.packedGroup 5 0x99cafa834b04f23bea005c00d00fe01e40308ab5279a0054025807900c220ac006807f156a4f340058013005100564d582670011004e0188009295a17ba005c003000e07ec046805f220a423c0b0912a800f012c0018007001a002c03c80610096003400980270e9e003c00a95f10af500560068013001e009c0038067283612dc27b400f809650d40074013800e01e40eb804b00060184006800700f200241fa826b02721b7ca1a80490fd6014c06483cf02561a6431983b105aa0d541ad8411032201a40388203010600fc255804100ea1244011812302921b3a007c04b0dbe04e41e781ba801700a4043400780fe0032002c1270001000e000800300f60052001c00b000601f401d8013001e018400d84752451000e000800f018a049c0018007230e01840258197002605fc00780c503721044005801b229204ac1b880790009001e0008003024e005c005801302fe003c0628197000e03cc077807900c206e400c801d22fa007c486914503fe1864047401f802605fc007812b061a50e40a3821a803b065c009817f0372003c062840908223d0c7a2801b228e040c021401b8016004c089801c8033438c20880948007012c00b800b002605fc0cb80db265a240c00c807900c23ed409481b9003e03cc07780030036103c20882af00661dbc004401ba202057487840038096065c06d801302fe06e41fb8003265a240c030812900164f449dc80ff039e219c1578065003600da00fc04b032e036c009817f003206e41fb8003265a240c030812900f23ed400b800b111e104429f80ed02b24f449dc80ff039e219c0328035003707a411d40198002012c0cb800f01b6049c005801302fe025c01d8991013a05c489386990372104420680c925ae02141e183f328e1005e0008015824e002c009800f01ee00ec0308079018a04cc02c89010ed6219c1e180568027003402e800b003d00460018a748013012c0568008801f058c005c81f0003000402580a9001600443f8807f001e31045da841f005e21fc7378865123e370c08883150342392c4338d38801f002c00880c90d3201fc054804b001e2d140098867002e30dc5ff859d013a0892009c04b0016004403f80a9001e2d14014875b00022fcc1e1806101f62f72007c0a900962d74009806100160044433801b0002526c43f831d00521d6c064869900960cd40078d3e8027012c00d8857198d0046008800b0096026a008c0010152012c030819701320042005c04b09e6002c05481b88017012c0548013002a00ac00c882700160f0c69188670041002e015804b0016128a015c0a90096018a00cc91f0096005425188271b62))) (q (ReplayFast.packedGroup 3 0x5c5e9883700f22f7a00bc003001a01745994011800a0034008841100062f7400a800b000e427c01e91c101de03a487993b9228d003e001800117ba002c00a8079001a017459c80250eca471c00787992391005600189f48023000c0258005010e003400585e309ee18ec1b88313059a0f2402e800701921de41218011002a145c02a8ad7011602c200ac00704020152008c04b07ea16d400882048027000c000881f00a1002e00580b500ba0032005c00d00ba01e4005800d06e201fc004400b80f2003403f8061156a4f3400580150085002e0258079001601f400683c900fe018455a93cd000e00242bd85ef0c32) (q (ReplayFast.packedGroup 2 0x3403f8001001a0fd4005805d000e004400b800306e213dc9c18005024e0152002c2412b35000e001801117ba0034005805d000e001400a8019001e427c03c803d2382004c07780e921e604ec8a38425039e019200cc0170822003200bc00100062f7400b86190019004600680110c3200040018bdd002f) (ReplayFast.packedGroup 0 0x6807f000201e4004400180c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39383 : (runProg 6 (evenMask 217) (s39383,get4 s39383 0) p39383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [12] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h63 h64 h72 h76 h80 h84 h100 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3205 u128 128),Z6484,(R u1 Z3 1)⟩,⟨(R Z984 u84 84),(R (R Z4262 u20 20) u84 84),Z7375,(R Z984 u84 84)⟩,⟨Z1606,Z5233,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z5694,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3463,Z6692,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1184,Z4442,Z7707,Z1184⟩,⟨Z1940,(R (R Z5334 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2665,(R Z5832 u103 103),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z434 65),Z3684,Z6920,(R u65 Z434 65)⟩,⟨Z1343,Z4666,Z1343,Z1343⟩,⟨Z2133,Z5432,Z2133,Z2133⟩,⟨(R (R Z2839 u103 103) u127 127),Z6040,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z3881,Z7116,(R Z692 u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5122,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R Z5561 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2987,Z6224,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u63 Z3270 63) 64),Z6534,(R u65 Z31 65)⟩,⟨Z1107,(R (R Z4298 u20 20) u84 84),Z7508,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5728 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3533,Z6756,Z267⟩,⟨Z1205,Z4506,Z7810,Z1205⟩,⟨Z1965,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1965,Z1965⟩,⟨Z2748,Z5858,Z2748,Z2748⟩⟩,⟨⟨Z503,Z3738,Z6980,Z503⟩,⟨Z1362,Z4704,Z1362,Z1362⟩,⟨(R u108 Z2176 108),Z5460,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u64 Z2855 64),Z6078,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z750,Z4147,Z7180,Z750⟩,⟨(R u93 Z1490 93),(R Z5157 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z5593,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u63 Z3012 63),Z6288,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z6572,(R u65 Z65 65)⟩,⟨Z1133,(R Z4340 u103 103),Z7534,Z1133⟩,⟨(R u100 Z1800 100),(R Z5289 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2576 49),Z5750,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3579,Z6821,(R u8 Z306 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4544,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1987,(R (R Z5384 u20 20) u84 84),Z1987,Z1987⟩,⟨Z2771,Z5962,Z2771,Z2771⟩⟩,⟨⟨Z531,Z3795,Z7037,Z531⟩,⟨Z1393,Z5067,Z1393,Z1393⟩,⟨(R u108 Z2223 108),Z5492,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2888 u128 128),Z6122,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4184,Z7240,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),Z5178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),(R Z5628 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3053 64),Z6408,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,Z6616,(R u1 Z103 1)⟩,⟨Z1155,Z4386,Z7635,Z1155⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5313 u20 20) u84 84),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2614 113),Z5809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3635,Z6887,(R u8 Z354 8)⟩,⟨Z1315,Z4612,Z1315,Z1315⟩,⟨(R u8 Z2046 8),(R (R Z5403 u20 20) u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2787,Z5996,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z573 12),Z3848,Z7066,(R u12 Z573 12)⟩,⟨(R u12 Z1416 12),Z5088,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2297 45),(R Z5524 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2958,Z6160,Z2958,Z2958⟩⟩,⟨⟨Z929,Z4227,Z7310,Z929⟩,⟨(R u29 Z1554 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z5657,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u108 Z3092 108),Z6450,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,Z6494,(R u65 Z19 65)⟩,⟨Z1042,(R (R Z4270 u20 20) u84 84),Z7490,Z1042⟩,⟨(R u80 Z1640 80),Z5241,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2516 113),Z5700,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,Z6719,(R u65 Z221 65)⟩,⟨Z1191,Z4454,Z7725,Z1191⟩,⟨Z1946,(R (R Z5338 u20 20) u84 84),Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z5839,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,Z6946,(R u65 Z447 65)⟩,⟨Z1347,Z4683,Z1347,Z1347⟩,⟨Z2153,Z5437,Z2153,Z2153⟩,⟨Z2843,Z6052,Z2843,Z2843⟩⟩,⟨⟨Z696,Z3889,Z7122,Z696⟩,⟨(R u29 Z1471 29),Z5129,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z5567,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2991,Z6250,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u63 Z3274 63) 64),Z6540,(R u1 Z36 1)⟩,⟨Z1116,(R (R Z4306 u20 20) u84 84),Z7513,Z1116⟩,⟨(R Z1734 u36 36),Z5264,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2532 49),Z5733,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3540,Z6767,Z290⟩,⟨(R u8 Z1217 8),(R Z4524 u103 103),Z7846,(R u8 Z1217 8)⟩,⟨Z1969,(R (R Z5360 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2754,Z5869,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u76 76),Z3758,Z6986,(R Z507 u76 76)⟩,⟨Z1375,Z4715,Z1375,Z1375⟩,⟨Z2187,Z5475,Z2187,Z2187⟩,⟨Z2859,Z6086,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z758 80),Z4162,Z7206,(R u80 Z758 80)⟩,⟨(R u93 Z1494 93),Z5162,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z5601,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3029,Z6354,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,Z6581,(R u65 Z69 65)⟩,⟨Z1138,Z4350,Z7541,Z1138⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5294,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2586 49),(R Z5792 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,Z3594,Z6831,Z314⟩,⟨(R u29 Z1261 29),(R Z4592 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1998,(R (R Z5388 u20 20) u84 84),Z1998,Z1998⟩,⟨Z2775,Z5974,Z2775,Z2775⟩⟩,⟨⟨Z554,Z3811,Z7045,Z554⟩,⟨Z1400,(R (R Z5074 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2241,Z5499,Z2241,Z2241⟩,⟨(R Z2892 u128 128),Z6130,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4195,Z7246,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),Z5184,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2397 45),Z5634,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3059 64),Z6416,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z6656,(R u65 Z117 65)⟩,⟨Z1169,Z4396,Z7661,Z1169⟩,⟨(R u45 Z1873 45),(R (R Z5318 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2626,(R Z5817 u103 103),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z360 8),Z3642,Z6895,(R u8 Z360 8)⟩,⟨Z1323,(R Z4640 u103 103),Z1323,Z1323⟩,⟨(R u100 Z2068 100),(R (R Z5408 u20 20) u84 84),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2797,Z6008,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3857,Z7085,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1425 12),Z5097,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2302 45),(R Z5534 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2966,Z6186,Z2966,Z2966⟩⟩,⟨⟨(R Z933 u84 84),Z4236,Z7323,(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),Z5208,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z5673,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3100 u128 128),Z6456,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3228 63),Z6510,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4281 u20 20) u84 84) u103 103),Z7495,(R u93 Z1076 93)⟩,⟨(R u80 Z1649 80),Z5245,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2520 113),Z5718,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,Z6728,(R u65 Z233 65)⟩,⟨Z1196,Z4462,Z7761,Z1196⟩,⟨Z1953,(R (R Z5345 u20 20) u84 84),Z1953,Z1953⟩,⟨(R u113 Z2719 113),Z5845,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3716,Z6950,(R u12 Z471 12)⟩,⟨Z1353,Z4694,Z1353,Z1353⟩,⟨(R Z2158 u44 44),Z5445,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2847,Z6061,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4128 u20 20) u84 84),Z7126,(R u80 Z713 80)⟩,⟨(R u29 Z1480 29),Z5135,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2332 45),Z5578,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2996,Z6264,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3278 64),Z6550,(R u1 Z41 1)⟩,⟨Z1121,Z4318,Z7520,Z1121⟩,⟨(R u100 Z1751 100),Z5279,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2552 113),Z5738,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3560,Z6774,(R Z294 u72 72)⟩,⟨Z1231,Z4534,Z1231,Z1231⟩,⟨Z1973,(R (R Z5366 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2758,Z5902,Z2758,Z2758⟩⟩,⟨⟨(R Z511 u76 76),Z3762,Z6993,(R Z511 u76 76)⟩,⟨Z1383,Z4724,Z1383,Z1383⟩,⟨Z2209,(R Z5481 u103 103),Z2209,Z2209⟩,⟨Z2869,Z6094,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z806 80),Z4171,Z7219,(R u80 Z806 80)⟩,⟨(R u93 Z1498 93),(R Z5167 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z5605,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3045,Z6368,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,Z6588,(R u1 Z89 1)⟩,⟨Z1144,Z4358,Z7552,Z1144⟩,⟨(R u100 Z1850 100),Z5299,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2590 49),Z5797,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3615,Z6837,Z340⟩,⟨(R u93 Z1287 93),Z4599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,(R (R (R Z5393 u20 20) u84 84) u103 103),Z2032,Z2032⟩,⟨Z2779,Z5984,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u76 76),Z3823,Z7055,(R Z559 u76 76)⟩,⟨Z1407,(R (R Z5079 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5504,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u113 Z2927 113),Z6138,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4203,Z7269,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5640,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3067,Z6428,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,Z6666,(R u65 Z127 65)⟩,⟨Z1175,Z4414,Z7680,Z1175⟩,⟨(R Z1920 u103 103),(R (R Z5322 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2650 u20 20),(R Z5821 u103 103),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z369 8),Z3651,Z6905,(R u8 Z369 8)⟩,⟨Z1330,Z4654,Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R (R Z5413 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,Z6016,Z2810,Z2810⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3873,Z7090,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,Z5104,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z5539,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,Z6194,Z2973,Z2973⟩⟩,⟨⟨(R Z959 u20 20),Z4243,Z7341,(R Z959 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5218,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2502 49),(R Z5682 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3158,Z6464,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u63 Z3266 63) 64),Z6520,(R u65 Z27 65)⟩,⟨Z1091,(R (R Z4294 u20 20) u84 84),Z7503,Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5252,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5723,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3506,Z6736,(R u8 Z250 8)⟩,⟨Z1200,Z4478,Z7803,Z1200⟩,⟨Z1960,(R (R Z5349 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2734,Z5853,Z2734,Z2734⟩⟩,⟨⟨Z478,Z3724,Z6957,Z478⟩,⟨Z1357,Z4699,Z1357,Z1357⟩,⟨(R u108 Z2165 108),(R Z5456 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u64 Z2851 64),Z6066,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4139,Z7150,(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z5584,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u63 Z3005 63),Z6278,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3282 64),Z6557,(R u1 Z45 1)⟩,⟨Z1127,Z4334,Z7526,Z1127⟩,⟨(R Z1786 u36 36),Z5283,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2556 113),Z5744,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3566,Z6798,Z298⟩,⟨(R Z1249 u84 84),Z4539,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1978,(R (R Z5370 u20 20) u84 84),Z1978,Z1978⟩,⟨Z2764,Z5954,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z516 12),Z3773,Z7013,(R u12 Z516 12)⟩,⟨Z1389,Z5060,Z1389,Z1389⟩,⟨(R u108 Z2217 108),(R Z5485 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2876,Z6108,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4179,Z7232,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5173,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z5620,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3049,Z6382,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3341,Z6608,(R u1 Z99 1)⟩,⟨Z1148,Z4363,Z7567,Z1148⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5305,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2604 113),Z5803,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3619,Z6872,(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,Z4606,Z1304,Z1304⟩,⟨(R u8 Z2039 8),(R (R Z5398 u20 20) u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2783,Z5990,Z2783,Z2783⟩⟩,⟨⟨(R Z563 u76 76),Z3830,Z7059,(R Z563 u76 76)⟩,⟨Z1411,(R (R Z5083 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u108 Z2280 108),Z5516,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2942,Z6150,Z2942,Z2942⟩⟩,⟨⟨(R Z906 u20 20),Z4218,Z7281,(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5648,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3082,Z6436,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z139,Z3456,Z6680,Z139⟩,⟨Z1180,Z4427,Z7695,Z1180⟩,⟨Z1930,(R (R Z5328 u20 20) u84 84),Z1930,Z1930⟩,⟨(R (R Z2654 u20 20) u36 36),(R Z5826 u103 103),(R (R Z2654 u20 20) u36 36),(R (R Z2654 u20 20) u36 36)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3677,Z6912,(R (R u8 Z377 8) u16 16)⟩,⟨Z1336,Z4660,Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z5422,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2835 u127 127),Z6024,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3877,Z7096,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5115,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2317 109),Z5553,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,Z6204,Z2979,Z2979⟩⟩,⟨⟨Z980,(R (R Z4254 u20 20) u84 84),Z7348,Z980⟩,⟨(R u93 Z1582 93),Z5226,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z5688,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3176,Z6476,Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3206 u128 128),Z6486,(R u1 Z6 1)⟩,⟨(R Z985 u84 84),(R (R Z4264 u20 20) u84 84),Z7386,(R Z985 u84 84)⟩,⟨(R u64 Z1624 64),Z5236,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),Z5695,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3464,Z6696,Z194⟩,⟨Z1186,Z4443,Z7708,Z1186⟩,⟨Z1941,(R (R Z5335 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u100 Z2666 100),(R Z5833 u103 103),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3688,Z6924,(R u65 Z440 65)⟩,⟨Z1344,Z4667,Z1344,Z1344⟩,⟨Z2136,Z5434,Z2136,Z2136⟩,⟨Z2840,Z6046,Z2840,Z2840⟩⟩,⟨⟨(R Z693 u16 16),Z3882,Z7118,(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),Z5123,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z5562 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2988,Z6228,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u63 Z3271 63) 64),Z6536,(R u65 Z32 65)⟩,⟨Z1108,(R (R Z4300 u20 20) u84 84),Z7509,Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5259,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z5729 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z281,Z3534,Z6759,Z281⟩,⟨(R u8 Z1209 8),Z4519,Z7835,(R u8 Z1209 8)⟩,⟨Z1966,(R (R Z5357 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2749,Z5863,Z2749,Z2749⟩⟩,⟨⟨Z504,Z3739,Z6982,Z504⟩,⟨Z1368,Z4710,Z1368,Z1368⟩,⟨(R u108 Z2177 108),Z5461,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2856,Z6080,Z2856,Z2856⟩⟩,⟨⟨(R u80 Z755 80),Z4148,Z7183,(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),Z5158,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z5595,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u63 Z3016 63),Z6350,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6577,(R u65 Z66 65)⟩,⟨Z1134,Z4342,Z7536,Z1134⟩,⟨(R u100 Z1801 100),(R Z5290 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2577 49),(R Z5789 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3585,Z6826,(R u8 Z308 8)⟩,⟨Z1254,Z4547,Z1254,Z1254⟩,⟨Z1989,(R (R Z5385 u20 20) u84 84),Z1989,Z1989⟩,⟨Z2772,Z5964,Z2772,Z2772⟩⟩,⟨⟨Z538,Z3797,Z7039,Z538⟩,⟨Z1394,Z5068,Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z5494,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2889,Z6126,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4190 u20 20) u84 84),Z7242,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5179,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5629 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3054,Z6410,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z6620,(R u1 Z104 1)⟩,⟨Z1158,Z4388,Z7638,Z1158⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5314 u20 20) u84 84),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2615 113),Z5811,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3637,Z6889,(R u8 Z356 8)⟩,⟨Z1316,Z4616,Z1316,Z1316⟩,⟨(R u8 Z2050 8),(R (R Z5404 u20 20) u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2791,Z5998,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z579 12),Z3850,Z7082,(R u12 Z579 12)⟩,⟨Z1417,Z5090,Z1417,Z1417⟩,⟨(R u45 Z2298 45),Z5527,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,Z6164,Z2959,Z2959⟩⟩,⟨⟨(R Z930 u84 84),Z4228,Z7311,(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5204 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z5659,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3093,Z6452,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u63 Z3216 63) 64),Z6496,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R Z4277 u20 20) u84 84),Z7491,(R u29 Z1044 29)⟩,⟨Z1643,Z5242,Z1643,Z1643⟩,⟨(R u113 Z2517 113),Z5702,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,Z6720,(R u65 Z226 65)⟩,⟨Z1193,Z4455,Z7728,Z1193⟩,⟨Z1947,(R (R Z5341 u20 20) u84 84),Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z5840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3710,Z6947,Z455⟩,⟨Z1348,Z4684,Z1348,Z1348⟩,⟨Z2154,Z5438,Z2154,Z2154⟩,⟨Z2844,Z6054,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z708 80),Z4122,Z7123,(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),Z5131,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z5572,Z2329,Z2329⟩,⟨Z2993,Z6254,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3275 64),Z6545,(R u1 Z37 1)⟩,⟨Z1118,(R (R Z4308 u20 20) u84 84),Z7514,Z1118⟩,⟨(R Z1735 u36 36),Z5265,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2549 113),Z5734,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3542,Z6768,Z291⟩,⟨(R u8 Z1221 8),Z4527,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1970,(R (R Z5361 u20 20) u84 84),Z1970,Z1970⟩,⟨Z2755,Z5874,Z2755,Z2755⟩⟩,⟨⟨(R Z508 u76 76),Z3759,Z6987,(R Z508 u76 76)⟩,⟨Z1380,Z4716,Z1380,Z1380⟩,⟨Z2189,Z5476,Z2189,Z2189⟩,⟨(R u64 Z2860 64),Z6088,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4163,Z7207,(R u80 Z759 80)⟩,⟨(R u93 Z1495 93),Z5163,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z5602,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3034,Z6356,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,Z6582,(R u65 Z70 65)⟩,⟨Z1140,Z4351,Z7542,Z1140⟩,⟨(R u100 Z1847 100),Z5295,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2587 49),(R Z5793 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z317,Z3595,Z6833,Z317⟩,⟨Z1278,Z4594,Z1278,Z1278⟩,⟨Z1999,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1999,Z1999⟩,⟨Z2776,Z5978,Z2776,Z2776⟩⟩,⟨⟨Z555,Z3813,Z7047,Z555⟩,⟨Z1401,(R (R Z5075 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u108 Z2269 108),Z5500,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2893,Z6132,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4196,Z7257,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5187,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5635,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3061,Z6418,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z6658,(R u65 Z118 65)⟩,⟨Z1170,Z4402,Z7663,Z1170⟩,⟨(R u45 Z1885 45),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2628,(R Z5818 u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z363 8),Z3644,Z6901,(R u8 Z363 8)⟩,⟨Z1327,(R Z4643 u103 103),Z1327,Z1327⟩,⟨Z2070,(R (R Z5409 u20 20) u84 84),Z2070,Z2070⟩,⟨(R u63 Z2801 63),Z6010,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3861,Z7086,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1429 12),Z5098,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2303 45),Z5535,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2967,Z6188,Z2967,Z2967⟩⟩,⟨⟨Z934,Z4238,Z7330,Z934⟩,⟨(R u29 Z1565 29),Z5213,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z5674,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6458,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3229 63),Z6512,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4284 u20 20) u84 84) u103 103),Z7499,(R u93 Z1077 93)⟩,⟨(R Z1654 u128 128),Z5247,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z5719,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,Z6729,(R u65 Z239 65)⟩,⟨Z1197,Z4463,Z7770,Z1197⟩,⟨Z1954,(R (R Z5346 u20 20) u84 84),Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z5847,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3718,Z6951,(R u12 Z472 12)⟩,⟨Z1354,Z4695,Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z5448,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z2848 64),Z6062,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z715,Z4130,Z7139,Z715⟩,⟨(R (R u29 Z1483 29) u61 61),Z5139,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z5579,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2998,Z6270,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3279 64),Z6552,(R u1 Z42 1)⟩,⟨Z1122,Z4320,Z7522,Z1122⟩,⟨Z1763,Z5280,Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z5739,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3561,Z6777,(R Z295 u72 72)⟩,⟨Z1236,Z4535,Z1236,Z1236⟩,⟨Z1974,(R (R Z5367 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2760,Z5910,Z2760,Z2760⟩⟩,⟨⟨Z512,Z3763,Z7010,Z512⟩,⟨Z1384,(R (R Z5057 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2210 u44 44),(R Z5482 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2870,Z6096,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z807 80),Z4174,Z7227,(R u80 Z807 80)⟩,⟨(R u93 Z1499 93),(R Z5168 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z5606,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3046 u127 127),Z6369,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3335,Z6592,(R u1 Z90 1)⟩,⟨Z1145,Z4359,Z7553,Z1145⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5300,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2591 49),Z5799,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3616,Z6842,Z343⟩,⟨(R u93 Z1292 93),Z4602,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2033,(R (R (R Z5394 u20 20) u84 84) u103 103),Z2033,Z2033⟩,⟨Z2780,Z5986,Z2780,Z2780⟩⟩,⟨⟨(R Z560 u76 76),Z3824,Z7056,(R Z560 u76 76)⟩,⟨Z1408,(R (R (R Z5080 u20 20) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u108 Z2274 108),Z5506,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2928 113),Z6140,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4206,Z7270,Z883⟩,⟨(R u93 Z1532 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z5644,Z2435,Z2435⟩,⟨(R u64 Z3070 64),Z6430,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,Z6668,(R u65 Z128 65)⟩,⟨Z1177,Z4415,Z7688,Z1177⟩,⟨Z1924,(R (R Z5323 u20 20) u84 84),Z1924,Z1924⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z5823 u103 103),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u8 Z372 8),Z3671,Z6906,(R u8 Z372 8)⟩,⟨Z1332,Z4655,Z1332,Z1332⟩,⟨(R u45 Z2089 45),(R (R Z5415 u20 20) u84 84),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2817,Z6018,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3874,Z7091,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1443,Z5106,Z1443,Z1443⟩,⟨(R u109 Z2314 109),Z5540,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2975,Z6196,Z2975,Z2975⟩⟩,⟨⟨(R Z960 u20 20),Z4244,Z7343,(R Z960 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5219,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2505 49),(R Z5683 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3169 64),Z6470,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u63 Z3267 63) 64),Z6524,(R u65 Z28 65)⟩,⟨Z1095,(R (R Z4295 u20 20) u84 84),Z7504,Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5253,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5725 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3527,Z6737,(R u8 Z261 8)⟩,⟨Z1201,Z4486,Z7804,Z1201⟩,⟨Z1962,(R (R Z5350 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2736,Z5854,Z2736,Z2736⟩⟩,⟨⟨Z491,Z3733,Z6971,Z491⟩,⟨Z1358,Z4700,Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z5457,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2852,Z6068,Z2852,Z2852⟩⟩,⟨⟨(R Z746 u16 16),Z4140,Z7159,(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),Z5144,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z5587,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 Z3006 63),Z6280,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3283 64),Z6560,(R u65 Z62 65)⟩,⟨Z1128,Z4335,Z7527,Z1128⟩,⟨(R Z1788 u36 36),(R Z5286 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2557 113),Z5745,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3572,Z6807,(R Z299 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4540,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1982,(R (R Z5371 u20 20) u84 84),Z1982,Z1982⟩,⟨Z2768,Z5956,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z518 12),Z3774,Z7014,(R u12 Z518 12)⟩,⟨Z1390,Z5061,Z1390,Z1390⟩,⟨(R u108 Z2219 108),Z5489,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2879,Z6114,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4180,Z7235,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),Z5174,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),Z5622,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3050 u127 127),Z6384,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3363,Z6610,(R u1 Z100 1)⟩,⟨Z1149,Z4364,Z7586,Z1149⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5307,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2605 113),Z5804,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3620,Z6876,(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,Z4607,Z1307,Z1307⟩,⟨(R u8 Z2040 8),(R (R Z5399 u20 20) u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2784,Z5992,Z2784,Z2784⟩⟩,⟨⟨Z564,Z3842,Z7060,Z564⟩,⟨Z1412,(R (R Z5084 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5517,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z2946,Z6152,Z2946,Z2946⟩⟩,⟨⟨(R Z907 u20 20),Z4219,Z7285,(R Z907 u20 20)⟩,⟨(R u93 Z1536 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5650,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3086 108),Z6440,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z6681,Z141⟩,⟨Z1181,Z4434,Z7697,Z1181⟩,⟨Z1931,(R (R Z5329 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2659,(R Z5828 u103 103),Z2659,Z2659⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3679,Z6913,(R (R u8 Z378 8) u16 16)⟩,⟨Z1337,Z4662,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z5424,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z6030,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3878,Z7105,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u76 76),Z5116,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2320 109),Z5554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2983,Z6210,Z2983,Z2983⟩⟩,⟨⟨Z981,(R (R Z4256 u20 20) u84 84),Z7349,Z981⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z5689,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3183 u61 61),Z6478,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3207 u128 128),Z6488,(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R (R Z4266 u20 20) u84 84),Z7390,(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),Z5238,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z5698,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3465,Z6704,(R u1 Z195 1)⟩,⟨Z1187,Z4450,Z7710,Z1187⟩,⟨Z1943,(R (R Z5336 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u100 Z2671 100),(R Z5835 u103 103),(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3691,Z6927,(R u65 Z441 65)⟩,⟨Z1345,Z4679,Z1345,Z1345⟩,⟨Z2144,(R Z5435 u103 103),Z2144,Z2144⟩,⟨Z2841,Z6048,Z2841,Z2841⟩⟩,⟨⟨(R Z694 u16 16),Z3884,Z7119,(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),Z5124,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z5563 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2989,Z6244,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u63 Z3272 63) 64),Z6537,(R u65 Z34 65)⟩,⟨Z1111,(R (R Z4302 u20 20) u84 84),Z7510,Z1111⟩,⟨Z1712,(R Z5260 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z5730 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z3536,Z6761,Z282⟩,⟨(R u8 Z1211 8),Z4520,Z7840,(R u8 Z1211 8)⟩,⟨Z1967,(R (R Z5358 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2750,Z5864,Z2750,Z2750⟩⟩,⟨⟨Z505,Z3741,Z6983,Z505⟩,⟨Z1369,Z4711,Z1369,Z1369⟩,⟨(R u108 Z2178 108),Z5462,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u64 Z2857 64),Z6082,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4156,Z7203,(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),Z5159,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z5599,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 Z3018 63),Z6352,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,Z6578,(R u65 Z67 65)⟩,⟨Z1135,Z4343,Z7537,Z1135⟩,⟨(R Z1817 u103 103),Z5292,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R Z5790 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3589,Z6829,(R u8 Z309 8)⟩,⟨(R u29 Z1255 29),Z4548,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1994,(R (R Z5386 u20 20) u84 84),Z1994,Z1994⟩,⟨Z2773,Z5966,Z2773,Z2773⟩⟩,⟨⟨Z550,Z3799,Z7041,Z550⟩,⟨Z1395,Z5070,Z1395,Z1395⟩,⟨(R u108 Z2225 108),Z5495,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2890 u128 128),Z6128,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4192 u20 20) u84 84),Z7243,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5180,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R Z5630 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3056,Z6412,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,Z6624,(R u65 Z115 65)⟩,⟨Z1160,(R Z4392 u103 103),Z7639,Z1160⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5315 u20 20) u84 84),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2616 113),Z5812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3639,Z6890,(R u8 Z357 8)⟩,⟨Z1321,(R Z4627 u103 103),Z1321,Z1321⟩,⟨(R Z2051 u36 36),(R (R Z5405 u20 20) u84 84),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z2795 63),Z6000,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3854,Z7083,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),Z5093,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z5528,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,Z6182,Z2962,Z2962⟩⟩,⟨⟨(R Z931 u84 84),Z4234,Z7312,(R Z931 u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z5205 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z5660,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u108 Z3094 108),Z6453,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u63 Z3218 63) 64),Z6500,(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),(R (R Z4278 u20 20) u84 84),Z7492,(R u29 Z1050 29)⟩,⟨(R u80 Z1644 80),Z5243,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2518 113),Z5703,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3495,Z6723,(R u65 Z227 65)⟩,⟨Z1194,Z4456,Z7735,Z1194⟩,⟨Z1948,(R (R Z5343 u20 20) u84 84),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z5843,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3712,Z6948,Z459⟩,⟨Z1349,Z4686,Z1349,Z1349⟩,⟨Z2156,Z5439,Z2156,Z2156⟩,⟨(R u64 Z2845 64),Z6056,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4123,Z7124,(R u80 Z709 80)⟩,⟨(R u29 Z1474 29),Z5132,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z5574,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2994,Z6256,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3276 64),Z6548,(R u1 Z38 1)⟩,⟨Z1119,Z4314,Z7516,Z1119⟩,⟨(R Z1736 u36 36),(R Z5277 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2550 113),Z5735,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3543,Z6770,Z292⟩,⟨(R Z1223 u20 20),Z4528,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1971,(R (R Z5364 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2756,Z5886,Z2756,Z2756⟩⟩,⟨⟨(R Z509 u76 76),Z3760,Z6989,(R Z509 u76 76)⟩,⟨Z1381,Z4722,Z1381,Z1381⟩,⟨Z2203,Z5478,Z2203,Z2203⟩,⟨Z2863,Z6090,Z2863,Z2863⟩⟩,⟨⟨Z767,Z4167,Z7209,Z767⟩,⟨(R u93 Z1496 93),(R Z5165 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z5603,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3035,Z6362,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z6584,(R u65 Z71 65)⟩,⟨Z1142,Z4354,Z7543,Z1142⟩,⟨(R u100 Z1848 100),Z5296,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2588 49),(R Z5794 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3613,Z6834,Z320⟩,⟨(R u93 Z1281 93),Z4595,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,(R (R (R Z5391 u20 20) u84 84) u103 103),Z2001,Z2001⟩,⟨Z2777,Z5980,Z2777,Z2777⟩⟩,⟨⟨Z556,Z3816,Z7050,Z556⟩,⟨Z1403,(R (R Z5076 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5501,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u49 Z2895 49),Z6134,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4198,Z7266,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),Z5190,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z5638,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3063 64),Z6420,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,Z6660,(R u65 Z125 65)⟩,⟨Z1172,Z4406,Z7664,Z1172⟩,⟨(R u109 Z1905 109),(R (R Z5320 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2639,(R Z5819 u103 103),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z365 8),Z3645,Z6903,(R u8 Z365 8)⟩,⟨Z1328,(R Z4644 u103 103),Z1328,Z1328⟩,⟨(R u100 Z2073 100),(R (R Z5410 u20 20) u84 84),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u63 Z2804 63),Z6012,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z618,Z3866,Z7087,Z618⟩,⟨(R u12 Z1432 12),Z5099,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2306 45),Z5537,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2968,Z6192,Z2968,Z2968⟩⟩,⟨⟨Z936,Z4239,Z7332,Z936⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5216,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2499 49),Z5675,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6460,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R Z3237 u61 61) 63),Z6516,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z4288 u20 20) u84 84),Z7501,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5249,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z5720,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3501,Z6732,Z244⟩,⟨Z1198,Z4464,Z7783,Z1198⟩,⟨Z1956,(R (R Z5347 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z5848,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3719,Z6953,(R u12 Z473 12)⟩,⟨Z1355,Z4696,Z1355,Z1355⟩,⟨(R Z2160 u44 44),Z5449,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z2849 64),Z6064,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z722,Z4132,Z7146,Z722⟩,⟨(R u93 Z1484 93),(R Z5140 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z5581,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2999,Z6272,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3280 64),Z6554,(R u1 Z43 1)⟩,⟨Z1124,Z4322,Z7523,Z1124⟩,⟨Z1765,Z5281,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z5740,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3563,Z6794,(R Z296 u72 72)⟩,⟨Z1242,Z4536,Z1242,Z1242⟩,⟨Z1975,(R (R Z5368 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2762,Z5922,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z513 12),Z3765,Z7011,(R u12 Z513 12)⟩,⟨Z1385,Z5058,Z1385,Z1385⟩,⟨(R Z2211 u44 44),(R Z5483 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2872,Z6102,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z813 80),Z4176,Z7228,(R u80 Z813 80)⟩,⟨Z1500,(R Z5169 u103 103),Z1500,Z1500⟩,⟨Z2381,Z5618,Z2381,Z2381⟩,⟨(R Z3047 u127 127),Z6370,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,Z6596,(R u1 Z91 1)⟩,⟨Z1146,Z4360,Z7554,Z1146⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5303,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2602 113),Z5800,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3617,Z6850,(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),Z4603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2034 8),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2781,Z5988,Z2781,Z2781⟩⟩,⟨⟨(R Z561 u76 76),Z3825,Z7057,(R Z561 u76 76)⟩,⟨Z1409,(R (R Z5081 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5510,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u113 Z2933 113),Z6146,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z900,Z4207,Z7279,Z900⟩,⟨(R u93 Z1533 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 Z2449 64),Z5645,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3080,Z6432,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,Z6674,(R u65 Z129 65)⟩,⟨Z1178,Z4416,Z7689,Z1178⟩,⟨Z1925,(R (R Z5324 u20 20) u84 84),Z1925,Z1925⟩,⟨(R (R Z2652 u20 20) u36 36),(R Z5824 u103 103),(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3672,Z6909,(R (R u8 Z374 8) u16 16)⟩,⟨Z1333,Z4656,Z1333,Z1333⟩,⟨(R u45 Z2090 45),Z5418,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2820,Z6020,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3875,Z7093,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1446,Z5110,Z1446,Z1446⟩,⟨(R u109 Z2315 109),(R Z5551 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2976,Z6198,Z2976,Z2976⟩⟩,⟨⟨Z962,Z4246,Z7344,Z962⟩,⟨(R u93 Z1580 93),Z5220,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z5684 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3171 64),Z6472,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 (R u63 Z3268 63) 64),Z6528,(R u65 Z29 65)⟩,⟨Z1096,(R (R Z4296 u20 20) u84 84),Z7506,Z1096⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5726 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3528,Z6740,(R u8 Z262 8)⟩,⟨Z1203,Z4494,Z7806,Z1203⟩,⟨Z1963,(R (R Z5352 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2742,Z5855,Z2742,Z2742⟩⟩,⟨⟨Z495,Z3735,Z6974,Z495⟩,⟨Z1359,Z4702,Z1359,Z1359⟩,⟨(R u108 Z2174 108),Z5458,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2853,Z6070,Z2853,Z2853⟩⟩,⟨⟨(R Z747 u16 16),Z4142,Z7165,(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z5145,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z5589,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3009,Z6282,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3284 64),Z6564,(R u65 Z63 65)⟩,⟨Z1131,Z4336,Z7531,Z1131⟩,⟨(R Z1789 u36 36),(R Z5287 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2558 113),Z5747,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3574,Z6809,Z300⟩,⟨(R Z1251 u72 72),Z4542,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1983,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1983,Z1983⟩,⟨Z2769,Z5958,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z519 12),Z3793,Z7025,(R u12 Z519 12)⟩,⟨Z1391,Z5064,Z1391,Z1391⟩,⟨(R u108 Z2220 108),Z5490,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2882,Z6116,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4182,Z7238,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1505 29),Z5175,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5626 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3051 u127 127),Z6402,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,Z6612,(R u1 Z101 1)⟩,⟨Z1151,Z4370,Z7625,Z1151⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5308,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2612 113),Z5807,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3632,Z6884,(R (R Z351 u72 72) u103 103)⟩,⟨Z1309,Z4608,Z1309,Z1309⟩,⟨Z2044,(R (R Z5400 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2785,Z5993,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z567 12),Z3843,Z7062,(R u12 Z567 12)⟩,⟨Z1413,(R (R Z5085 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5519,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z2952,Z6154,Z2952,Z2952⟩⟩,⟨⟨Z926,(R Z4223 u103 103),Z7308,Z926⟩,⟨Z1552,(R (R Z5201 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5654,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3087,Z6444,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3460,Z6682,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1182,Z4435,Z7701,Z1182⟩,⟨Z1936,(R (R Z5331 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u100 Z2660 100),(R Z5829 u103 103),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3680,Z6914,(R (R u8 Z379 8) u16 16)⟩,⟨Z1341,Z4663,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6032,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3879,Z7107,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5118,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z5557,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2984,Z6212,Z2984,Z2984⟩⟩,⟨⟨Z982,(R (R Z4258 u20 20) u84 84),Z7350,Z982⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z5691,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3201,Z6480,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3208 u128 128),Z6493,(R u1 Z18 1)⟩,⟨Z988,(R (R Z4268 u20 20) u84 84),Z7489,Z988⟩,⟨(R u80 Z1638 80),Z5240,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z5699,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z218,Z3467,Z6713,Z218⟩,⟨Z1190,Z4451,Z7721,Z1190⟩,⟨Z1945,(R (R Z5337 u20 20) u84 84),Z1945,Z1945⟩,⟨(R Z2676 u84 84),Z5838,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3707,Z6930,(R u65 Z446 65)⟩,⟨Z1346,Z4682,Z1346,Z1346⟩,⟨Z2145,Z5436,Z2145,Z2145⟩,⟨(R u64 Z2842 64),Z6050,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z695 u16 16),Z3885,Z7120,(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),Z5125,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z5564 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2990,Z6246,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u63 Z3273 63) 64),Z6538,Z35⟩,⟨Z1114,(R (R Z4304 u20 20) u84 84),Z7512,Z1114⟩,⟨(R Z1733 u36 36),Z5262,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2531 49),Z5732,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3538,Z6766,Z283⟩,⟨(R u8 Z1215 8),(R Z4523 u103 103),Z7844,(R u8 Z1215 8)⟩,⟨Z1968,(R (R Z5359 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2753,Z5866,Z2753,Z2753⟩⟩,⟨⟨(R Z506 u76 76),Z3756,Z6984,(R Z506 u76 76)⟩,⟨Z1370,Z4714,Z1370,Z1370⟩,⟨Z2182,(R Z5473 u103 103),Z2182,Z2182⟩,⟨(R u64 Z2858 64),Z6084,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4160 u103 103),Z7204,(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),Z5160,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z5600 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3023,Z6353,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,Z6580,(R u65 Z68 65)⟩,⟨Z1137,Z4344,Z7540,Z1137⟩,⟨(R u100 Z1845 100),Z5293,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2579 49),(R Z5791 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3591,Z6830,(R u8 Z310 8)⟩,⟨(R u29 Z1260 29),(R Z4589 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1996,(R (R Z5387 u20 20) u84 84),Z1996,Z1996⟩,⟨Z2774,Z5968,Z2774,Z2774⟩⟩,⟨⟨Z551,Z3800,Z7042,Z551⟩,⟨Z1396,(R (R Z5073 u20 20) u84 84),Z1396,Z1396⟩,⟨Z2235,Z5496,Z2235,Z2235⟩,⟨(R Z2891 u128 128),Z6129,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4194,Z7245,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),Z5183,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5633,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 Z3057 64),Z6414,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3422,Z6654,(R u65 Z116 65)⟩,⟨Z1167,Z4394,Z7641,Z1167⟩,⟨(R u100 Z1867 100),(R (R Z5316 u20 20) u84 84),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2617 113),Z5814,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3641,Z6893,(R u8 Z359 8)⟩,⟨Z1322,(R Z4636 u103 103),Z1322,Z1322⟩,⟨(R u100 Z2067 100),(R (R Z5406 u20 20) u84 84),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 Z2796 63),Z6006,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3856,Z7084,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1423 12),Z5096,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2301 45),Z5533,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩,⟨⟨(R Z932 u84 84),Z4235,Z7314,(R Z932 u84 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5206 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2494 49),Z5661,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u108 Z3098 108),Z6454,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u63 Z3220 63) 64),Z6504,(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R Z4280 u20 20) u84 84),Z7493,(R u93 Z1070 93)⟩,⟨(R u80 Z1646 80),Z5244,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2519 113),(R Z5717 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,Z6726,(R u65 Z232 65)⟩,⟨Z1195,Z4458,Z7757,Z1195⟩,⟨Z1950,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z5844,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3715,Z6949,(R u12 Z463 12)⟩,⟨Z1350,Z4687,Z1350,Z1350⟩,⟨(R Z2157 u44 44),Z5441,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2846,Z6060,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4126 u20 20) u84 84),Z7125,(R u80 Z711 80)⟩,⟨(R u29 Z1477 29),Z5133,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z5577,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2995,Z6260,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3277 64),Z6549,(R u1 Z39 1)⟩,⟨Z1120,Z4316,Z7517,Z1120⟩,⟨(R u100 Z1749 100),Z5278,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2551 113),Z5736,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3547,Z6771,Z293⟩,⟨Z1229,Z4531,Z1229,Z1229⟩,⟨Z1972,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1972,Z1972⟩,⟨Z2757,Z5890,Z2757,Z2757⟩⟩,⟨⟨Z510,Z3761,Z6990,Z510⟩,⟨Z1382,Z4723,Z1382,Z1382⟩,⟨Z2206,Z5479,Z2206,Z2206⟩,⟨Z2867,Z6092,Z2867,Z2867⟩⟩,⟨⟨Z776,Z4170,Z7216,Z776⟩,⟨(R u93 Z1497 93),(R Z5166 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z5604,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,Z6366,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z6586,Z88⟩,⟨Z1143,Z4356,Z7544,Z1143⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5298,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u49 Z2589 49),Z5796,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z326,Z3614,Z6836,Z326⟩,⟨(R u93 Z1286 93),Z4596,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,(R (R (R Z5392 u20 20) u84 84) u103 103),Z2030,Z2030⟩,⟨Z2778,Z5982,Z2778,Z2778⟩⟩,⟨⟨Z557,Z3821,Z7054,Z557⟩,⟨Z1406,(R (R Z5077 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u108 Z2271 108),Z5503,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2921 113),Z6136,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4202,Z7268,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z5639,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3065 64),Z6426,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z6664,(R u65 Z126 65)⟩,⟨Z1173,Z4410,Z7674,Z1173⟩,⟨(R u109 Z1906 109),(R (R Z5321 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u36 36),(R Z5820 u103 103),(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨(R u8 Z366 8),Z3649,Z6904,(R u8 Z366 8)⟩,⟨Z1329,Z4651,Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5412 u20 20) u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u63 Z2807 63),Z6014,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3868,Z7089,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1435 u20 20),Z5100,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5538,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2970,Z6193,Z2970,Z2970⟩⟩,⟨⟨(R Z958 u20 20),Z4242,Z7335,(R Z958 u20 20)⟩,⟨(R u29 Z1567 29),Z5217,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2500 49),(R Z5681 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6462,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u63 Z3265 63) 64),Z6518,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R (R Z4293 u20 20) u84 84),Z7502,(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5722,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3505,Z6734,Z247⟩,⟨Z1199,Z4471,Z7789,Z1199⟩,⟨Z1957,(R (R Z5348 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2731,Z5850,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z475 12),Z3722,Z6955,(R u12 Z475 12)⟩,⟨Z1356,Z4698,Z1356,Z1356⟩,⟨(R Z2162 u44 44),Z5455,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2850,Z6065,Z2850,Z2850⟩⟩,⟨⟨Z724,Z4134,Z7148,Z724⟩,⟨(R u93 Z1485 93),Z5141,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z5582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 Z3000 63),Z6276,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3281 64),Z6556,(R u1 Z44 1)⟩,⟨Z1125,Z4327,Z7525,Z1125⟩,⟨Z1783,Z5282,Z1783,Z1783⟩,⟨(R u113 Z2555 113),Z5743,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3564,Z6795,(R Z297 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4538,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1976,(R (R Z5369 u20 20) u84 84),Z1976,Z1976⟩,⟨Z2763,Z5942,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z515 12),Z3767,Z7012,(R u12 Z515 12)⟩,⟨Z1388,Z5059,Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R Z5484 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2873,Z6106,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z819 80),Z4178,Z7230,(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),(R Z5170 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z5619,Z2382,Z2382⟩,⟨(R Z3048 u127 127),Z6372,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,Z6606,(R u1 Z92 1)⟩,⟨Z1147,Z4362,Z7559,Z1147⟩,⟨(R u100 Z1854 100),Z5304,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2603 113),Z5802,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3618,Z6860,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),Z4604,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2038,(R (R Z5397 u20 20) u84 84),Z2038,Z2038⟩,⟨Z2782,Z5989,Z2782,Z2782⟩⟩,⟨⟨(R Z562 u76 76),Z3829,Z7058,(R Z562 u76 76)⟩,⟨Z1410,(R (R Z5082 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5512,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u113 Z2934 113),Z6148,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z901,Z4211,Z7280,Z901⟩,⟨(R u93 Z1534 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5647,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3081 108),Z6434,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,Z6676,(R u65 Z130 65)⟩,⟨Z1179,Z4422,Z7692,Z1179⟩,⟨Z1928,(R (R Z5325 u20 20) u84 84),Z1928,Z1928⟩,⟨(R (R Z2653 u20 20) u36 36),(R Z5825 u103 103),(R (R Z2653 u20 20) u36 36),(R (R Z2653 u20 20) u36 36)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3675,Z6911,(R (R u8 Z375 8) u16 16)⟩,⟨Z1335,Z4659,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z5420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6022,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3876,Z7095,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1452,Z5113,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z5552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,Z6200,Z2978,Z2978⟩⟩,⟨⟨Z979,Z4247,Z7345,Z979⟩,⟨(R u93 Z1581 93),Z5224,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z5685 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3173 64),Z6474,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 (R u63 Z3269 63) 64),Z6533,(R u65 Z30 65)⟩,⟨Z1101,(R (R Z4297 u20 20) u84 84),Z7507,Z1101⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5727 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3531,Z6753,(R u8 Z263 8)⟩,⟨(R u8 Z1204 8),Z4502,Z7808,(R u8 Z1204 8)⟩,⟨Z1964,(R (R Z5354 u20 20) u84 84),Z1964,Z1964⟩,⟨Z2744,Z5857,Z2744,Z2744⟩⟩,⟨⟨Z502,Z3737,Z6979,Z502⟩,⟨Z1360,Z4703,Z1360,Z1360⟩,⟨(R u108 Z2175 108),Z5459,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 Z2854 64),Z6072,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4143,Z7176,(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5146,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z5591,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u63 Z3011 63),Z6286,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3290 64),Z6570,(R u65 Z64 65)⟩,⟨Z1132,(R Z4338 u103 103),Z7533,Z1132⟩,⟨(R u100 Z1799 100),(R Z5288 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2575,Z5748,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z303 8),Z3575,Z6818,(R u8 Z303 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4543,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1984,(R (R Z5383 u20 20) u84 84),Z1984,Z1984⟩,⟨Z2770,Z5960,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z522 12),Z3794,Z7029,(R u12 Z522 12)⟩,⟨Z1392,(R Z5065 u103 103),Z1392,Z1392⟩,⟨(R u108 Z2222 108),Z5491,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z2887 u128 128),Z6118,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4183,Z7239,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z5627 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3052,Z6404,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3392,Z6614,(R u1 Z102 1)⟩,⟨Z1154,Z4374,Z7634,Z1154⟩,⟨(R u100 Z1860 100),Z5310,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2613 113),Z5808,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3633,Z6885,(R Z352 u103 103)⟩,⟨Z1310,Z4611,Z1310,Z1310⟩,⟨(R u8 Z2045 8),(R (R Z5401 u20 20) u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2786,Z5994,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z568 12),Z3847,Z7064,(R u12 Z568 12)⟩,⟨Z1414,(R (R Z5086 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5523,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2953,Z6156,Z2953,Z2953⟩⟩,⟨⟨Z927,Z4226,Z7309,Z927⟩,⟨Z1553,(R (R Z5202 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z5655 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3088 108),Z6449,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3462,Z6684,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1183,Z4436,Z7703,Z1183⟩,⟨Z1937,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1937,Z1937⟩,⟨(R u100 Z2662 100),(R Z5830 u103 103),(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3682,Z6915,(R u1 Z408 1)⟩,⟨Z1342,Z4664,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z5429,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6036,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z671,Z3880,Z7110,Z671⟩,⟨(R (R Z1464 u76 76) u84 84),Z5120,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R Z5560 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2985,Z6216,Z2985,Z2985⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4260 u20 20) u84 84),Z7351,(R Z983 u84 84)⟩,⟨(R u93 Z1593 93),Z5232,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z5693,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3202,Z6482,Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39383 ok39383)
