import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 98966247473176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738221944865) (lf 10403102742) (lf 35738221944865) (lf 35738221944865)) (node (lf 7047258149) (lf 114359142055956) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 1130511270421233712) (lf 128106595147973) (lf 128106595147973)) (node (lf 909419) (lf 13153894432) (lf 909419) (lf 909419))) (node (node (lf 96766553849992) (lf 10940022812) (lf 96766553849992) (lf 96766553849992)) (node (lf 93091568025198314593337380) (lf 9298023798844391161900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1130534362313244752) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 9076626843361478115376) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18143619768329) (lf 1135014320024813612) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515673) (lf 1130537656016338952) (lf 1515673) (lf 1515673)) (node (lf 6241820701) (lf 114358336749576) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 17181491270) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3277113) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 8264925054926368129048) (lf 15637733541) (lf 15637733541)) (node (lf 1597507) (lf 138000520839200) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 7305658333195195957270) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490135177) (lf 3195253) (lf 13490135177) (lf 13490135177)) (node (lf 97318524510375) (lf 100067638165556) (lf 97318524510375) (lf 97318524510375)) (node (lf 614411) (lf 1130538758212337712) (lf 614411) (lf 614411)) (node (lf 7449976881) (lf 2097184) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004497941) (lf 11543085091) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 8265096203806836424750) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1130533264412213352) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372058511608756486326) (lf 129754184122416) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 1071941932861472780) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 1062926485121400844) (lf 778327) (lf 778327)) (node (lf 3416479) (lf 135255768875116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 15637880969) (lf 95667980976156) (lf 15637880969) (lf 15637880969)) (node (lf 15369674949) (lf 16845668388) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 127553416003606) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206988891270258698) (lf 3473789) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474381430828) (lf 116561118134336) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472298791052) (lf 891820488761327684) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577880275) (lf 107763145932836) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 9371954895824997842998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 8560181064089500958776) (lf 1024123) (lf 1024123))) (node (node (lf 35736342732825) (lf 1135014321366990912) (lf 35736342732825) (lf 35736342732825)) (node (lf 8389140541) (lf 936833944174329870) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474257) (lf 1153055654421626892) (lf 141302345474257) (lf 141302345474257)) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3424597) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1044926383417786406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 936845484885409824) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 13087473688) (lf 11611119757) (lf 11611119757)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 13288824902) (lf 6510223433) (lf 6510223433)) (node (lf 16980549861) (lf 107763280150566) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546404981246148614) (lf 16913031292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 137997836353544) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 7305658325498614562824) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 134153572876356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927599370608674) (lf 1135024764781297750) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091037) (lf 1044920335634071572) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 82473304375316) (lf 1876163) (lf 1876163)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3522863) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 116558433779736) (lf 12282355879) (lf 12282355879)) (node (lf 11806208975238779568160) (lf 1130533258909286422) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 828744798566613014) (lf 7852564549) (lf 7852564549))) (node (node (lf 1122439) (lf 3195235) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 1130517867491098672) (lf 128106595147913) (lf 128106595147913)) (node (lf 909359) (lf 13288128544) (lf 909359) (lf 909359))) (node (node (lf 114361021612168) (lf 878296495806578716) (lf 114361021612168) (lf 114361021612168)) (node (lf 134702322573477) (lf 8265096202707324796972) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 15570526312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880247) (lf 8560172052492199690288) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188949) (lf 819750800632234030) (lf 31338296188949) (lf 31338296188949)) (node (lf 499739) (lf 85221546655756) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 134149546344456) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 130855843250256) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3473723) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 9297969744653746339864) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 138001997414432) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 8707655918795945803798) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3211639) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 117659824472116) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906463941) (lf 1130511270958104632) (lf 15906463941) (lf 15906463941)) (node (lf 7315726417) (lf 1071986461069115424) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190509573) (lf 11678277678) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 9371954891426951331886) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 1108013062084804712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001657) (lf 17181311024) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269899) (lf 900827140072210486) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 698139315632504846) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1153012773467504652) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 17181868148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279761125512) (lf 109961632350236) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5839069255) (lf 140748494503963) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 1153049058022850582) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 139650862661696) (lf 12953460911) (lf 12953460911)) (node (lf 7449747527) (lf 16845930564) (lf 7449747527) (lf 7449747527)) (node (lf 68727329415221) (lf 127554355527716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108525670533) (lf 14228414548) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 7305586267904576503816) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 129754720993336) (lf 2056435) (lf 2056435))) (node (node (lf 1297089471455658008) (lf 963880284506996808) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 4094009373) (lf 1062934733740933134) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668560) (lf 90169483231246) (lf 140752589668560) (lf 140752589668560)) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 8264961085922410414108) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1071947981182058534) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1071953475719790624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 878300893584719896) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 7379481350381815316524) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1062958374113345606) (lf 15101206729) (lf 15101206729)) (node (lf 16443547829) (lf 1153030367398641702) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 1130504670667014152) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 96766150443016) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 1153055658179723332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 4362592303) (lf 1130534358286712852) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 936830091722489876) (lf 1892547) (lf 1892547)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 139648178307096) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728441) (lf 1130538756467507222) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 10066591766) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778629) (lf 3211625) (lf 10268778629) (lf 10268778629)) (node (lf 26941189349415) (lf 100067235512366) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249747652) (lf 1130531061630828592) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139654017663206) (lf 1044949469739221024) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 9298167914032467279916) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 15973179502) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 8560181059691454447664) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 1008901984982138926) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 882790748511567884) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 9003083039456151584776) (lf 14832803997) (lf 14832803997)) (node (lf 17248821441) (lf 8707908152260916215888) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 7379562404179991855128) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 2056224) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 101165136543766) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3342711) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 105565330604086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906611409) (lf 12349300792) (lf 15906611409) (lf 15906611409)) (node (lf 1657385143260479568) (lf 91270471270436) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 99516071190675) (lf 12080930868) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 9371810779537410097204) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1099008061853302892) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443580601) (lf 1153051258790969392) (lf 16443580601) (lf 16443580601))) (node (node (lf 85837127663781805736280084) (lf 1135007172595253302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1400987) (lf 747682759824424974) (lf 1400987) (lf 1400987)) (node (lf 53332555735073) (lf 108861046964236) (lf 53332555735073) (lf 53332555735073)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 138548935098396) (lf 3154485291) (lf 3154485291)) (node (lf 56630687883271) (lf 882796796832153638) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258185) (lf 828752495148040224) (lf 7047258185) (lf 7047258185))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 1450157) (lf 138551887888456) (lf 1450157) (lf 1450157)) (node (lf 12322920488879407054918) (lf 1130533261996294212) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724936101522781667380) (lf 135250937036836) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7822230220957885309074) (lf 14362001475) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 9298167936022699835476) (lf 35737953542169) (lf 35737953542169)) (node (lf 778267) (lf 891787497707929608) (lf 778267) (lf 778267)) (node (lf 14020088513050675347516) (lf 8781713129760258621496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 352291) (lf 963886874261880899) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 140754333843470) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 96766553096206) (lf 827427) (lf 827427)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 9298023790048298139676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 1130538757541249062) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389500973) (lf 936849882931986464) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026924173) (lf 954870333587488792) (lf 14026924173) (lf 14026924173)) (node (lf 64324987412517) (lf 7896017206044386557996) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 1107994370387132486) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 134151559610406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 819738705199775878) (lf 864785697394393132) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288703129) (lf 9127026696) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 7305739390291907379208) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 8781587036667273412678) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15369281669) (lf 6346382606463792283672) (lf 15369281669) (lf 15369281669)) (node (lf 8523341871) (lf 1130494776001740822) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1098959680723746836) (lf 1925283) (lf 1925283)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7895981166252251250712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 137999849668640) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 6125057705276382412822) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 117659421818926) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747592) (lf 1071953478740197424) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017630382) (lf 15570108448) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8264961095818015064110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 16846340214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 8560226095687728234544) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 828746454143238280) (lf 878307492533633076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 16845471756) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1152999579327774732) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 130857453863016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 15637717129) (lf 9298023787849274884120) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 792723704772952100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 108861718052886) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888517) (lf 3375485) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416622125) (lf 123157516910646) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906414733) (lf 1071957876786708536) (lf 15906414733) (lf 15906414733)) (node (lf 7986913395) (lf 101166076067876) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 12214362166) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 9371846809433940754486) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 1130538762373087342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134904) (lf 8560172056890246201400) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 990878240020267148) (lf 963877535526600768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 1130504671069667342) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 130851279847436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490059))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 8264916049926136627228) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 936839992360697894) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241481) (lf 11140382752) (lf 15638241481) (lf 15638241481))) (node (node (lf 1417357) (lf 734172511369134104) (lf 1417357) (lf 1417357)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130538759554515012) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 96768163708966) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 1405158271937314840) (lf 138004682096667) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827037) (lf 1071931485487104008) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 114362363281476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 891797948303196180) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 114358739402766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 9371954881531346681884) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532530700077023300) (lf 828759092217905179) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676909) (lf 1098979471933243424) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879424137) (lf 1134996726496591896) (lf 11879424137) (lf 11879424137)) (node (lf 64325255864357) (lf 8264961094718503436332) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 16846028880) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 7305739412282139934768) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386017198214) (lf 963864889196724268) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622745) (lf 1130531058946473992) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 1153022668803866632) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 129755660517446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 1130511268676403222) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7674674278363839266836) (lf 1876069) (lf 1876069)) (lf 3326247))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 100065759117336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35737953509409) (lf 16845553686) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117))) (node (node (lf 1188989885655097350) (lf 3514795) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 6936768500368374268044) (lf 109962706092076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 891809493645049904) (lf 110514274869385) (lf 110514274869385)) (node (lf 909415) (lf 1044942872669356064) (lf 909415) (lf 909415))) (node (node (lf 114358739894408) (lf 10469531676) (lf 114358739894408) (lf 114358739894408)) (node (lf 93091568025198314593337364) (lf 9371810775139363586092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 1098992668690514000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798732086115580952630) (lf 1153022671488221232) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 31338296188951) (lf 1144008874291871788) (lf 31338296188951) (lf 31338296188951)) (node (lf 516157) (lf 1130538755527983112) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 127552476479496) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 1153052359779008582) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335443) (lf 3309881) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 9297942723055982067736) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 107762541953056) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 91269531746326) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 105565196386356) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 140749299908635) (lf 1925323) (lf 1925323)) (node (lf 7449944145) (lf 1062977062656868384) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 9298113871936450363438) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1071984265065775208) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001717) (lf 130853695766576) (lf 17249001717) (lf 17249001717))) (node (node (lf 221195) (lf 1135006073083625524) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 1130537656284774412) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 140746883858444) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 17181802604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 98966515908636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295801989) (lf 1044925283906158628) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 130851950936086) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206988891270258692) (lf 3506557) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11879702701) (lf 117660629778496) (lf 11879702701) (lf 11879702701)) (node (lf 1062970471896088716) (lf 1130512371275055172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224480056519836713138) (lf 1153029267752779812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 13423108168) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 9371846814931498893376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 8781316786604770230280) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 1153030368606601272) (lf 1040507) (lf 1040507))) (node (node (lf 53328528777241) (lf 1144019869408149568) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094074925) (lf 10403037198) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 936826793187606542) (lf 123709958095056) (lf 123709958095056)) (lf 3260685))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 8264952078723155656732) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1130531060959739942) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 11811553312) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 774708756306296856) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 16845946950) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 1153029267886997542) (lf 16980549845) (lf 16980549845))) (node (node (lf 100615582834835) (lf 17046986878) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 1130493675550572552) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1153012773199069192) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 135253084520516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348923200854310916) (lf 1135024766928781398) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9298023808193998979228) (lf 1130531059751780372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876131) (lf 738671705165398036) (lf 1876131) (lf 1876131)) (lf 3178789)))) (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 11745419399) (lf 117657945423896) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779502624) (lf 1071941933532561430) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7852564517) (lf 882787994900365334) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 11812429872) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 1044943972181000224) (lf 8523735087) (lf 8523735087))) (node (node (lf 114361021595784) (lf 878297595318222876) (lf 114361021595784) (lf 114361021595784)) (node (lf 101716973625493) (lf 9371900847131911159852) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 16846225512) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1153029268558086192) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 864786796906020910) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 738675560435449868) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 135249057988616) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 134154378182736) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 15637880999) (lf 7084369463003828371480) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 114359611818016) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 9076590800270807924758) (lf 7986864231) (lf 7986864231))) (node (node (lf 80396297311661228071944203) (lf 3252619) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7010555477762724118670) (lf 123157382692916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832771269) (lf 891813891691561016) (lf 14832771269) (lf 14832771269)) (node (lf 7315726385) (lf 1099008059235991584) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801187861) (lf 11677491246) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 8264961099116549947444) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 1130538761970434152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 8707908134668730171440) (lf 16577798329) (lf 16577798329))) (node (node (lf 1286173) (lf 954870335600754742) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 698140415144149006) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 7305703363693911605260) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 8781713156148537688168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230536) (lf 116558702215196) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6912811079) (lf 140748495478820) (lf 6912811079) (lf 6912811079)) (node (lf 9076870068535266164902) (lf 1153051257046138902) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450159) (lf 116561655005256) (lf 1450159) (lf 1450159)) (node (lf 5436399631) (lf 1044942876092203076) (lf 5436399631) (lf 5436399631)) (node (lf 68727329300533) (lf 129753378816036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 9298122889031309770816) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 82472499068936) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 130854232637496) (lf 2056427) (lf 2056427))) (node (node (lf 1297089473536073752) (lf 1008916280780783688) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 8389107757) (lf 1071941932995690510) (lf 8389107757) (lf 8389107757)) (node (lf 140752589652176) (lf 8781388847497343172622) (lf 140752589652176) (lf 140752589652176)) (lf 3195157))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 9297978754052024352796) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 1130534359494672422) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 1098975073886666784) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 8264925065921484406828) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1130533262130511942) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 114360350015526) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 878297596391964716) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515703) (lf 882790748243132424) (lf 1515703) (lf 1515703)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 114362497499206) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15369347237) (lf 1144037463741677664) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 1098963531162615828) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 9932374036) (lf 1892515) (lf 1892515)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 6420241640352802766872) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 140754333909014) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241477) (lf 1044917583901622294) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122437) (lf 3260777) (lf 1122437) (lf 1122437)) (node (lf 34637904994343) (lf 105564793733166) (lf 34637904994343) (lf 34637904994343)) (node (lf 936859236700815496) (lf 1062946276330831899) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 1062963868517138464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9371954890327439704108) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 16846274670) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 8781541988576371720240) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 1135002774548742190) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007679) (lf 891797947766325260) (lf 1007679) (lf 1007679)) (node (lf 2072797) (lf 1153052355618258952) (lf 2072797) (lf 2072797)) (node (lf 1157564759124213952) (lf 8781695128555888640080) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 15637815461) (lf 7822284261949826400280) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 130852286480416) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 8781478923887937257494) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 109963377180726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906513037) (lf 16845832248) (lf 15906513037) (lf 15906513037)) (node (lf 1657385143260282928) (lf 1153012775078117412) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 117108257235091) (lf 12080144436) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 8265096207105371308084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 1130537662727225452) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248886969) (lf 1153052358302613552) (lf 17248886969) (lf 17248886969))) (node (node (lf 85837127663781805736280076) (lf 1144014371850010678) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056363) (lf 1130494775464869902) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1153030365653811212) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 3154468875) (lf 139648446742556) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 1130511269750145062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 11006148640) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 12953460909) (lf 139651399532616) (lf 12953460909) (lf 12953460909)) (node (lf 12322920481182422974478) (lf 1071964473856475204) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 13724904574675183108148) (lf 17181212708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937331252) (lf 9372081013107238862932) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 680011) (lf 936823494652723208) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 9003074058645175894072) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 1130494775867523092) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 107761669537806) (lf 942183) (lf 942183)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 8265096193911231774748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 140748628738075) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484331) (lf 12348489760) (lf 16980484331) (lf 16980484331))) (node (node (lf 11879440521) (lf 963859940656201752) (lf 11879440521) (lf 11879440521)) (node (lf 64324987412501) (lf 8264952087519248678956) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 1130538759688732742) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 135251071254566) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963853893275631750) (lf 878307491996762156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526453) (lf 10402988040) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (node (lf 141304358887647) (lf 9076734941847163109446) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413499013) (lf 6715317487938654404632) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 792718756635082774) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 140747420729364) (lf 1990851) (lf 1990851)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 8264916047727113371672) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151792) (lf 96760244731931) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676901) (lf 6789140491931134230550) (lf 15906676901) (lf 15906676901))) (node (node (lf 1253513) (lf 3408241) (lf 1253513) (lf 1253513)) (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 1130534360165761072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 15972810784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 1134996726765027356) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 9371765740242601426990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 2097307) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805995245751) (lf 8707800048277673082928) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165338640520) (lf 900827139937992756) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548467) (lf 1044920335097200652) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 82472767504396) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 135255500439656) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 8265096191712208519192) (lf 12416589961) (lf 12416589961)) (node (lf 11953940565910645915652) (lf 891802896575283236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1153030366324899862) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719405) (lf 138550679928886) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298791108) (lf 1130534360702631992) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7852679219) (lf 8707691955289546227748) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 13087719478) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 8265096208204882935862) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 140754334629998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135256306679992) (lf 1153029269094957112) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651873428) (lf 1008911880586788928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 882790748645785614) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457250336) (lf 135249326424076) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522827))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 9297933718055750565916) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 1130517866820010022) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908965) (lf 1062940778772611104) (lf 1908965) (lf 1908965))) (node (node (lf 95118293049477) (lf 878287699444989976) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 139652204838996) (lf 3557187603) (lf 3557187603)) (node (lf 6510223433) (lf 140754334285892) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 9076590809066900946982) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 130852286586990) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 140746615422984) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 127556503011396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 1144030862041055299) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 936833944576983060) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 127552879132686) (lf 1892581) (lf 1892581)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 95669054717996) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101424440460528091144) (lf 828759096714264624) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16980484269) (lf 140749836845088) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026907785) (lf 1135014318682636312) (lf 14026907785) (lf 14026907785)) (node (lf 64325255864341) (lf 7822284272944942678060) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1044949473161969744) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 101166881374256) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526425) (lf 1062934733338279944) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 107761266884616) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 130855172161606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 891797948437413910) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 101165002326036) (lf 7315726437) (lf 7315726437)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 105563317338136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 96716463925156082222497824) (lf 1044920335768289302) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693637) (lf 130851816718356) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188989885655097348) (lf 3539297) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8707709976289488486564) (lf 116559775957036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 1130512369932877872) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040495) (lf 140750642249760) (lf 1040495) (lf 1040495))) (node (node (lf 936845489046913160) (lf 13087506460) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 93091568025196665124454420) (lf 7822320301741961707564) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544200348022960848916) (lf 1107999867945271376) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783987) (lf 7305793455477668479024) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301641) (lf 1144021519279570988) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 698136016963354636) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 129751499767816) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 127557308317776) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 9371729699350954491928) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 138001863180320) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 6789194535126662774806) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3342709) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 109963242962996) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 140749300785200) (lf 1663115) (lf 1663115)) (node (lf 7449944113) (lf 1071984262045827104) (lf 7449944113) (lf 7449944113))) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 8265105211006091182126) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248672326) (lf 1130534363923857512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896681) (lf 134152230699056) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1107970729880502284) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 1153011673955860492) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 135255903092846) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230564) (lf 100066027552796) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 1062939682415673380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 135249997512726) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 106114751783085) (lf 123158187999296) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472298741900) (lf 936856485035114564) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2007157) (lf 108862657576996) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 13422362691) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 8265096213702441074752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 675614713043927048) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 114361557975096) (lf 2072827) (lf 2072827))) (node (node (lf 53330676293661) (lf 1144019866924638272) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094074909) (lf 16845488142) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 1062927584633028622) (lf 140752589668572) (lf 140752589668572)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 9297969746852769595420) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 1062940781927301158) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 1044931877552914464) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 878296495538143256) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 139653010145376) (lf 16308953267) (lf 16308953267)) (node (lf 1712329) (lf 1044943975603830854) (lf 1712329) (lf 1712329)) (node (lf 16980549813) (lf 7674737338654227218470) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 17046683715) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 1130494775062216712) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 7231916385199915925512) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 17181474884) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927598900822020) (lf 1144031966183538774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 1062934734143586324) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 792714901499150356) (lf 1925351) (lf 1925351)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 123155503644696) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238511067168) (lf 1130534358420930582) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6778560549) (lf 891795194289324054) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778631) (lf 3342691) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488437388) (lf 139649520484396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 16845766704) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 140750776483872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8265105209906579554348) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 15838961772) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 7674737344151785357360) (lf 17114783959) (lf 17114783959))) (node (node (lf 31338296188937) (lf 900815593925050414) (lf 31338296188937) (lf 31338296188937)) (node (lf 516147) (lf 747682759690207244) (lf 516147) (lf 516147)) (node (lf 1810645) (lf 17180983304) (lf 1810645) (lf 1810645)) (node (lf 17249050817) (lf 135253889826896) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 8264961083723387158552) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 262171) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1153018271696814102) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906513093) (lf 1130512370469748792) (lf 15906513093) (lf 15906513093)) (node (lf 7315529777) (lf 140753326932000) (lf 7315529777) (lf 7315529777))) (node (node (lf 83418980840614172431630340) (lf 13087653934) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 8265006135112823734324) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1071986461069115419) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985321) (lf 8781695110963702595632) (lf 17248985321) (lf 17248985321))) (node (node (lf 18143888187405) (lf 963877534855512118) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466523) (lf 85221680873486) (lf 1466523) (lf 1466523)) (node (lf 139653010940118) (lf 1153018271025725452) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 1153052362329145452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432214152) (lf 117658213859356) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6912925767) (lf 140754334023716) (lf 6912925767) (lf 6912925767)) (node (lf 1908841) (lf 1153052356557783062) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 12953460911) (lf 117661166649416) (lf 12953460911) (lf 12953460911)) (node (lf 7449747471) (lf 1130531062973005892) (lf 7449747471) (lf 7449747471)) (node (lf 68727329169461) (lf 130852890460196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 9298167925027583557696) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 8781325793804024987656) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 135252279214136) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 1130534357884059662) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 91268994875406) (lf 843877) (lf 843877)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 7822284264148849655836) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1130537658029604902) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501035) (lf 1107982273275625504) (lf 8389501035) (lf 8389501035))) (node (node (lf 95667109314694) (lf 864780748853870616) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638579221) (lf 7084360466799689891884) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1071965573368102982) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 127554489745446) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 1130511267736879112) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1153018270757289992) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 8560226107782356140102) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12148056197) (lf 1144052854756982908) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 1130538756333289492) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1044916484389994516) (lf 1990891) (lf 1990891)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 6715389545532692463640) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 90170355646496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 1071939182068498454) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3309929) (lf 13490004101) (lf 13490004101)) (node (lf 26941189316623) (lf 109962840309806) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 1062946279485440048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877742) (lf 1071971067906097184) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 954852741669879836) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 8264952088618760306734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 16846323828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 1153030368069730352) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122707067016) (lf 819754099167117364) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 936833944040112140) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 1153055654153191432) (lf 1810589) (lf 1810589)) (node (lf 3162371) (lf 8781713142954398154832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 7896071238244798824472) (lf 12416491657) (lf 12416491657)) (node (lf 11953868501719538221060) (lf 138004682096672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 1153022669743390742) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 116560447045686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611397) (lf 1130531062167699512) (lf 15906611397) (lf 15906611397)) (node (lf 1657385142991847472) (lf 6789194542823244169252) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 9298167918430513791028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 140754334613612) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134952) (lf 7305793459875714990136) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 85837127663780156267462668) (lf 954868685058244672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 792718756098211854) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600452128) (lf 114358605185036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 7181033515) (lf 6420241642551826022428) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 891803996086911014) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 1062939679260966944) (lf 15638257865) (lf 15638257865))) (node (node (lf 11611119757) (lf 117660831105059) (lf 11611119757) (lf 11611119757)) (node (lf 1581233) (lf 117661971955796) (lf 1581233) (lf 1581233)) (node (lf 12322920488879407054862) (lf 1130534361507938372) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13724936101521842143284) (lf 9003074047650059616292) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7822230220957683957892) (lf 15033172003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405154423445291032) (lf 9298167937122211463254) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 679963) (lf 9127067656) (lf 679963) (lf 679963)) (node (lf 14020088513050138345532) (lf 108864805060676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 1130500273425743892) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 1153029266276384782) (lf 843843) (lf 843843)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3490139) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 9298113862040845713436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 140748629696550) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 1062950674377408544) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026924169) (lf 1008895936929988632) (lf 14026924169) (lf 14026924169)) (node (lf 33538930286613) (lf 9297969755648862617644) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309215443) (lf 140754334302278) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 17181229094) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198226) (lf 900814494413422636) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 9127813128) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 8560117987306438590472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887615) (lf 1153035867104346182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229502117) (lf 7084252369413516525592) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1130500273559961622) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 7305703368091958116372) (lf 1990819) (lf 1990819)) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 9297933715856727310360) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231119024) (lf 96767425511456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547845) (lf 9076536757075279380502) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490135177) (lf 3457393) (lf 13490135177) (lf 13490135177)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1130537658700693552) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 16375513120) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 2097403) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 8781587024572645507120) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101165338624136) (lf 954862087988478004) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548459) (lf 1062934733606715404) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 738667307118886924) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 130857722298476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 15637881009) (lf 9298167903037351002136) (lf 15637881009) (lf 15637881009)) (node (lf 14295834821) (lf 1130512369127571492) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 114359276273686) (lf 15638257831) (lf 15638257831))) (node (node (lf 1206980094170578948) (lf 3416479) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362477615) (lf 139650191573046) (lf 4362477615) (lf 4362477615)) (node (lf 990906280788394124) (lf 1130538758749208632) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577896691) (lf 9076626836764408348708) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 12886237248) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 8265105215404137693238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1152998479547695112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999036600) (lf 7674737348549831868472) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990895282651873420) (lf 1008913531800387648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 1130511268139532302) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323032608) (lf 17181016076) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178765))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 7822203199355556839452) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 11141341222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908937) (lf 140748628738080) (lf 1908937) (lf 1908937))) (node (node (lf 10537246853) (lf 10939990040) (lf 10537246853) (lf 10537246853)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 663625) (lf 936857584546742342) (lf 663625) (lf 663625)) (node (lf 139104664576213) (lf 1153018272770555942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 16912769148) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 698134917183275016) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 8781388844198808289288) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 129755526299716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 10403086356) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 130851414065166) (lf 1925349) (lf 1925349)) (lf 3522845))) (node (node (node (lf 1188963496369373188) (lf 3408225) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577765) (lf 98967589650476) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754491495030974873608) (lf 1130504673351368752) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1135037413930598572) (lf 891820483057057824) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14027202701) (lf 1144003925751349272) (lf 14027202701) (lf 14027202701)) (node (lf 64324987297813) (lf 7896071249239915102252) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1062963871671484496) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390070) (lf 8707691961886615994416) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 1253401) (lf 1253401)) (node (lf 1581241) (lf 1130533257969762312) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 1153029265873731592) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 134153707094086) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30239724199943) (lf 94568200896536) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 1130512368188047382) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 8707691946493453205524) (lf 7852597349) (lf 7852597349)) (lf 3391789))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 109961363914776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 1130531059885998102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 17181081620) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778631) (lf 3162467) (lf 10268778631) (lf 10268778631)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 936845489918836784) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 936857579513495584) (lf 8523735087) (lf 8523735087))) (node (node (lf 114361021612172) (lf 774708756574732316) (lf 114361021612172) (lf 114361021612172)) (node (lf 99517816152213) (lf 9298059827641410191404) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 1130538760359821392) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 107763951239216) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 810743601377476654) (lf 18143619751945) (lf 18143619751945)) (node (lf 499755) (lf 698140415009931276) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 130851011411976) (lf 1843421) (lf 1843421)) (node (lf 17249067201) (lf 129756331606096) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 8264952076524132401176) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 108862053597216) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 96767089967126) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3162487) (lf 2885787659) (lf 2885787659)) (node (lf 105015105872015) (lf 116560312827956) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415749) (lf 882806692436803640) (lf 14027415749) (lf 14027415749)) (node (lf 7449747505) (lf 140753058463776) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004465157) (lf 13087637548) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 9298167915131978907694) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 1130537662458789992) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001705) (lf 135251742343216) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269907) (lf 864791194952532022) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 140747891376140) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 91268860657676) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 17181818990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 105563585773596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 1071946881670430756) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 17181098006) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 11879702701) (lf 138551351017536) (lf 11879702701) (lf 11879702701)) (node (lf 6376005703) (lf 13154607172) (lf 6376005703) (lf 6376005703)) (node (lf 68727329415253) (lf 114360215797796) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 9298113881832055013440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 6124994647185017716744) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 127555697705016) (lf 2089211) (lf 2089211))) (node (node (lf 53330676293657) (lf 954873085252239432) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389107765) (lf 1044920335231418382) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 140747018076174) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1130533259983028262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1062946276330831904) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997189164187654) (lf 810737553325326360) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308920467) (lf 139654889193596) (lf 16308920467) (lf 16308920467)) (node (lf 1843409) (lf 1130531063107223622) (lf 1843409) (lf 1843409)) (node (lf 16443547861) (lf 108862791794726) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 17047249022) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 1130500272620437512) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 7305703361494888349704) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 1153052359644790852) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12148121765) (lf 1135030262339436640) (lf 12148121765) (lf 12148121765)) (node (lf 4362592311) (lf 1071941933398343700) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 828743699054985236) (lf 1990887) (lf 1990887)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 138548666662936) (lf 12282290311) (lf 12282290311)) (node (lf 11806208974138999439392) (lf 1130537656955863062) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906709733) (lf 936831191234117654) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1044931880975925296) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 13959299104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 9371909854331165917228) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 16846258284) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 108863462883376) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428900450345598996) (lf 900827139535339566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516139) (lf 792718755963994124) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 1153051256106614792) (lf 16980353237) (lf 16980353237)) (node (lf 141304224555201) (lf 17181573200) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 9297978751853001097240) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 1269792) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 7674674279463350894614) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3309943) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 139650057355316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027366541) (lf 1130517868027969592) (lf 14027366541) (lf 14027366541)) (node (lf 7047094321) (lf 140753461166112) (lf 7047094321) (lf 7047094321))) (node (node (lf 86321931657363) (lf 12080021539) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 9298023803242437673012) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 1130534364192292972) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985273) (lf 8781713125362212110384) (lf 17248985273) (lf 17248985273))) (node (node (lf 85835946946058649289785356) (lf 1008913531129298998) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2056371) (lf 738675560569667598) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 5839052807) (lf 792724804284579878) (lf 5839052807) (lf 5839052807)) (node (lf 7047274569) (lf 792723697592205344) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537246853) (lf 3473791) (lf 10537246853) (lf 10537246853)) (node (lf 12953460909) (lf 123158724870216) (lf 12953460909) (lf 12953460909)) (node (lf 7449665551) (lf 1062957274601717828) (lf 7449665551) (lf 7449665551)) (node (lf 13724936101522781798452) (lf 134151425392676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7822122132367603810436) (lf 14362632278) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 9371954901322555981888) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 882780298318970888) (lf 778315) (lf 778315)) (node (lf 14020088513050675347548) (lf 17181376568) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 1130538755930636302) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 1153012773601722382) (lf 942181) (lf 942181)) (lf 3293463))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 8265006121918684200988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 1107976778201088038) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501029) (lf 140749299908640) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722761) (lf 954852741401444376) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864371) (lf 7379508371979579588652) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 1130534361642156102) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 129753513033766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 891797947497889800) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 7231952413996934955016) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 8707800060372300988486) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369412773) (lf 85772107743256) (lf 15369412773) (lf 15369412773)) (node (lf 8523341879) (lf 747682760361295894) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1071938082556870676) (lf 1925315) (lf 1925315)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 7084324427007554584600) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602264933595545776) (lf 91269867290656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443613413) (lf 140747554947094) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060967) (lf 116559910174766) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 1130533260654116912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139654017663150) (lf 140751447654432) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7748434236364146507923) (lf 954870333855924252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 7379517380278345973806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 16510050422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421719) (lf 114361021104176) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101165338640532) (lf 864790095440904244) (lf 101165338640532) (lf 101165338640532)) (node (lf 94905178124558540946620442) (lf 10403020812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 78074720927756) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 129757942218856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 15637880997) (lf 8265006119719660945432) (lf 15637880997) (lf 15637880997)) (node (lf 11953940559313576148996) (lf 747687708499165220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 107762206408726) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 117659958689846) (lf 1450033) (lf 1450033)) (node (lf 14832672909) (lf 1062950674377408539) (lf 14832672909) (lf 14832672909)) (node (lf 1657384043480219696) (lf 96768029491236) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 1108016360619688046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153056760913526968) (lf 107764488110136) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 846763051944411276) (lf 954868679756505152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 828747553117241358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348640) (lf 127552744914956) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 7379472334386467536924) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 1130512369261789222) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908967) (lf 140748494503968) (lf 1908967) (lf 1908967))) (node (node (lf 1286285) (lf 139651063988259) (lf 1286285) (lf 1286285)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407022094) (lf 1130537660042870852) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980549875) (lf 6789194543922755797030) (lf 16980549875) (lf 16980549875))) (node (node (lf 7822230220957885309060) (lf 15033720928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271937331224) (lf 9371954913417183887446) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 104576584825608356753915930) (lf 1044909887320227848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 1153030369411907652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 1130511268542185492) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 108861181181966) (lf 942147) (lf 942147)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3539291) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 9298167905236374257692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 140754334040102) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484325) (lf 1071957873766367264) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202703) (lf 1008913529116033048) (lf 14027202703) (lf 14027202703)) (node (lf 31339638464533) (lf 7084369473998944649260) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 13959913552) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 1153051258119880742) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026202252887867526) (lf 900827139401121836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515701) (lf 16845438984) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 8781478916191355863048) (lf 1810525) (lf 1810525)) (node (lf 140204310388959) (lf 127556637229126) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 125906229436549) (lf 7822122132363240767512) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 882790749182656534) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 8781442893991406600212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 7084333434206809341976) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620096901296) (lf 96765278027808) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547813) (lf 6494001593950499291158) (lf 16443547813) (lf 16443547813))) (node (node (lf 1646729) (lf 3482023) (lf 1646729) (lf 1646729)) (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 876619) (lf 1107982275759226928) (lf 876619) (lf 876619)) (node (lf 7449976913) (lf 16509747232) (lf 7449976913) (lf 7449976913))) (node (node (lf 46731190509587) (lf 1144021518205829148) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 9371810776238875213870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 1062977065811017832) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 127555160834096) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 954870335466537012) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 1130533258238197772) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 792710503452639244) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 94568469331996) (lf 15637815433) (lf 15637815433)) (node (lf 13490495621) (lf 11007123492) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 1153035863883120662) (lf 16577847527) (lf 16577847527))) (node (node (lf 1206988890263601156) (lf 3441021) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362477613) (lf 109964048269376) (lf 4362477613) (lf 4362477613)) (node (lf 1062963874826322060) (lf 140749837393976) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443662515) (lf 1153022670682914852) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 9298167919530025418806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 1152999579059339272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753864818872) (lf 108863999754296) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8117414155484147122316) (lf 1135012670153392192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 891797947900542990) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 1153051256375050252) (lf 141302345490641) (lf 141302345490641)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 8264925057125391384604) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 16845684774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 828759092217905184) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988677) (lf 10201096216) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 1130517868967493702) (lf 794705) (lf 794705)) (node (lf 139104664576181) (lf 101166210285606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256632912558071889926) (lf 16912449603) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107974297) (lf 1130485978969063432) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1153011673687425032) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 130855037943876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078338053) (lf 1008923977362178134) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091053) (lf 16845537300) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 17181032462) (lf 1990885) (lf 1990885)) (lf 3244321))) (node (node (node (lf 1188989884648439812) (lf 3473761) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304812884133) (lf 100067101294636) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 882802294390292528) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 936856480001851424) (lf 1957999) (lf 1957999))) (node (node (lf 14027202697) (lf 1144021517937393688) (lf 14027202697) (lf 14027202697)) (node (lf 93089501971846011145191444) (lf 8265006130714777223212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 1071971070926241872) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798732086116386258998) (lf 9002839867066505691184) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31337759301653) (lf 1135001675037114412) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 1130534357481406472) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 108860778528776) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 135253218738246) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 56628540203047) (lf 95667712540696) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 936833944711200790) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 108861583835156) (lf 7047258181) (lf 7047258181)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p29997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1643c87b486870d0c1d18344a16f073485b511d839e44723e4c1cf052a081407387f311561f22891c013001e05c2890c00f02e5447e0e7820521ae020288ec62900c2081a22cc42d08b1446e0e7810d02fe0c9c103816122331fd43e6c8970f990c7e038845c86370c7c1cd831aa22f1614454c5a70b85222609f85910a291bee2ec86fb111222dc4544af587820eec1de8af4a22b157c2ac83fb0ef937ae7398179831637aa0bac179003205d284bc70f212d444e6f58e7302fe3842888c10f0299443e2c285c2a21b23043ffc89f0ffd442e3138652a213094414f51078c4207e2882c50b0ae922ee14f88bb117a200a881c3f9067944062fa8026a1ff043c0b950fd8e8e1a5a7edc29f0e863f6a0dec1a503791ff687e87fc9e3b186481a41bd8b2a06f20f1c1cd006a09b40f14f1b8d0a3cca78ccf1b1e3a1a7478c50fd917a232a87dc1d70433191c10c50f98f2217222e5c37d083917262e585590b9143de469882d872e20ec4164819866a23344598818a1eb06940de50f386fa1052878c77507ea1a4a278c4f10d85228645b88a0a1df1dc434850ed83b2096401350eb8652081a874c3f50829439e00d85f6a1cb10940328452a1c71fa4451c8971145438616e83b6a1bf0e7c1d88282a1bb013c0a750db83ae190c2fb50d9840e435e34c87aca1ab1dcc34b50d380fe1f963f290d1916e1eba406c8ab1019433e34c888ea19b140c865c8bf10c322cc4304fd58e823f52360c5f70e921b042ba50c987d2101a3d0c8bb0f4221f42db50c787821d4221bc423086d431645a8846a18715842b984bc800f001c05f50c1839a078a3a8c7410ea142fe15586948e9f1d043a750bd84161a5285dc741078e1d4285cc4230bfe11c421b50b785ee180401c81e4a16b0d54859c7ef116a2072858c6f10ebd42be087814ea14f429c2db50ad8b1a10f425e50ab8e8e16ac38f877ca11b0fa484650a98b72429e20590a59102220c41b47618e8e0fdc2d487890efa18fc1ea85890ec219840ab477f8b521dfa851c5790b651e6e3a2858f0dc61d8a3bfc7470f120fdc3bf441f8b261d820abc7450ebe1d8435e86170bed05460a8801302ad107620f839908391e66006879b0f31118603a8460a1431d1c382877d0ac61b0a84fc5b90eda42767e7887aa0370b1480d4461885a14d43228460a1370ff43c0509986da1cf284bc3fb0ef542562c684c0a1271bac39d5091885a121431d845ea11f0b7419f508d8782102a845d07d103d422645a888ea10f043c0bb47818e8e1e02410c8971041421621581d500a2009a841c4ef0ae9420624087ec8f9722dc3e5507f979a2f2c2ba484390f2210a83ec8b70fc941ee24287ed8c7641da3cfc79f0fd902ce0d480b2a0f310b422d5077885a117283ac64120df192415646bf885a41ba184c3090c3e1afc3795073803e05c27f1c59f0e861a1426b876d10af3f8c42b50718cc21a42837c64908b941b60eb8218a0d7043c0b8506989c6170a428c851119221ea833c149026e009a832c1330286009a0ddc5910375418e2c68512a0c304ec013505f885a118282ec86f0b71416e1bd905987a20b3c20a5057885a19242305047834a411a82ac1d70c920862420c8410f8322ac3e0505391922142828c7450ec1413e45b883ea09b21ec433c8c910cd412e3ea887c8f4b1e9442b5049917a1ff2437cfd110f921ae441886e8f471e8c435481b90de220c40d5037834a40da823c59507a606f2822c84310f21faa821c593098541061e89012a07f197424d503d8b2a3eea81dc81311661f5a81bc597206d1dee3a3877aa07320fc45b8890a06f0f840de50358cc219f280cc2c92031231e46386b2a067204c45988bea063095c156502f84ae19e40f58284a05b179c2f68690a057176c2ee8690a0531e9c4615027816a19ac8095025917619c43d0889b0d6d408e35a88c7918e232444c50219ff219c446086b3113b1e9444e4ff987923fe280fcfcf117140763a185a50d0a1d9a80dc3d1082940661bd8414a02f0dc47e3501583b2076c1db501384ae0a227e0c7430d0a3f02808c74507be19ec3b14fe98e823fa2807cff10811403641987d5917a1f52805cff1080d40261eb82570586079c80384b30509401e0f383d7050540161e083bd160d204645e8810a00710bc2188574a00313b42834fff89da14a27e9cfd30d6d3ff608c86c50a293fee33882749ff3160c33887549fef0b747fac25707ae0eda7f9c1a10b0606c27f8cfd110653fbe5248a07154a3fb61ec813d081d3fae1b4819a9fd3160c3a94fe7828a06727f2c61d0889221e3f18699916a1fba34bc6970bca1a6241cc8d3080e1ea63d4883890131ea440447978f2e221c2ec4fdb9fb61db27f1c89f119d3f861b48fdf811a059c0cd4fdd853e3f6e4678805913e2012400c8c910013f6608780269faf13bc28a4fd58d661d547e9c89b1fa322f445d4fcf9192231a7e6c0b505111eae46388cf0f561e9445c88570eaa3f2e2a384d49f930dbc7e3c3cf08293f161ec83169f870f5c1424fc187d616943b68fbf88163ef646388c910613eee0d280e107ba06f23d3c7a70fb53ee626f8fb78b3a16e20ddc1a5027e06ea207c1a503751036207838308193ed60d0857d077e07140d84fb3814206727d8c2bd0d121ad22dec4a3097516ee2de85430b753ebe1a783e70819) (ReplayFast.packedGroup 6 0x42228f4c049021545fe280917ea3cf00c445a51e58c52194a8f1c51d08b1478605280e6a3bf20943fd8274a29f179c8a751d38c42474a8eec8690a49476e30091bca3b30fcc80b51d7806202028eac02b00aa01fa8e9c051088944c61a29130a2ab013c8aa4fe58c5e3f92840c077210147463178880a39b0be48e651cf80ea1fb28dfc63b237d470e317802b2385473630581e4a397183421b4669894619a28e4c2dd0681471e8458354a38b18bc02c91c38536470603f90d7040946fe242831ea37b00d413390c0a37700ec17b81e4a37301841939142a36f02943e451b585ba0fe41a051b38ab214ea8d8c3d7202546be06c84bea35b05147eb51ab82ca045a8d4c3f51f91469e2b185c2a34b0f4420a91a3874a0a228a5c06b22950a36193828ca34304f48cfc3d9098b165420744bf897e1574262417f8552190c836415f821a05fc0af519d8dae17da1b2c3650829466e1f98416a3331ffc3dd51978b6e209c43e519585ba0c528c9c2e509e1464612f85f6908318dc84346058c0a029401b826b017e210421b518f8a22054a8c6c3fb076d0cee030833aa3170fd420c51898c82417a8c3c5ff0ca545a604f9168a30b04e408b51838bfa194a8c0c037217145fe3048438a2fb2b340ad8ab2a2f7144c2b584bca2f315942e15169a2d237228bbc2bf1f8145a68a68ec709963b128aac50f02c145360359078a27301ac7f14ebd894a02ca61ecc3b187a15d270dce1b06623af270ec32706523872893c06902e540868108ec6a24b017c8b4511f8c52081288cc3f9067d42d60628026a1631e4420e47e18c6e41c23e1c7e10f85372e26584c91b9540be2d487850b0e171a810cec508ca3b027fdc5ff22153fe6396841c88bf192422f4fe38c76117a464c57d0b6d1eae3a087aa917b18a488c47c980be1f2245bc059223d22d6237912491671d0481048ad80b242d2455c4df1fc5227e1e58ffa912f01548b4488b865244e2441c05922a9220602c91348ba301842e8461d88561872424c065109121e6212912690ef01948a64179831a05e243ac74521611d863b0877e836306840d847578e821d5a0f0c1cd03c107960e681e4836706840d941b5834206d20d7c1a1035d10d621184348877108c21d4201839e0802229c42508a508160e782048407073c10147698e861da23b7c7430edd1dae3a1876a8ecf1d0c3b34873858640ba41dc7411ff11d4e3a087528eab1d043aa476d8e861db2055c83b01551f7641d87dc9053220c414479591061e52431c883110121664418862905f220c42c47d191061f423dbc82f0f6d1e7643c879c8f9f21e43e747c590f21f12427c89f109d204e4598812904f22f441347b9917a1ee2415c8c91055205e464881690e3225c45647e1912e1f823efc8ab0fbd1efe45b87be801b22d400645d9911617622abc8770aad20ae4388556905321d42ab482790e6155a1cbc82b072d1eee41483968f73209c1cb40ab8f7602aa3cac7b9015500363ca800c8f3b1e7400651758bda19f28a3c1a5228d44de0329136863f10b418f510783aa441a278c74909e1078e30381e2883f1d1420f501b87ea406a08bc1a7022d1b0e3a486c28ef31d1c3bc477d8e8e1df20dbc1a5036d06e60d281b8837f06940df41f983aa07e2334c74b0cd11d7e3a2875e8ebb1d143ae475b8e8a1d6a22fc42d08bd1d8e3a287629fd30f347f4515b8c8a456a855c3fb2155415603b9054a023164c808517387560e9419f50cf8dc61e4a146c5ff040f18a40e790cf040d0a1e143839d051945c6241907688b710b428e845aa113190483b47ef8c4e1fbc844910a9fef0fe47fb47db8fb60e5c441882a908f190c34847f9905e1fe23f7c1cf084a1fbc423820708a60c8428e8176a2df16ac84d509f8b3e427a867d0cf0ca5217e45e885ea2db075c1245105a01a101282bc07720ad143628691048873108c21c5143839e081a19dc1cf0c52450a10cc07303ae0cec10c516b8c9a09327f2c1cf1fc945a63149134a2cf01c482f51658a0a217c45e887d0b65458e2fe910aa1df19848775161a072442a8afd0d700f922363fc85d9105e22328aec63b08c641da8adc42d00ea14d422f511b80c2446a8acc58d0a29455e31d845d885a01ac22e513980b218cc89c515583160bec85ac329216a02123e3c8b50f8d454e00f80ec904b23244128396a2a3196c2fb5135839e44d28a7c5ed0d2945361939136a29710b431d848908b944e604286b90e0244e43fc451b8e2a0d0a28bc5170ab6146a8a4c7150a7911162158444a28f16440dc51458bba1a522e8c5d10b9a450e1938206810b073c042512f8bd217ac0134849884a0cc48939137225e21228a0c16b033544fe330913d8d2244ee38285f6a27320bc45848a7916a229a875c1cf00b2021631990ea8107020c0008084a1a3108c0188438a10f198434a41938326421a41fc25f076d1c0e868883e8dff1c0c2e986fea26f073c31a8206a1b3073c0c2832721b2020a89ac295040944ce14780eca26322543295119839e060c193815f2232081a897c8790fed44b62fd8652a25718fc39085ed0d3544a6862888e9fcb0a5c102453f8cba126229ec53d0ac614fa35fc0770d7d1af6277853a8c3b1af430e85f682c310ac7f2400580ae05840028080a23b0cc488e51278c62148c2295125a216016c44a87b58102)) (q (ReplayFast.packedGroup 6 0x2b441e98a49107622e44008fcf07320e6c9598ab3102a0cfc37a901c902b07ec1048a952462094415d8814a56b082415652b39fde2b4c4448abf21622a0c1878ad107a629248c5c83b21eb22e47e7904787de48aa7f7c889157e15543c3841c90b30e741cc839b04120ab43b8833e8f1f15dc06b90f48ec31e44567455591120b5455f430fa1622a0c18783c914920f0c552859711122afc7f787610aaa2b3a3b0c3d50f1e4852187c889157e1e34187455591122afc0e18a490837035c823430f8ec22b3c4448abf07aa164c3af86e324661b945658ab3154a15e416c841b15a61d0c1f78555061e281c54a837f2315106e1fb92b2861f42c454182510ec22b3c4448abf07aa107c33585930ebe1d0c2cf86870eda232c18787b9016a068420d476191122afc1ea841f0b261d7c33590b11506251c4a1876115a64ad454a923104a21a2c91992030dca2acc5668aa50b461be490888590342232c5249049208e02d46a452b5957e0f549074859952a48c4345876e902b1a1c14e455591122afc1ea878d24662acc8588a83038629242cb840f241e1d7c08c8a950d8a1b941288aa505b20d34181880f102a209442c85550a0d4ace1be8418a5630f543c6920ea5470b3480b4d4984a20aec13a441ba06e2922187c6c5102241244448abf21622a0c6a4834906f6281c0e18a49081e0464187841b1549352620e8419056e0fd495182748837352418182b705b2106c1f98ab2a54f0f84828529387c206ea6a4d04910224a4a444c889159e07146a490b1150629241de809b0702066c0ce810f023204f409d813f154a2b2c2bc92b1159a166c95352b1928e250c0b4816b004e2acc062834b05b240dc9338ad0a55f187c39d506181360e040cd8101033a043c03680e920c14ab6203838d06054a9e9538ad10af219c43aa88c32557218c954c4df0b654a9e94e8a489113161c44452a581360672951c25115294a8604d837503392226273929f1a9242c454188890f0a2b4a444c3eb02fa0ef491588cb1fa2170c2b1878b15a219c441d875114923fbc36286cd11122b2a94fc4e70b914a7606b9036a52709d41ca8302a46f1e2c90a48c787d61a142d288c69a930ffc91b8a07038e2b3c8588a8325362b4c1de82bf1a91483694988b89a930fac06b8d4907b22a941a8840710623f3c906529b8b16171e3c285a909ce171a94cc8610a0d4a5e0ac8528a52b101c41892939f9e48aa948c21522054a363ce85d8a4b70244085517d87d61daa858d0b122fa496c567517da2fa2b4c940c5a90f0a49ee2c385c4a4b7071492d517da2fa496e81e8a48a2fb42c41f583bf038a2b3c91588cb1fa2161c93d8ad10b0645f43aa522b8b4a496a906c4e70b0e170c2cc925aa2fb19ac94050b1957e0f4481e8a49251a2b4c8588acf038615f42cf8a0705a60d9455983ef06fe406c20e8a950f1a2b4434383cd25221db21b2c3f306c942c655f83d121622b443c785890cf64142858d28d15a640f45248abf07a2160c1698791246642c4906841d08362acc503834906e60e9455282d924562b2c2c2920302ea45f434b86851c994a464658fd10eaa4a3e33580d9234942c61bf90b0a51b2afc91ec3f707a20b4c91e528b878e1b343a9486b90d614a2944c1e705be0c52943c78d08394a1603a819a81a3139c2c385c2818f0344063528384ae0b1c1fe82b0a503139c2c380d9249549fe0f38314818f031c013527d85a2079c121527b89ce036433d924aa4f315942605277897a186630c8444a4eb402c3a9527385b2499a938c40724df3fc43aa526d8d0a231a935c56b098149a606c810aa4cf1b348195265828a1452931c2d920670f1c81987529f8f0f747e352619f9e1db292fc5a90b85497607582aa90cb1f74432525b8d0a1db27e3c58b1f8d49661bd808d03353f4e7e9874ea4af0dfc20c5255879a160c929c66b0ea949460f38316a41b0f44162920ca49f1b1418c524d8b12480a925d179098149260a28318a48f1a1c463524586fe1072921c8c310c616ca920c0d9051148fe1fb923d8f0e106a91dc07520d5231e463876ca4730fcc1b38414a46f292455f81c1140d48d6338883b221a09c2908c7430df20b64908523387e60d9c20c523187e22a52917c64508b1215e42b84d0a45b0774141522b878e1b340958303102a204c3d388bf036a1d5c05a866b051148a6345876ca44f04840d85033a0660c0a912c76d10ae1352911c3ab0509488620a83a50509487e05a81b4a43b0fdc3c4841aa437407c7f452198296103a90bc86b0edd4856372875ea4271b8c3af5211a1ee1dba907c2cd241b0fd420d520b8df21daa904c79123fd481e2b18510a40b0b6441252038b4e1712900c12b036947fe2c285c4a3fb0dec8fdc2d5083947e616a87910b9547de404885a90d721ac46851f58c8a11727e3c0d521e938861f9835b1f8d358610482aa9a93162c87a4d4780ea41e202bc0571a9201940318d469a93015c6b080611a91015e02b805900b638828f9c60d237944e60c890fe8913122489c51c7a39a0be48e34fd980aa01f23cac18b23761f9404145578a3a454a200c06d1fb10e5e31a82048397434c8de417f80de05fa055c4a101561e5442d8557072e13542d884010395454e036915302f547c605680eca3df00bc86991daa3db0aa407647bb853e20143dd51eb80e2) (ReplayFast.packedGroup 6 0x271c4e6899b17d6244a89ec63703aa005c89e51338352069c84284632112417e5b98b6b998e11a46704979817625e482f9133095a118c8448b6b16df11d46634b6b96de119c5b5513396e625e482f846308ee11bc66e91eb020941be1d883a7035203b4837831ea2631ebc03e512f899e2eea4bcc97920bf417c645510181da040282fc6a51a2134de02a8bc29a631a94676497981762dcc6988d3720be06a40d39085198e17fc0ea864d19c210b43209089004e43bc4bc804d1a2e32c45ee8625031644c4041505f8cc2186c0ea8569074e338421686410bee417c34887170ef934de69881a9034e42146638b73172e00ac97d4d31972e2dcc6458c3f23de1a9402c80551a2231745ce8bc29a3f18fc8774cfd8efa1a424bcc0bb0c36075433083ad0ade25e424b86410bee43bc39786c29997332c321863f18dd332e69b864718d1312e02d84529887069c0d2804d029d2f8633090da979307540eb824492f310ac216849683e707cc141496b834e06a42f991008c0b069c0d4912e891b1c1424686c289031f9403e40bb9916343424080bb0ac201144b540bb81762dca0e5c0a5017d02ee05d8b96823718d463240bb92f2120401481cb1792312c02d80bb0d562f1c61c828f0552318431a820518ca1fc4234907d1996078c0288c428177016c212826b005202943558605199601440278c4317c207340f187e30fce1fac00687c1068a02ec08d807c8c0b11a43024c4b98961aac6724c4b8ae61584320907708fe130a5e4c5730ac213020e5c5730ac213045e48607237a1fac1a28979090200a40d4907b1896072c8ea805b00b22efc8f68c549897181c8de87eb068a00a4670805b08d201f4663804f17ba346c0c5873319613116670846d19ed2f262b981a70ac206a46228bc918952fae366812b17d5312e03d82430e66312a674c437199f1c0c03f4c45844230fa5cec1a923d92d7683e880a92f31a846884481999e12024b5c573098512064bc8481073e0ec41448573034e0e9c2b081a9098610ac01381d7055a30e464a896b188a2d745ce4c4584ce09ac6224c95992a0a6414a8c68992b15cc2b485610ade2ec414b907e987306a4076497989020e7c1d882890ae6069c1d38561035232545c78c99187209b4261842b004e075c1568c4f12d60a6c0768bb489030e7c1d882890ae6069c2b081a9090232545c78ccf187209b44bc84c2999f15cc0d3856103522f2684284c29717314414a8bba96bb2e345c28b8b052a09a44b5448189024bf40d381a9179209a41358b8b03aa009c5ae86ad17292d76135842d172606a40d38269171642145c88b8d199e019431a80f516ba00c42348c64999f17bc2f483b1074e42fa632c1a901da0a3c8e04be5a1ae01fa5e4c39f07620a245bdc1a70352122e493848a92f310ac245c923004d12061cf83b105124bf40d38569074e06a45ce8c6516f6009c0ea85eb0be231141338be5199e1204674848b12ea11245e489790fe241f48ed91bd1a3e182c69886910e1a1236396877c891707542b985610982122c2468246890341dc2418481048d2f962b985610866130a5e4c1a90c6a01945e44b7b873e0ec414492fd18ca2e740d4842b085a333c67480370c6a01945bd8c4504ce18348608cfd0fc52dee632842d19d2019431a842b199e00dc2f081a903f22f9468f823916f611a403f87ad19fb1a645e4d135040a44cc5e44be598ca10b4674842b199e00dc23385ff17ca33f4421843699fb1fdc89286af179203d467e4be58856333c2168ce908ce19346328065006e2dec125830b061a01fc5f28d310f5e413c8bf52fd8ae6069c2b081a903ae009c21584c2a5f7016c31385ff226201fa97cc05b00fd25ae0d381a912d625a401348758b1e0f6c43a52f784120da41254199828a0dd40cc52f5886210b429c52f38e9619942ba52f183b2075c15552ef8afa489a976d037008e4a8a975c59f0e8606842be8826a5d30c4c96846ef885610bc25d46df8dbe1bbc2fb52e78936124c31d905e90db1e9443652e587e21a2c7ed4387a09616da13bc0dd037d09ce13b838704e54b8e2cf8ac8a5c316443c586e325b14b7e2bf86cd0eae432c80052dd81124b6e1658108a5b30f843af52a78b2e4a9a951c59725454b5e1c082cb259d4b5609e831a84eb0ef415c8274a4bb0e741cc820b24b94b4e326873a8bdb185c33e85ed0de54b4630f81f8a567165c95952cf8416090a966c369041e090a965c6c50a0d4b261fe82b38e1a16ac3be42af85660e9415752c7827e451a26ac3d909a909d61288274a58b06d4961c0b502054b061048342a3ef1c7c8fb52bf841245cc15652bd8ce20afc46352bb82d2066a95cc61503f14ade2c58feca56704f4951c3e1081d4a6606b81b89fbb1a2c7ee876ea49f0fd415643038d9a0c0a08bc4f7022d491e1bf84198f1a106280cc3f5203148c61ea90508b8b1e442e251fba53222fa8fbc16b0681477e1fa82cd0829135609e81b6853f0a7c8fb84d4a1630464927501d87ea4a8a7f7c3f308292ace12891de91130aec9234815904a1fec138478f86e610623b0c37d23f51556387877c861f222455f837d061e2b448588a830ce20f2c4448abf0aaa107440a841507ca0fd41fb8ad30ec2232c7e8875510761e3c5244761952a1a1c3b6859f0ec120567f78ad311122afc8588a83061e))) (q (q (ReplayFast.packedGroup 6 0x1a648628c011a1a198443c8ba5223e0a3c9898d16974b19fc6868ccb18de43bc63a484999ca2e6c6308c05005618d4424807f1a521eb49889312970f1abc627461d97362e1c5c68ba508de212203ccb8900f2187467241578eb247140ab47598ad20e9c1d6856f0d861d643be461d977e320c5c98d0d193247543d68699224a315405d90bd1a6101e605d805300f211bc5e38b97005601fc3d68345218a22545f98bb50c3a1a945e5461d80e62eac5da867f0d5e18725f9c0bb00e6343426584cf0c3a42f4605461d80a6343400d88791ff618742568cc68c3b07ec6658d0d198a33fc68286610c3a458c6814bc7978e00ac5cb4bc7978611bc05d805300fe1eb434c8c8b224a3172440c5ff086d01e605d8053191e2e6c5e3802b17e601fc3d6869900f230140398c610c6a220203ccbc701762e2403d8159238601e28e2c6610ee21a4a8e1cd0d099e348c85ec6430cc242f282ed3031d8d32965f98ce5193311dc23a8cdd095a33025f9c46f1a112e563178fe5040a0a6c5da4b89874e02ec03883b100ee0aac03a80531a1a2e5442184ad1712326463f8c4f176a323c5c7847523852e265f98b8917961a945e34b8997121eb434c8c9f112e47446914c9f98c21a946344bf39a1a12b45b7cb6f1a112e5605d8bf3172a342423b8cf6972b01c403b8053172a2e6c5e39305261d2e56029807700ea01c435780e797822e5462c8b89014a0a540734b89810647545c44bf3874e02ec03883b100ee0aac03a8d0d189e2ed46478b8f17e6321c0158477238a475464c87ad0cc2190434c911d193e1a4c3b88ca4997341743aa4bb7976e32e25c4cb8903022e1a5dbc4cf176d2e464bc8b91099e33fa98bc0ef01e602ea98ac1a7035217bc2f88026a62718fc34a5311851e1a64102530fa3aa0294073c0e70f59435e14a8185064e3f6486b8200a61b069c0d481d700ee009a869c60d007a434c860530b80b201fa073c7c701cd309e26584db061e309a984c00f01d94c1e03780eca603321c67f8fe518b14bfe2c183cd0ea94b7e5c88978a303460448888d9038e24628c0c93d2187070446e506f8ffe20d25c8c4cd170b132c67649798ae615a42b0856f178241fc2648bbe92d743bc0ab48438c82421a245c70d0a6d02ee4bc809f017625e42458c8b07620e7c1d38843050607ac0f4867503aa087c302896b170a17da421c0bb12f2122c64581a70352210c0ea8043043e009c30283b1074e2e1607a82ab210e3254496484392f22e144218c8b04ce30fa5c2cb8912f2122c1878b9101ea2e1405d80930c0a421c83b8ba1099e2e4a5c8c0bb12f2122c25683b1074e430c15882ad20de2e42861c0bb12f2122c25683b1074e03d484482ab172308b45c88b9b08ce2e4a67dccc71a12119c6704c3d988e133c5d74c158d4a2e82245c57312f2122c2b081d725fd2e2e1b6816b0e2a0d025bdcc2b184e13246194703824a4b7a245c48b1872122c64589790e060e7c1d88283182a210c5bd809f23d52dee2b985690ac215bc5c982671879210e0498b7a891730541d88703091625e464580bb074e0aac67d90c3192a2104980803504ce4c148ed87e70fd61f04421930723022e2a983c1cb177e01143029170a60b2f1c14a8c60a60330dc14a8baea187322c67d83a707620aac60a839f0e060a0c4bc93010bd625a41338c3b22e2430a980c9790ae6158497fc4bd034e06a42158045004d33ee60a897919f62e4a6e5c7830ebd33ee67d8605013e41da67dc5730ac2011425e4c158916305467d83b1182a15cc97f839f0e060a0c24589791916158425e83a707620aac6e581a70352011430280270be24c0434a8c94a607132c5d75301813e26326e5c1a7035211948f780450c0a009c2f88695192a25a41338dca982b4bfc1cf83b10e060a0c2458979191615cc2b08b9718724c0425e81a7035201140139303013e0c3c4ba826718294c0e2358d08a60302ec330839f07621c0c1418979034e06942b083ad0ade183c861867d008a123c30c82410dc6145418b809b029930e61d883a718714bfe2b98561085612f28f7c4cb177533ee2658b84891725e40d381a919f63374216848b03aa010c0134cfb92f2069c0d48c2b0916421467d8cc489172e544bc8c8b0762069c1cf81a905063b1c1338093091533ee11c809f19f6119c187411b9982016c26484cb19a62eec33086370d2a0aa408d8c5092f325e408547038ae6069c2b081a923dd10d63818434a5fb1b5c36152fb998e11cc67b52e9861e308a8f7d085097947b603f90d71fc9470662c847318a144f602c915f1fc9266e67f847319a525e64bc899b1a1144ce2678bb099fb42947dc4c39855a30e2617c02b00622e424cdc99b017612b45b9865d07620e9c67e8c2f056133f661c8100985f46fc5b5830f185d310e4438fe497d70d8418c499b817619844cd8beb0c1e19f431b839f0ad20e9c2b086910f061d7c392877c97d725e468449c7809a4ba24cdc9791a1218dc05d8661073e0ec414191330ad20e9c4e38cfd0ade18dc0d481a7073e0ec414190850176186c0ea86610ac20eb439685110d8617dc34880170e5a0ec43c190071335271e31b80bb0cc20e7c1d882830c3644cc0d481a7210a07542b083ad0ade1c9c39587250a221d7c89e802713360c64621869103361c34387817a9337069c0d281550cba) (ReplayFast.packedGroup 6 0x15468684b9015647044cd913d01ce11cc2668bba81cf2ffc0c08c2a815712cc68640559916055c68680790762069c1d381a900aa03c4055842d261a12148df82ab108632544c6802700a612cc64a807f0f5a1a643e380e7172a2e348f08bb081cf15cc2b485610ade2e848f0907e80ab0154055c0ab19c1015607381571a1a10b498684b90526015408d8cc7085a4c340d481a7004e07540ae803100fe1ebc8278c650b9a10da08dc05918b901562168157261a046c02c80551761046e1d3842d02ae4c341d882ab191606a40d38293004e075498a80e700f2343425c863b0d2a046a149c0e700f2343425c842d02ae4c3464583b1074e014c03a80710556067c64a811b046e0a4c018807f0f5e1eb48278699086e4c042e6820517621334634429397ee31446698ca70c5e43620cfc63b210d046e08d86a7198a4c040188be48237311c08d8cd282bb30dc628811b805e333c8e540e78156322c0ab80bb0236014c00e8cdd261a01d403880e6823702ec03d811b00e2041208dc0bb00a602ac64580791a1a2e4c246802b00fe1eb434c805319da3f9462a806f25bd02ae055802b172e343405580f10062111c03d84b90236308a078c4ad096630ba055cd0d075a12cc07883ad088e322c0ab807901562e4411081d7034e06a403780270856057402d807f0f5e413c66291cb1d8d05760d481a703ae009c215844700f61324619811b89260c3a055c0b500b610940cf862d0236038c61c806d00fe1ebc3d687b10d3243143ef87592602114c26484c716b631a460581cf072e44dc0c0852105260a44196815d01561e6208dc44712f24b7c24a8c5881e30eb468680790c1e198431b80f10cfa12cc13082810236343425c84b30c6e198402d8695051e17cc15490d323de33122f9cd0d0972016c03f90d30f5a314434c83968237016c763807f0f5a1a642658695175e0a3c1548397186d03c603c86371a1a19841d6805b088e183c1d883a70be601fc3d787ad209e1a6434a828f072e03c415590db044212cc08d91cb20b9046e2158d0d0c1e198431b861d088e046c66240f19a1a01ec07882a9182e0c3c25c84928c3b007487345f38c6e19842f985f50c390eb605d8d0d00f21e541d6806d00de006c3078637003a19842fb805b00fe1eb486286990d2a1a44147839717de21e43828c6e875b18dc33083b1074e42fc05d801b0c1e18dc00e86610bee0eb42b787b50d861b5c11090df0cf91ed600d860f0c6e007489f479599161e5468884cf17851e5602d807f0f5a1a6405d806f1a223f9462e462d8c5a18d4634475998663f9460b448d8036007430786610c6e17dc3488569074e0eb42b7848c82af322c00780bb0092011c025802900f2055c424875912d62dec115879500b62edc5c28b870f6a30f25c3d12f19a52e1600780bb008e2f9c2678ba88f6b225c0c587b50fd51e566608bd918761e546554b7b801e02ec03d804b02ae1d644b580f109260c3c5bd4b6f838a27ba4b5c00f0176012c5b5475980f2212431e800f0176005c686860f0cc21d6486d484992d6055c00780bb002a005c68680790c1e21240078c5518d230e4899496b82ae003c05d804b00f234340fd805916d625ac61c8c9516de1eb434c8fe5040a18d46764b6f805201fa4b5c00f0176005400b860f1093198431b85f70eb321243308015002e18761cf85610d2225ac3ac449580b207ec03f87ad0d323f945c2930082af003c05d807900f612540fd861d0c76012c663804b25f60164014807f0f5e1eb482786991fca10dc0248d0d0b9a18341028c47051e005400b860f073e158433085f70d26055c424c0df0cf9125603c800f0176012424a8c5d009621241158cc7187e32c43cac60d0f29225e30691ba9093003c05d804717b9187600780bb0092069c2b4856f2122090c1c0872b06d605c429d4495801e457403ccd0d00f2125425c8b6e892b342403c8d0d0c3a12540188848892b187424a80791a1a2e245c3805300e212cc643889718b12e1e5c4861d092a01e46868b871736316402c8b8e97370ec41d3884301e20aaa5c7c629171d225e5e08be5112d2e3e68683b1074e210c63282aa970f2e2430e807919162e3c64a8b8700aa01fc3d68699223e327a5c7c0e3170f1a945c34b8980f21254216930d008e18746868b8909662f6a5c4c49500f218746868ba500ee01fc0418055030e34dc5ce8b870d4a30725c3c5730ad215842b7907f01e233fa30ec6af0c3a01e402584d900f6307424d830e8c3b01e430e8495085a4c345c48b8700fd2e2668687af209e1abc5c44b8780b22e1a30ec0791a1a1abc30e449580f201ec6868b8f173600c45d384d9097212525d3c8491a192e6e3578d0d1736016c03f8ba58f5e413c4408848973734342598cdc892b12549744b8f9a1a320c02d861d00fe1ebc8278b89896612e464390b918fd212625984b91989187601884b918fd01e605d807900de18744248c9f189d212605d807900de18746868b89194a21245cd802b182a2e3a5cdc0bb00a601fc3d68699223e1a2468848498176014c6478b9b18c2348c01591ec8c3b2e246868ca500f2343433080bb00da01bc5c48053109218745c98c5517f600ac03f87ad0d32447c88e828f262633c230ec0bb00a62e2403c806f00da34343308849174a187431f90ef174d2e96015807f0f5a)) (q (ReplayFast.packedGroup 6 0x47be17187c6a3db1f4c3ec88250ffe47428f0c33f03f60a728e8c39505d609ba40cc3ef0df220643da482d905a23143a851cb842a0aaa8e2c6d909e10a8615091728603077418051c3a1de15ac85651c18d8a1ce28ddc7d51fa23fcc17d8fe8860704ac18146e78dce1b645e0519185fa3fa28bfc3c50b0204ac0d8516f8b0604ac9335163906645761f38408a04f0f342c187d51fa212348138754a2af1f5c40982fea28b1b9c2fb513f8aca12f236ac43108561442368c3db242910661ed83730831173e36a85cf0da144ee1fa8b92a2730fac9155135877a09c25e0c68d178144ce007814e93d71a144f54e0982ea3822897c8b91fd1447e30a8611063544560ad8adca20f13bc877c43d20c5439e30b867c83ef051c0fb831a98d331a43b650e3a21a1d4286fc61b0cf9436616e86e90db6085a41fc74b107d435e277858d087a1442869c5e50cf942fe2c68fd6974b1d245d24c7f808e31fa6e5c3db0dca372a841c58d210542f6372878312f109de2ca83d904ed42ee7de90b9877a102a0a5c6eb0b22052a2aac3fb0aa942c618a861f0631052e0a58fd69fbb16947ee509f8b2a130a848c61b206918b61f888010c5931d60a08c7483ff0fac20541fd83fe07f4946507f80da05c282ec25104dd403e465922aa01b3fc42054ffb87e22b926b0d00d081134a62c08d289a6f16949124d318b020efc694c1230361348e0b392909a2f17a42f786909a23005c012814e9a1b190c3494d09879a3fca682c4f50e0e1b6c6004d0385ba0cf267bc0b519ed33fe1d58282975716445d54307860e0eda67bc7a7091933c60c28d8c99db0b74387833e99cb19741244ce180d205da61ec3cd187907d60fa849499bb0b3c7e44cd39e463c7c34e8f20994b0b746278ff70e923292667c3e7069e1022665c3bf1f81331687186d299830f043a94cb18e3e1e02655c3bf077a2962653c5a3172d329616e8ff707f21d2c10b4c9f8c7e1c8264cc68f213532563c1870f222a1d7a647c6e52021322e37283db0f06321e2c9875e99071bd494b4c7f83da0c5263ac1ed063531be2d2922898d32ed44694c658ab615ac2614bef83b62fba630cfd124a53176814848c98b3156493c4c3d9fa21f547f98fe9023230f262ac3c11f8131463a5825b076d313e1eb81f50dd20c5a316c62d0539311e37a92d2988b19c41288270987f03840db4c3d8d8a305a61dc5830ea930e67e88754986f069c16f8ff49867160c1e68c33036109de0a38276986740a47f44c2f826a051c0134c2b87d22a6a613c2190335308e2ed9144982f079c18d4c1587560e741d88bda98170eac1ce8316980b1264256849698030b843614beb8cb22faa5ffc65d0e752fee16e87d184120cfa0c7c18f0fa220da5fbc2e10db642825f9c70d22dd2fbe16f802697d71ba439d4be78dd21cda5f2c58d087a2eb42884bdd89d614a25edd01523220eda5ecc3e715712f1e1f48bc6979740342064bc787ce2c625d2c2e1076d0c765d2831c978715fc338875497831a3c2fb4bbf84b619a25ddc70f0e752ede1f3900e976b1ea42044bb1910e450a5d7c68d0cd121e61ec8878975b15ac25d4bab87ae052c5d4c0e1037d2e9e0f7824c842f17dc3898217067d2e961d5828a8e271c2438985f69743079c126488987e222225cec3cd24692e6e3a1909e9733016486b48bd80c222f2424c6eb10912e5e1f8922881e3182c0784b9587f647da381c3c70e052e4e1ea9246972302349664b8f81d64b725c6c1c325dd2e261e29226970f0f5c9284b8580be44d2106c2c304191ed61f787b4898f0f6c263448d879a12325bdc03d23950e5e032839696e70b2c92e4b6b8afe4a2a5adc03b22fd272e034913890f3164490c406380c621e24cdd00b217506ee1e981ba931b10b498649798b2e4b6222fc07708bd25ae0289106841b0ff4347820d206123262cf84df24d9212616e814b17d5210e1e685830faa3f440d890b11fd11f7e2bf8123079a06c23e3c20922051ed62d1920a8f6316a41fd877c8f5b167c2db479581aa13523b4c0d7258d1d7638783408eb3166c46445f389be17ca385cb99172e15d2316cfcf0eda1da42a8832f865e2092302c3a507320b4414245f3838e16ea2b9c5b7213a1daa290c3f91ac113363759264898f1b943ae449587ae125225ac3d706ee079c24ad22324a112362c181b2890b1c3439c43ad8cf6107a196c70b22750a4e25484b50ae9081e30b8be0833f016488f415d891e455a0abc069021e06440bb411b8c821a42078c2fd03c9039e0079076815710f424d40798d221c349174067864e081a029c06d01d900fe0298b73007e019c98b403f9a1a01e40448463007e02ec30284b3097241dc6708cc708ca33da03cc03f1a1a069c2b485610352022405d84b30b86027c1878bad185601e4013842d184e272a03cc30f183a2eb41d381d725e2263414a8c16807f003c01f80ba80ab00f430690c080a7343402a805316d612b46224053815602ec038805300f60412029c42d02ae4c3462e80791916015405580bb00ea01c468680f10c76118c5e180530ad215bc073872b0a761162073cc0121ae32c2055c0551a1a12e403c80ab237e4bea055cd0d085a055c986807907620e9c155819f00aa118c68684b900f2039c8e780aa81cf343401880f1198a2eec2668cd2815710b40ab930d1916) (ReplayFast.packedGroup 6 0x1c03e4d3d9ada34f46c781e304ce00d43f391c70f820c840e58d3f02fe1a846c94ee99e2a3ba489e8f82a7a336347c0846d1f1d4f3e6c6818b1c0d4f169e28f80973300c477a8f291732391a9e6cd8d1eca11cc7c753cb805e471a9e4cd8d08d23d929e3c4031d414f167b284651f1d4f0e06b84bea7833f5c22c53bf805e01fa872c63521c91cae39587271e9d4ef617c826903c14eee36985d323714ee63568f28a76f3b2c7a48f9f007a47329dac4491afd4ece17c8f60a7631f549d7c87d1f71480e2c39202a75b232c3ea81b4a757163426153a988d23b029d3c2cd08394e962b5855d0a214e8e2c68510a74303fc20e5133803244ca9cfc469030a3e048ad8e4693370eec15f867113350c761eb81e706394e762c185b310de3fa2928c2d924a14e6e15f90b8a4930b741af924886cb0b3c1e88364a7330f0415f867124de42e2918c78d24614dbe372936ea72f1acc44e887ea72b19ac4645393857e101a9c8d0a50b754e3e1a5840683731e340dc538d87fa1dea8fdc6730cd143de3a1825121ee2e5a8f7cb6b0d9a47ea784c3c503613c161f8857299db3c2423a846f1e0931d61b08cec96030efc5804c6f86d247ba5d7c37518e92e3612f8bae90930fc463744f987b22122078c03901e10ec61e28b8c85cf0b9c27c439f876200fc335839f05111fbe03287eea4230fbc9084cb98af632e29b9c3bf26e54b1e0d392c6a71724140e188e0a713294c308c1c3142107d630881f4a4c3167c93085b6a70f0fac1f483e716354e166bd84711b054e0e50181c314894e0618b915506294dfe1e58752a6fb0f240d9514982d645229bdc39906812c061e48b00a6f329143da8a52a6ef2ac43da8ac8a69b4d3449e5375a11a2a7a61cc3c118714dce6b081b289ef04c427b4fcd8b3e166c5704f4180e643fa788c843091a0eac7e64d718c9217da6b7cd6f08ce35c2784cf0908d23c4279ccf3908d23d029afc833080d359e9ae8d669ad70efc8544d679af64d7c6c14d659ad635942338d66a6e30f240d8536f87b61d8a930d26110f54db61d18399062d4dae2cf83eb21510446088814ea6c707549b1536987d62e6a874c3cf21d12c061e68b00a30b13cc8c2536788ea3d629b2c3bf03654d769ae8f5b08d23dda9b1c1d905094d869ae8d7b26bf119c6bf535d88de11d47aa41ff878207fa8d5c66b007d13de27b91aaa6b7184430a8316a6b3184c2224b478af615e45a3535787d640329aac86f0ea54d4e7188f4d06623b7a36fc3db0dbe1d8a2b9c59f0ae512ee2c984baa2db07548b6534983aa4d229a8c0d3004d4d3e16e83fb0679461616f9184a3570b7c8d5534d838a240253ac57b0afa15e453a534b87321e029a4c1d704854d1e7b58f8508de36025b7cb6f140a070c5234b6f838e2dba38cc3fb0e324b4a52dc3bf077a0f0452d518d8e8e0b748c6534580da01bc6815343877a0f044bf53419fe21032806c3c1201a33020dec0d703794cfe1f4908d21722a2a99ecefb1dbe0a5c7a5533b90c616ea99cc59b0a4945162c88fba9a93006400781548db31b648a247fd9a921ff45cb52db81364b6a912c58f24494cde1f58ae4a66b06b417f52dda0ca067261dc3cd0faa3f442468c3b016a4b72999d2fb11954cc60b3821506851c0e33887028e6f183c30b8736827704ec55c50458c1e40d244bd045112d4cbe1b5820922e61482996c61b03f14cae039906ca6530e0439e511592d607e430d84ba8277445450640db81b604ec0db532783b6008c00d8173068d4c960fc804d03394c8e1ba81ed012e090a900c3c524014c861c0819aa4031604900531f8342293a98ec58f0a2103762ca813b01b947be0b191eea63720e43da51ed8dd649228ccc1a123da46640da4c3f87ba30fa936c12124d920b60918df284c70f0c13182f905d620b298cc71502e5105e1ea83f3082d06e61ea91e081bb03740dc488d839e22341015317962a0d2c58c531590624c467e79138a61f0f043aa46c18c8a1b02986c25107861ee23abc3c70ead4c161b587c6a5db1a5c32552a3a5464bb40a942f1a0921ee41788270a60719c41e58fd125f64c062a58754a5f709441e5874120921ee41758c44a5e31c5439c43ad87be0eb25e5c35117962e2206fc1e901bd46460f582829fe746447f952ef824205346f252e98e1a1af296fc8710df90cd61a68334a5bb19ac143520587da481281dc71f0d79037e06f828286070f148bf903b06054b6615b8fc0a5a70b9419f52cd858608241fc903098d30fac63444f989f21b0a963c74905ce0eda94bc5eb0be21a42819c6cd0afe0494819528d869a0bfa055c65d01554a2e1fa83d1058643ca943c2cf06fa4a1a7f7c36b07a20b3c7f752159fe63fa408c9214a4f30eec7e0526d824a29ca933d17f20522daa92ec3cd24b949961a88d611711497646588d3176b46ec5da52138e2a1cf220bc78d082d47862c79212872b0e5416b91e0a4a71a143448b28a4a3056c40c524785c60d0291ac7e30d320e5a5a0c3e707d62d028cec36b067d32c62c986770dc21d6a3afc3fb1961107e2c9841f0ebe19cc33b919ca4530fcc20bc363082d489e31d85f686031b1418052258dc61d6a8ccc2f705da466413751ed878647b2911c65d049547de8fb8520a4330fec38787870ef948563628fd6a4170d2c55c51f787561f1a8ddc3cd2375)))) (q (q (q (ReplayFast.packedGroup 6 0x55c32285350e41055e86286991fca450c1908b99040a0a44147874907420ea43a38b1702ae1c8431f8cef16b22fa487285a1082a30d4201818914620d6405082f524222d0a58bc74b0e8e14742298b1697331d243a38cbb0c7e1c8428e853508a632b22abc321046a32cc69a86991fca43140428bcf1a722ce4679855721c928c604f8a30890f087c62f4191843e10b4021874b0e92157c2b681d519e217dc629861f03de31b45ad819117a50a6614c8461090d2c5e68d8cee890f087c243809f061d0a6610f829918be019467144879852019460c4299843e08d41188c8d05322c5c243474f8d8a19ac3a74b1781ea2c5c5cc4b39846a10b411c874b0e92075432092af0bed2c5e07a8b170d5e32ba58bc3290d5e341a243c299043e08c411a8d35191a1a642439125179e0ca45dc44878d5e316c243830f18310a661d783a9043e08d419f82311a6a323434c874b07661d1c59c82ab162e0a6489282970d362f3214cc74b0e8e2ecc14c869b18d52c5e04f8b169673087c69a86991672080c62f469b8c821a6a59cc21f18be027c10f8231046a323414b83af07520cfc07184470e8e2ce42d28849119e1e9435784d69a6b08c469a8c8c9a7b1a8c6428641193534d610f888f0fca33820c8c191021e463a68dc63f0d3533c63a5874903aa10ac31085f699c308e46854c4d851e1a6a3f2c74b0e9207543f2842d189a18842fb86410d561a943578c779a5e12b46804c4d885a1d2c3a481d5189a17dc3118641230e1a9466a4c4d8c36187c62686290d56319a626c6ab230634ca3f2c7e519c60c946644bd18c4e18a462b4b998d5e316a3f2c6ab0d5e1eba3e5c6a519dd1ece3578d008f5f343c2568cf88ba7317c6469125178917466738ccd08d22de22c4c5ff0bfa335a299c635170a221c02a452f84d24302192c5ff08ce442a191d0a522b90a6e3438b9a85170f2c3388cb883c70f6c2c4923682bb048c0e18d0920961d6203cc3d71fea314434a40078e4e01e400380e7845a3bd2003c00708c61cac39380e71eca4e7c6c640e78e4e001c096807901ce089c77a412da7923e02073c7270e4a1cac003807927924f3407391bf03c604b46ca8d6d1abe00f417c91cd0fd220840ae835883c700c46ef8fa91dea3f6411087af1da641f48e640e79ed23b8c6be8f57044246fc7618dd5005e3f643f291cc80f31c9c392872b000e01e4073415d8806356a073c1fb08c63d947d48f8f01ce4f246c68f8100624e7c8ad91bf1c8e377c1938b99238e08cc76940e7847208fc7698f29007a47343f1869901ce456c7c08635170a028a073d1cd0fc61a647238877064e01847c08201237e0a546ef407988c613649e693c5047208fc116915b1dea3d947d48ed31e52391c01e832700c247343f186991fca08047d3829523d6377a003c727000e01e40738ef4825b08e41108d6281cf08b484093d080f3001c3938f8f0e4e001c03c8d1b27a2196c2318045088a163411f823900161cac3928fa91f023b4c79482f90c1604b43f187e90d32208489b88770642391c07385151fae13cc670817d278e0d62073c0e702ad04b60f091bd04d236f425c8fa281cf1c9c3928fa904723b4c39582f9047e13ec07385331c8e04b40c18ea081cf142c14993b91f4501e63938d1b0e4e1c940058fa900f2118c8ad8e470e56196c31c815d1b1a3b4c0c281d523a613ec09682fb1c0e116421587070a5e039c2fb412d864e0d5440e812d0d32174203cc72b0e4e118c8ad8e47064e196c17c860b02ba01e422284fb025a33c41aa412d903e207445086992775039e251850c80f300a402793cf238d002e3938d1c800f10ac231865b0c721c9c2578007237e04b400583a907421d241d9874b17a201e42fb8d3b03aa075c256828b189a31dc15a8d3504da0a6c4b4400b8e4e346c23180070016001c231863901cd04b625787271b79002e005865b0e4a18e422284ab094e14349e0400b8a5e48ba003c4af0e561c943938007001608e411f84ad025a37046d98da51b5a36fc6d482f90c1618d413481e10fc61a645c280f51b3104b600584ad047208fc39387250e56001c0968edd1d663bdc01a826703c61f9c3e081cb01ea373a096c00b095a08e411f87271e523e047d18ed30c6a09b401a87f3014703d46ef400b8e4e1c943958007095e34f46c78ef500b236f4015915f1b1e1c9c2578dbd0e4a1cac69e80071dea0164051800b06421c3c89b9143040218bc14786971f05028e0158ef500b23ea423191d31da612048e6400b9b1e1c9c2578dbd00561c9432d872b1a7a001c77a84ad094e01647d4863909f6110c096807d0f5e1ecc3df87cb20fa228441091cd1da608cc794800b05d207e4130839f039602fc0518323072e21dc7238ddf051e014a191c05919ea3ba42868777205a1c8434b8533051e38ec19382008017002c10285cd0ba61b4a005c355064a0c8c148800a825b13ec39387251f521cac703805900563e8c03e82fb00561ebc83e91cd1da634fc1198f288017173c1ac87410782100c15c80bf0186068c0058583104a04b43e981b09b1f1c9c6c647f3970a072c3e087f29a7f00cc13587bf0f9604b400580be9a7b1c9c69e872a800f12bc1168221044e3b4c7d484ad000e34f66c6818d1d41001e69e802f239a1f9c3f587c1068a001c02d807c800f00bc78a8db304ce) (ReplayFast.packedGroup 6 0x15e3148059190200c42ff8081193a194c2ff8891112a413c1a290d116b6015c27d8bd502fa01341858153021e2fd40c08c20810317fc3a48745061a187c37984fb087240e48f24067800a08bc646805900523f9403387b30052067c14790fc80cf01647f28cf10052001411b80670c7e344a033c6ab00b23f9467880810c82019a040c4ad1a5d019e678819f051e1d1c976402b861625aa014c005046e342a005c9c70e75001600580051a15002e32b81d50c2a00ac11980290e961d2467885f719c6159c1d48747075e15b4664846900160cfc033865d139e26a437c85371391019e6388ca107660ea432e8201055a34e414b898e8053001403081d516f208cc30a865719e22db4015874b0e9217dc5b38b650e961d1c03380810051019e219820280571d2c3a4842d244d0016146802b00c219341258cb3000a11bc033827b806217fc1aa832480cf11bc313806708de22541a28c25031a020a002c02b000a3322033d12d00ce3342002ccb3000a17fc23a839704f6413c448865323ca2f442308c7084f711d42ff827b068a22548f28c5e84f732cc13d8475086e114c6368b5b17a5114e02c833b00ad10de2ff847521a213ec0028cb3072e0754026810f18be016402b817d031a054c0f78c290e9615c41da85670abe10b43608d18872f11d42ff86250ca6223c34c90eb18bd09ee23a85ff006209ec312865306ab2244827843684f7187c23a85ff0e9615c43a483b50ace157c3a281d519c610b42fb86c10c46194c4488895209e0d14868827b09f60c4c379427b98e22fb402c818b00ad08d60c68c24805732cc030864d049609ec1468355000a0e5c0878c5f046a00ac2fd85fd00ce34ca015c02b08de479445a889502fa0d143f791d500da2f121aac3970a1e0d5211accb3051a114c11a818d1861114e2fd85fd174612e4699423584f60a3462f846f23ca08d444a439798be0cec6788623072e00b45ef439788de1d1c45a88b70bf61a24147869700ce34ba1aac4470c9a01848e984e509310cee0c58bde84f70184326824b00ce10cc17a869d1a1d08063a38d1681030ecc1d4867f052e0ab432e898e800b32cc100823300c20014146827b18c6301c02c863321d606143fb834506763334018808108c6174445682e906aa0b4496881f91a4e176c8f1888a86ab003c0268be308b6446a19dc23318c60614168896b05d222b213dc201000a0cec033827b0d3a319a13dc067051a016487587f7068a1a746048185115a0ba413d805719a109ee033896b04f62e7c015807c86770014100828d0c4a019c19d8c6717e231ac2fd83970ca6223c862806306a90e5e23783558236315a19dc0670c4a01640428699111e0cec6068c09225a11bc08d8bfc80cf1d2c3a280668677016404287f7068a0614041818500b202143fb834500ae11bc17a411b8e961d1c08d42f599c63324689864119e10a360308b7680cf09f486f40298d222dfa002c201046601840028b7718be00a43228d1880af11d48eb4029885a1d2c3a481d519e217dc2fc80291a1601640338c028053342c23a8cc8800b080411983af07520cf4030802919e2080c02b833b000a2de45b2828d16d9001619d800505e90cee3a48747180e30445fe8bf917a21c8428e845322520c92002c327030a001443b833b19cd00163a487470fea1fdc3e68345000a020428e80310e42336217acc6317e2315c62981850bfe479a014cc5f00c2080411980290c7e34ac5c18c1119e611bc19d81850fee08d61a280828053188c0308057040208cc1d783a9067a192c014832717fa303417a888f0d321a241cb40298c46450c34c888f0fea20842ed823300c21d2c3a28ce305ea08d414782c30cfa00a42438b7916fe1a745be40298c4601840148b79225a2df2014c5db0c46061445b802906a9121e030818508de0d542e882e912d500a6174802903f10bd65af8c0708de460c6098723181d08d63a3823516361a1468942358d12344a100c0610496195c0ea83af07520cf4030824b0c2a08043a5874919e217dc21682030cba159c2b6842d0a820ebc1d4833d0e8e26a44e489cf0df232f463883271821080e5bb8ce308d23322100c74b0e92159c3a386390e424bd42fb4061843e08c411a806108c63384101820123ea0ebc1d4833d0e92159c3a3856d0a721c8431f82f4840333840308231090e08022abcb6f141a14d656281c1149d080e03084630406456c243c42d19c208d411882390e961d240ea873b0c3e17dc32082f5991a0a663528d1285231a9468042038462018467082018322338c2358c8d0d561eba0c8cce308ce33220abc6a51a75018611c815700c20644673406182ae08e469a8699046a32d410f8c63046232440308c07218a1d1c0328635072e44dc8728fe5170a0a3c19085570a3a44ac69241918472087c118823502ae32442168d350d3232d46318061180e1d2c2b883b50ace157c0ea81911a4a18bc14b820304020ca43608d2a84033494648861b0d4234820c8c461167101863a5874700c246e41938fe50c4608046268d2482af34d434c823504621d2c3a38c8d02ae121c3148c0300c246e488e82051fca32ec65e828f1a35055e10f8231191a1f94448904f02ae188c314819117a1055e10f8231046a34d464687e51126208434c87490e8e0a642439125040a450c14783210aae)) (q (ReplayFast.packedGroup 6 0xbe43f488a30d9d0d5e0be842b085a13f49ae85fd0e4e1cb42e0848706420d5c7b085ff27963b022ffc42b02fa178400b82210ba20ba480881f886af0c840be842b085a13f49ae85fd0e4e1cb42e08487006211a47bf8f7d238e3b1411982211e1e3b9c87587f510420d5c2fdc4030a7101f60be842b085a13f49ae85fd0e4e1cb42e0848707fe01f41908357103e207483e86990bf600c42348f7f1efa43ac8e68ee704423b122fdc42d08563d547b091371dc20884760802f239901f60be85c1033a0ffc215842d09fa4d742f485fd0e4e17042438025003a005c01082d50836055417490e906b241b40768823068a01f42e8cf63115a3b8203ec03108d201f4773805f1bad16fe0ad8952886f10ac21684fd26ba10dc2df848789fa10b42158f3f08d23cda21bc42b085a13f49ae85d108d217ec7b18437044e08cc7708ec121d600bc3f8907d239a121c7b0443789fa1744234842b0bf6080c216935d1e0e17f439685ff089210da2ffc42b0f0e345c4f58f5e8bfb10ac216812c8bf713f4215842d000e4d722e8c42b085a13f49ae8007085610b427e935d0ba2121c7be45f9831a14e22e8c42d1efe13f42158f5500620d24101935d09161b1439c85d10f1a26f4808897d057e3c3c11382331dce3b1424190ea8ba31b142f085ef085a27a41aa89d50d9a26842e8867d12fa19c47bc45d1869217a4216801d170e402416e906d135e0ca477345c1885610b427e935d0b7f1ccc09645898dc61622288c5110b22053227ec42d085613f49b084871b0516262158431263913f621693b509f9145616884b489fb1624101842d1afe362430483550b7e277c4e984fd0a2a167422587650406277c2bc88d509161364215842d26c2360c5b88b75084204b400390a30f0e1e0c6c5887b10fa26e44f186b90df620ac7e883c10cbe1d5228ac9e50bde17a428a45bf8bd210b46c48d7f0b1217bc21885bf1b1614dc2d586911b0e1ae4318860908421a1446b86810df516fe215842d26c2001c6c14589885635ea243c72d025910de2168431137a277c15f853712fa16ac8088792864b16ac21b4203885610b4101848709160c940964539885a10ac7408e8908d2355228ac6910d0a361a245c42d0856122c6bd8d7f08ca3602245c42d0856122c23684731ea9122e216842b1eb211a47b54487885a10ac82f4325885e10c42df85c10ae90a36215832484f710ac740827b051a121c2338e98890f10b4744428d885a3a241468ea08907221c8e6428d851a11a4003872d0e66355474e8e9f1ce618c411c822d1ca6396401e806506522ec48e642a38546342221cc2dd07ae49fa1cbc2bd21190bd644e86b084f7251c17a8397087209ec24189d5035610b401280170856124c04e88f7029e048c700448389ca251a13dc27b128d116e1668e2088a70b440f38286887310ac218906305220d5221bc42d0862122a1cbc2f50b063edc4a3842b10fa1f547e8848d25fe02d433584e5097d0d562c686d4867710b4215865d0142125a192ccc9198e400a186c1191a1109ee271827a85eb0bd44a3430b87d6102217ac4d9085610b432e849084f7161c13d42a3a0524bfa148c6c5023230ca146c42b1d0109ee217842b0dde12f43358235816a08be62e92fe843b3c9c2918e26842336d476382671e2d00ee01d860d112e10ea100cced1ac9067e378924883270f2c338857b0ea9055e3568f9681071ddc348408189064532031c361212501862e1879280af41342da402d8e961d1c1518d0c805711bc671402999c6342c23587ae800b00141108029005a339c10d8c8500561f2a016c1d5000a015c30d8649043608840168c91192e1d2c3a3869d0d22326a016c1d5000a015c30d86490e961d1c01686ab0d4a1a4469740578e961d242168d7080530184014800504422de410d8b670e961d1c352884716fd00a6014802d800a0884685402b8e961d1c4234029800a086c3a587490c4e11bc014842b0c42436c015912d005a015c3528c7680af325c2568c88805b1abc3518c9a805700ac002802919e2191c109821108de189c44790c51896147444a8345005a020c0be8177021e0cea016cc0300c63462015c00500521d2c3a486210856436c10e821b18fa1a9465d402988de09ec0148cd70c3e001410d8c810e921d1c3558cd10d4a335468b8be0805311bc3138005043a00a48c18895068a020c11a8ca8805300a42378031110100a62fe846f22c1001662f828d000a00a40168699111e00ac23780570052442c033c5fd1a29015e3978d1c805700b434c888f0fe2413c0148005045e00ac033805719e100ae015806780ce32342c491e508ea1a9417a40678e921d14186861f0de613ec3978cdb0bfe11d4868402b805632343978066805712b4015808108fe3212040c02b08fe1aac675402b87660e842af856d23a612bc28a82890055015e02b86af1a79015e6448cdf0c820a42016c05900520014117802d08ea11bc02b406782ae046c67a4057991a3f9417a402d80520014033802d0e5e336c0188080805b00a4033820106160164002822f0052019c02b8895068a223c8628fe5224a18a48a18321033e0a3c66a8bbd064a44745fc806d06aa330c872851d032601fc0168bd686ab1d2c3a3869a864b33543a587471a363362185c02900ce080444a834500624c2a100c58923c9) (ReplayFast.packedGroup 6 0xa36041895a843f0fec63a421d906e218c102c4df0b71080e01b833b128d072e84e85b282ef0b1482040e7a07a19f2041c07d0cba020a052c9cd04f6244a051c5a70a6d020e01b8947085a10ac271849080fb00dc4a34065843a3c3a02ac36520d900de245842b00fa00dc101822d01063b84032824100aa08e41ac842d01464f14215872d0e4e3d847b182f9010a0ca48598352814710ac03e848b006e080c041824100aa08fc21b84031d01020e215848b006e01f4101824100aa08e41ac822d085a119401e8eeb00ca4f14003872d1f1a07347c540559e6e11947a2403780aa01f401b82391da6122c07380a500aa01f4041842b1eca3e8c0bb80a281cf015403e80e7006d029602a807d006e08fc794405580fa00dc120822d047208fc245842b0e5a1c9c02a8f071df63adc76c8f251e4e00f403281cc80ab00dc393872d00fa09041168239047e020c245842b014a18d4032821f040a1fc483e80551d823cdc7b086072779015603e8037047e08b412087270916020c11c872d014a18d40e58065040a1fc483e842b043e015407a8dc880ab09a402a42058bde17a47f28205051e0a34042869526790a362f785e90d2a3e9210fcf5d1d963e847a48f9f007a073624180848397122c041807d006e08e411682410e5a1c9c052863508562e143f8907d03964edc7ae41cb8916020c03e8037047208b4120872d0e4e029431a8b850fe241f421584cf0396181c13481e102ee4ecc79b41cb8916020c03e8037047208b412085e90e5a1c9c0528635170a1fd443885ef1d723b3c76883291d9a1ae437e87650d2105de1348532814b10842158ee11dbe3ac47778ef11de60734306803d0a5e0be435c86310fc61fa43cb88a30cda1b3a01bc42b0106122c03e803708ce3d743558486806f02942458ddb006e133c7cc403781063e5c0528ddb08563d6c245807d0bde17a434a828f01f63a646db8177090e00dc1358eed0c6a1fca0bbc229044a087c7a38f1f1d920d5c02a87e7101a100c16040a581ea01f2041c4b309fa10bc25884310cd612d403e828d0a2215d424585ef0bd2009400e809b014a3e6404186911f3616ac0b98e410a46254a052c07d01fe03d404d84fd085e12c4218866b096a0a342888575091617bc2f48025003a10ac11c822d048214e40e580a51b72369c6d7884101061a449978dbb0b5605dc194851f1359072e2f785e9004a007477d8ed91e4621040418691265e3c9c2d58177065208744d640a5814a10ac0e58eb10c6a1f220e5c03504ce072c3e287eb218201542e687f31dc114e66e98dd11bba365c6e48dcd108247cc147923489fb0a34245807d085603d407f84fd047208b42678dd31ba2365c6e48dcd23e6019462144fd89fa122a28fcdbb0a46366a288c5ef0bc21d141d083b3000a342c33e823f05050a36245807d0856193424384b10916119c14685ef0bd210ac3528f5f0d221dcc7b244fd899e376a25ac07d085a10ac67d823f007d122e03e842d08563d542458ee7044a087c1168f0f1d8a3ddc01e84711ed612d43f387c101ea03ec6eb8db104ce072a25ac42d08563d54306803d23b614bc27e8db0891710b42158f5509163b1401e807d096a3dac2388f77047e09047878f3f1d12100c7c080070e5a3dfc7be832905f24734845835289fb12cc7bc44b5885a10ac7aa848b1d8a183403e84b51eee08fc1208f0f1e7e03d407d8e891bae36c4201829504ce46f45ae82c0896b10b403e84b501fe3c3a25ac42d09163b1403e80f501f6375c6d89125110e476a245c42d08563d5403e823904623ddc78784710c523dac07a80fb1b6246dc6eb4487840603fc78f84671e0d10de78b84651e0d0d66216842b20410d5e76482691f2d080e1018f5908ce3e12101c46b08ca3d6a03ec42b085a13f49ae85c1090e17f4396872700fa1d94101822106ae0d6417c8f7d08d23d821acc4fd085a10ac9d48ec486af10ac21684fd26ba170424385fd0e5a1c9c03e87650406089c1ab87830f0e0d642fd89c086b310ac21684fd26ba170424385fd0e5a1c9c03e87650406089c1ab83250f0e10dc24584d90af60d6446188630b7616cc201859b13710d6621b842b085a13f49ae85c1090e17f4396872700fa1d94101822706ae122c3c382210a72100c4cc8193181625cc80384b309690d5e27e842d08560d5678384691e1d080e27e842d08560d547bf8f7d1dce1ae487583290c66080a1aac4691ec63d8477086310d7243ac1948203a5be1fd203ec42b085a13f49ae85fd0e4e1cb42e08487040601f41ab803108d23dfc7be86090d720d64773822106aa3b121acc42d1efa1ae4875832911061fc43fa8dff114220841ac82e90d9e0d4c3a683ff0f250d660128017085610c41ac4357885610b427e935d0e4e1cb42438025003a3d547b18f6106ae3b041108ee11116147429181731c6d0d66288815286af10ac21684fd26ba1c9c7b1872d1ec21ae42438203005e0d568e682f90bfe1fa43a688210f260ffc2fc835880fb10ac21684fd26ba17f4396835502fa10ac21684fd26ba17f4393872d0b82121c21b820300fa1e4c3a683570a3e00c42348f7f1efa1ae42ff8ec504423b9c02c915f21d5147e215842d09fa4d7424584d91eaa3d8c7b086b90bfe3b0411085d11dc20bec194888b1356166c28f857922c917fe01791cd0c16))) (q (q (ReplayFast.packedGroup 6 0xac1d483a1082a159c2af87470f26139c2e1429985f23452114c60f0cf9088e32b915080c303fc16a806080cf19c455d402b8056187c685402b8446019c015411b88622a22033c11b053100ae11184130056136435587af032100ae111802b0826187c68e872f0e52019c1148625111e1a6415b80f50ba508a615b8634805708a45bb86bf00560c3c6184223991a3474209869b0c4e088c1a2862904762dda314c46f08ea338c664811b1a261a742568d0e868b18a43298895068a1bbc187823b16c11bbe02c93be8447088c62f469b800a3102313c72f00cd104e68e8627082518fe98688328827104c6464635800a091a312d1e50ca6189463844138ace157c3a2874708260182313c61f1a161abc67c461f8e66347230ec61d20ed186e00b83f904ae0b747fb8c3703520e7c63f8027268a472a2fdc3ab073a0c522dfc4911511162600b80c926a1150600b80cf216910d600b861b17c101fe018843500fd14660099120892328fc0e28a80886328fc0e189fc8857148c74442038dca4b5200bc203002d0e0e988887a867719347d84323a5562342185c09b25ed0a3646188631f7108163d6926110fa3f4435087548107095c16382b080ab0eec1a88408806f167c012c4e10043072c5cb4017806e0a3401080171281008602a8947004216240128519010621ec7e791390615020e0418204804300842a0430b804a16244ee88ff10fa1f5443d8fcf092200841c1891e81070084313407d8d0a498202ac017010618d44ad402189ca10c200ec3bf0615005e041895b004a005c041895b0b3a007200bc61f002e020c191843700aa01f200ec01d0dde0cea00ec08312b617ec30f801705a6007401084d909c203b42df433b8106256c215863f06761a6a215c42b0c3d1bbe43d8fcf0ddd1bee3c692448ddf259c5cb892c8cbf0dfc8d2461f8836241430f8491002d18fe00b808312b615dc2bd857d1f76124448e45fba07a005a2f7c3f30df517a61ad908e8bc3167c5cb429b87e20a6a02ac01707a2406400b85e9003a015221bc3f5058a40c21abc3d1203109ee06a8282814b04640d8401788360294041895b2716005c26c808312b60d5c21b81b90afa17bc2f0867d04f6260432f937d016a18fa21bc41b0106256c21b8025123d10de041895b08360d5c484801709b2167c14581b912390d5e041895b004a020c4ad841b0c4e005c26c859d086e1ddc1ab89170b261e342fd86d1133d10de041895b0836189c00b84d9014a16d443e87d511b610dc37785930f1a1b4447447778106256c20d8627002e13642ce85b510fa1f5443d8fcf0706242448f828b172e411c48e890b121e1d761668416870734a41c183c924562612391c3c91a51131e3c684c68df70d6c8e446ef876245fc47846d585920c92267c373059243a221bc8e5051623ea217c3f121ed02961bd82d5085e10dc1fa8325067600dc0524437885e005c26c808312b6009419d8037139a273c4bb859d131e19c4444442f8f1a47f2216c3f70ef5005e10180170857020c03ec95b08364e2a00bc08312b6137c217807d08c60c8c2f0842d003a005c21580211cfe3a1c74a84371d8e07e416a809f06de43a40768108886f2dec01e88450f6e133c6e180ef25f2354a217c42f085612f421b84be8d9f1e843aa40a5861e0292360c57f09da04948f7469b8b7200dc187468190c6428a297c3cf0a5d197e3ea864b90fa3eda323c3ef173519160fc824c886310bc2158430886f17bc2f084368c7f10bc21593aa8c470b4c311463987d2102a311c3d1243917369cb85ba8b7f0c3c9c5809d0211150630f89048a33167c4b343238bde17a41918690886f164c33e44318b2a1732192c3d308290c8e041895b004b080c01283250c6218d4470893b126a25041a683bb064617ca012c2030bde17a4012801d07f61c3c21882b30ef605cc34a836b258110c62ce8783064a080c3188635085e10ac4b089350c46137c14583c719722414493866b01aa427a192c203004a007419282030c6218d421b83db07b21464012801d02e210c42df85408a3323ec13d88da886f080c31886350a321e0c21b8025003a0c961b084fd064a05ca2dfc783040618c431a84368a33080c28c836111c20074101802502e210c42df801d040600940b886310c6a385a28cc6310406009400e851907f605c421888e10c6a007401281710a8316fc70b4431885a10c42d5870d0a8118d647081c7128116fe2df893a8a33080c012801d056605cc27e86310c6a42f45b785188c6b10dc0de938a886f137c2ce89610af616e444287a911c224ec21b89408c631e1c3b0451984062384482827b0c46258428c8d11105a2532317c6891165189e2be8579122d188e3c1861f84f62582304c783075914660128017085610c42c786e30a31181e22484d08bff21442d945fda14a10222fdc1c30b6a412c1d8451990ea053428c45f9a2fe219428344b5896a3ce46ba45d18d9a37c22e6c0d7097917060e08bca8a73094415d8b9c837f0f840df452f86b6466a241c3cf0905147e2ca92988a230f6c18c44fd85ba0fec3ae44b59ade11bc23a8f34896311a46ab4491885e10ac33d80d92085122e1e09274890f0f1c8058b6a89070b741ad8318886f0f04667442186ee305a1b2d04b0b750d661f8926086af276413d891686a73a7473982f91ca5) (ReplayFast.packedGroup 6 0x3aec6fe82fd12610a565e4841d0be2178c33e872d01360054011814d1c0607540c488e705ee0bec76a422991fe0f3c1be85f103ae07640ea8bc9083a23dc396822901de399c73a8e551cb63aac1558dc505f20a544c348ff83ae07541be824291ef17c411481d51b4239d420e8e550fd61cb44b682f91d5523c62f885e30cf923a64f3867112f5225e0ec81db07a24d8c8d583b6910f19ec1ef936291034d344ab481986960b6440c487190e2239a43ac875038e070c4884875923207044dd4871825623620bcc1791ae606246a0417982f2061c6fd4839831a06047184751a3f2054a2e8c0d90505054e44b8845002a008c47b8751132e23b40a985850b8e270c94b86850ba23f1c0a68911024223fa2e8c9bf0be2178c4b8867d0ce23aa20a9c8ed137e265c2f18015004617d437981530ba226d23a8c87110ea23c447b8897108a17c42f18fc70cfa1d4447488e28ea3162c2e383c1057e19c475688391d561d4439788c51cea1ea41a881ff11f920e633881d51caa0f0417c883890eb21c42c588f1078223dc7e3896d0b8e0afc443487191e223dc44b88450bc6005401185f5029a22043798871121221d44ce490992120494485c121122924266f886cd129122060118897002a053447f88971102237247fc5850b8e4a5c47b8df31bde242447f8dec921323dc0ea8de30b0a225c0eb87330e5a1c9c6f38fd71be2203448282f906862652482c01b004605ca47fc6a309ce37a2478c8f7112e211400a802311f2268c478814d1236048447f85850b8e27b494b86851bdd23fe47b884510ea275a478c8451f8e25fc2c585c7057e23c247bc8f711fe2414474c9310b16171c1a883bb10733f1c49182bf11d2223c41c490591fe162c42285f10bc626fc7e389710cfa19c42e389c3252e1a147ce48ff91ee24040e0893c91f726fc0e0891a91ef225c46e45d1824a1742443c9971f822692438c89710e223ba3bcc5f10bd61df4443877891e3268c93c89ec91d3223c915896291cb161c92548779cae39ec17b887691c31f547e891bb1fe63942449c34b1125236e34386711e5d235e0eb81db223123564ae86711245225e44b84e721f224f245ac79123f9225e44b88b4916f0e0495248b5908a257244bc8450be2178c3a083c1126222b41c0809b112e45b416882cb0cba248c33e8929128619c412883e9000e22d449b834b1336432465b82f1106522d63388929070217c42f581d703b620b48ce894f07f6258c3498687194e34b49998f50915b0adc450c381112f026c9a448958b0a171a449cc3b22c522467e887d5078e46ec7f98ebe866b1be419a488f87d6258a181c2d90605222e1b58bfe910f0ff434a488396d63fc402a488192020484498487785f230ca43ac845120224c4933895c90e3211447388f924ce2362432c123024a2432423c2cf050521163c5929e905b05ac28d48238f164932410c6e31fad207e1e281c124c920762d592e8901b20341a6834b11d92036473834f132d1fde00a802303b6075418b83150dd6053a3fac67113451fce4b688e30242241a3f8c0a119c91fbe33888f88fd709ac72a82671ccd09ae136826b1c9d1f9e2648d50866b0b6419a47e5812e07a412146f18de246b23f1c63b22cd1206158848105551f3616e92908f971d042bf88268f93112426b425f84be47ea3e2c2b921911f062cd86348dab0df436a47b78e3a1c5c0c847b3878249bc205443584ae0aac809843505051ec62d4878907ee1df23d7c66b0f351eb63ea8fd124291e8608c87d51a111dde0e083bb0b064992389c66b24611c2e3ea8fd11a123ff43a946ef87d615ca2fcc581025617e2373c27904fe0eda36fd1cd0d721f8c45387008db316a434b409986560c9c76d408f9c560ca470f40598132023c0134031806211cc02c8ce88bcf02b40238016842f17941b082dd0bce176c10b46cf8e1e1ec234ec07120f11a6e3308641032114ae1f585a3242e14aa329c70f213118d62bc85b68c5313b42cd85268803058c0b38588802f005c2004627802e1b7a312c01717dd187e00b92dc8c3b005c6174601802e1b6220fc017083d17de00b90d88ba7005c5e04571802e1b9a2b6c01717b5159e00b8c148abf005c652432d802e0cb2240c01717c1081e00b8206842f005c10b4413802e1c4a1d7c01720c90ea600b9066818f005c0634345802e4182112c01721d9088e00b90da8323005c2fb4027802e009a030c5ab0e1a1de202dc06b22e100be2bd859f0d9d00b6276802b8afe47ba014c1910052018402d802b000a15c42b3855f0ada31046598601005a338c885889120fa42dc5ef91551a2a088c8e681e1005e00d45bb870b044a12e464682691a1d0646014806100b6332435f800518821804671910b1122413c5bd402d8d7e0182014c06100b6064402d80610d7e1934014869d0d56344c0168c8c83231afc0c8406180b61934015800500c2092214cc34b22b9018602d864d005600141228d1d0ace157c3a2874700c1016e6858345047e016a111c2991965016e6858d1d068a00ac02d822704461cb45c0422396ca00145b18b690e961d241d083a9075e1b1417c831704461c9c5c14223802e1bd4194833f132a088a02dc0051882342c68e802b08261cb40178cb31a2a338c61891cd00b6063424044139a16196c3a4863b0e9618721a2c7451a3a)) (q (ReplayFast.packedGroup 6 0xf5c1a981c104520efc12384110f0a0992208c2b304c9091e15b80308453240400d833d062a0ffc0a987f707320f5c1a981c124060ffc0a987850452223c1234353862a237219ec3ff06ee054a198d0c3120109967e089ec848f07541238264862b24041df83ff062a054c1bc888f12c62574198900e862b006c2d387850e1a1de214ac3d705290a5e1288689117620ea00dd281003507862d4927a829f0d745fd401b87fe054c0f08349052e1fdc1eb801b062a278447c897f0b4623ec1a789b1029e1bd41f580310ed60adc85d431580360ffc0a981e106920a5c3fb83d7073224040ea82292186091a114c1d703b20adc11492970559091e2c1935703fe1b1441987a10635006e1ff815303c20d2414b87f70732075c00d802303b623f41a7824713650a5e14b896284cb160c9cc826505290a5e48081e112ba0d241ff8153077e0fac18a82970662232a18ac90103c20c544ae43318b0607543ea8fd10ea64bfc362866b063604640da80b5065f139c472431586920ffc0a981d703b607544a785a3062a0cfc46b936d12521b1490d8b96862b0d2400d802302f60bf604d819a852f1bd43b585a3129d0a560ed81d504d70c5c148831483c3257448081e107fe054c1bc83bf12c60fac1358923115a402c41d426b8b060efc0ec81db03aa0f5c18b83150d8a04643a9848b11860adc3d3921f050509961eb898283c30ffc0a985eb03ae006c01185f503b6078439083610fee0e64123c1730679078648090c307fe054c0a78901077e253c4478963081220c47e787b5126d053e0eb8361120a0d0a078ccfd081900ee2bd8fb88073443c2c29206806322841a9809903ae005401181d5029e05340a9829701e2395c72e8e6f1be61fcc198803904ce09a427d8da31d5a12cc25c8e971d0a1834018803b0876356c73d883d048203bc34c8ea7224a371a078c353029e075c0ea826501e207845e4824706d6027c14a41e183c209aa078c09906a6054c14b80f11cd50996396872f179103c61a9809902a60a5c0118015029a379419884fb0fe630740ea8e4f183e306c61083d50c160bf4078890d0fd2228c2e786d30e9a23c435d83e31cce1fac80a8265091a0f943ed429790ea23640e288f4852b02640a983d50aae0afc438426b81320a540a98023002a053400d81d50e661cb42ab81711bce444c7288e7905fa239a0f0c09902a6008c00a814d0be217ac0eb81d506420dac5e4872d0e4e235c1a186f304521a4c48285571bca39a428e8e5f1c9e39ac73680390c561b7a0a7c35306ee2f249a4865d04d617c42f187f707b619f41dc839905d2075c00a802303aa1fd439687270636423c0a7841109f60a5c77f8efd080e31e475a8ed718f63c0430588310d721b4c452879f03c223dc132832e852f17c42f1867d01320a5c79047f58be2178c3fb83db0cfa0e6404c81d70036008c7818f31052e340c98c908e852f0a5c47b834f0fdd09ae2f885e30fee0f6c33e83b9073202642f581d703b208a415582ad01de1a4410f826b0aae100c3c285a90e561df2135c09903aa1fd43c288710fd609ac6d04871852e236c4bd47f5813207546d18e7b0fd60a5a1a9c3530a1f0f640de435386a602640a9895686a7143c94e887107aa1fd41a988dc84d709ac470435386a217c42f181d703aa19f41a98bc9048e0dac04f88db0fd6220c0ea80d711c336741348d9e91b725bc4ba915d09c24e421a9c1d506a61ccc75047f5a53a21c44b688f10fea220e15f8e6690e302640a988dd038e255a432c883071a40ca406c2d920651bce0eb81db07f64672287c0230a1e1b8c951450f8bc617d4379880d17921cb4432850f0a3d21962f885e30cfa4d2404c81d703b206f49e1839901ea0aac1148f28901b02640a9834906d61cbc06b85e30bea1bcc362914702323a844ab81c711f2239c475857b24c51c4e15c84048ac30efc6b08d3088230f9c49b43d587760ef44b643a18e860944343862c86630cc443888ee86632194485899c837f165c0df4295901a0a5214bc97111c60d3c4b74295932a269c1a888ea845308a44b482bf131508a615d82bd12e102660ed81d504520e6414b8373062e3fe414a408f874202640478e2481330cc404c8ed687433c0404c8e2a852f0e8414b822907ea248c49482bb0ea20df44ab8bc90af6193432e894309c219c47e943a1845225741fa892912460a5c49883f30046006c37d817111ba0aec1f98937069a075c1be8ed71792389477f83310e4a3c0214bc3a112ba10441ea857b0e8208a41fa83f307ee0f940eb81d5124624c44b1893712520f2c2cf82d904a20a5c45c87550d161db4465930d189209a465142979f9e20943b68ca3052e31ca208c3a104520fd41fb85f10bd6178c878867d1246258c49482bb11b50f563a8895687431b143c682290732321a114c37d04520e8420a429586de2f22114c1d903b608a41ea83b70ac21c4c01f422986fa1044114841507720f3c1e988ff12fe25b45e4841d120e075c0ed81d50f221e1c393897b13060cfc4b783ef11c2026c14a48e18b3e160c47088cb10fa24263b6869f0b7123fe114867112b923de33889b08823172c20890f2845300fc80a82290b9610462089348852b241c4bd81c311c508a601f9015079e0f4c114837d083a17c42f180150046075414a8bc9013619f4396814d1ea6) (q (ReplayFast.packedGroup 6 0x53627380dd0299221e443858709ce497c4b2488789c6251426e8886911f15fc3388c391195221e2d28425084e20f2441c7a900392206211842916d61b3486646db8db6477243ac2bd1f8121c61df8351220a2e2242bd3111171138e27485c90f16257c42b89650e86138c21484270fee166489c88cb10e2240c0d08583104d21c6271885712ca44e44658fd10fee159427485c90f16257c7e380d7124a42b43388871261d15860e085608c3f0b741af8b94846b10f430f86c517ca4e943358235215921c62bf894a90d31b6c434852690af13a481744e389c643e449f483da2721a1442b40ab813e02aa416c58b0b851fde2c390688fd704640ce479f89b217223b1c3db0dca32523a8c79f1485144616e85108db7109c21488268d370fe495f41af877604840e08d61035d189e1e68cb88c3f16346198fe90232230c67b917a8c3b2dac01588c30a9a218c31a461b87822edc66045f180e23f8a2f5d36d1a051256161852083eb195c0f38fc303ea125412d86db0321179e1de939286cb0d943ef45e3877a4daa216c83710c620c47e783eb0b3e15ec484876285eb0bd446043b78f0e10b20f2ccc503c9005600a83b6886f005421b45d3802a179a02cc01500b1100600a84008b13005434d4217802a085a2b8c0150c35150600a85408abf00542c44017802a005a20fc0150c4d104e00a861e875f005430e43a9802a107a1a2c0150bd50cf600a85d2865b00542b8430b802a157a14ac0150659099600a8412848f00541d741db802a0ea2063c015018d075600a8344832300540c84027802a009a0a6c5870b8615943b480d7006349dc19740238c9a0c2a00dc3f11fb5005600d8015207a008c018893c813313940854023803640f404c40158036076c00a8247003600c4130814d1cc5005600a801b00450056488824704ca006c2f885e303aa26fc19e89bf1222006c130814d052a005219ec9710cfa19c43f5822e84cb006c450424780360994450824684cb006c0edc1db0131006e16a801b1279054e33887ee80370cf4132815300360adc4ae8957078215ec3fb875090430f84208428d851a064a3fbc7f712ba0b1c2ce84df0516248a3a8ccfd08150cf60a982650f060cf4165892884cb1d444108265253a2202132c8810ea240f413288d512ba0b2c15b89290d12255c3f7c4df0af63f523a8c8dd038e255c0a9875100374a6c00d4751a53a091a0a9c2b712c620b449e83eb02a640f443888e30ea220f4464929d0fdd21c649e887102a6071c41e87518a1e1d42438c9630d0a4a5c74d4153905a24f40a9918110e2258a0a9c153003521c648082b7199520b649e882d12020efc410896311024b62416c821105a20f681e8963252e1a1494e85f10bc619f43c988e91f5920b64b183eb207a0adc464929d11a920860a98751256e006a3fbc3e912511fd62bd924316d50a561bb82948fe722fc46288130f524ab23b1c57b0f6518060c28d54876f18042c883a91fad0cde2c987628087092c0218244821b0ce419b83b680bb043402e800c8fd31c2417283408fb71ce4003873e8f6f0f2c15f93410ea91e8616892688f3f29445b58a4a8ef34ec48bf476b877e429a390c5ab0e1a1e0c1fe877c8de702740cd46998b561a622f5c3610bd51b9e00286e68dab070c3ac46d387ea1b52367c34d24a11a660b5903a8ba30aec2e8462d86da20b2315c58f104118360e08d308bd30fcc2f444fd86c213f20cfc3db033d0ece1d283b287871e1436742f18cea2efa136c3c305e1098e136826283fb0f248cc41cf839e07f21cac38d072917f615d92fa8bef0aec98145f58e8618b21a2c2cb068917ae1fc85f6870b0e148e845d1879631122afc3610abd173e1f88fdc83eb183c0fa456786f247b2245c36d24250ece1d98566886f16ac84d825f0f6d10463c191e086630fdc3c382b2862b17f42db41d985c6058c88141d787be19ec920414d829a0c540eb81d903aa0adc13d8881056e0cc41eb8750829b0c540a681d7856e076a0a6c315029a0adc245414d83ae0c5415b841100460adc19883d712620af415b833107ae07540ec827b003624044c9899106a605344c444118cd60c5420885cf086e26fa2e7c2b700451046335831503b2075415b828307be0f741eb89bf1222265c2c192ff11861e9c5c488ad11d9075e18a81d903aa0adc20881d704f6244444380d9137e0a0c61d858307ae21f47dc87511375122e0ea843b81b20a1a21bc0b501c208bc48841d783ae0c520edc3d10661075e0eb843703b61d1c94b4411862a07640ea82b704f6240415b888703aa076413d801b12ba255c61d8583275d0f561fe83b686a70efc449427b87ba09ea132d34304ca4acc1ea4315856e026418a433d851e17c42f586950d123aba198c1d903aa174218ac03112e109961de83bf120d008e01188870061008e114893c802b24444cb801500464bbc4764247866224f2114c78d0ec1076e1fa82c5112d054e0f18750829b240449880150046054c0be8351024205341b58de682a7075c0a981db105a23720edc36d11b9054e0eb81db02a61c3c1fd932706da0cfa0a9c963126224044478fcd00360ffc0ea82291066054c1b68793112108a692e876d0afa0efc204840b237621f435385b882a720cc41b87d510c60ec43ac88f280370cf418a801b12020ffc0a987f70732) (ReplayFast.packedGroup 6 0x15f42bc8a6c896315f42bc8a4a88eb14ec29b816921110c0e181847508ce12c223ace8b08ea3542181ce7d1d0611bc6a742c386960c0a066c2c3019a009a1eac74704ae0f52479c6bf1dd523c6420824891df0eec342835118d123b68a486bf0c5923ae1e084c787ce131a474c55b23650d1e16e83468cf319e433a819085870b0c013465987d60152183c005060d195632a865903211876092861c91cf4bcc17848e388824e8a161c2251d79032e06588d8811b0dd416181e7011a4b3a14cc3bb053123660b488d891c30d2c51748df8f263a82263c59d08330d3c18a427d86e2106437284c70df609f49b648dd89c2428a46dc16924b11336277858d099923660b2802688ab115424948d782ca04bc0cb4059804e016495d48bb91761782406c34d101923562cf85e109c222ee84e90a2915f1a1469b48ad84120da496948a585e20642451c295271922861de90a6913f0b8c01347af8f5e1aca382c70506790cae279832a912f1a24884489186c246d2446c3f92569220e43e88852376220a2efc5df22e9221e3358c648a131b1428440db87ba036a440c83b10db443444f479da03e2daa2ecc79d0bb121a63ea8f1090bb3f3c414484d8b4a31a2414d13915c101767e08ae08013002402e4827801222320e7c009039d0036004800c8bb300242ec479780121e5a3cec0090f391e66004879890370fa454c47cf879e483a3abc57f0d9a1d5a3cfc3cb1785140e21985028f1f160c5c4426d9fa21d04987826d218d1d661e083e9080a20cc3a093990ce209444cd826d8a9609b20a9c3cb02a51bf61f38ab68dcf0fdc3c3878e886b0b7442142e5a0260a0c21a82e50dcd17be2f78f410bd117fe41d8ff10bcd175e906883a8bab0d44241c3eb0efd10fe3c39244885b1b344cd432587e60d8c192426b87ae079c16e826a88530fac15e8fbf172d109e1f59398884b0ef48bb4423857a0fa485443b7879a189c9b586a126d10e2626f868526d10cd633883cb09be32e2195c13721dd0b160ee913482bf10b40ff4057858a46a2015c43f25cd002601583b7066a15f40d08429084e00244a8842312be1d043cf40098056015c49f8483076e0cd42be85d7001210a42ea84250b361d641c4887b10fa219c3ea852726723ed419586fd02bd108e1db802b066a15f42118fb90056015c49f833510fa1f543e78fb48847120c4b28783084513d627a819088470edc4a585ff12660f6c19a84230c5f167431a442380ae24fc2418965215624e41f383b70bfe24cc01583bf066a15f4211842910fa22143ea885f0f523ed4281840902321b141a4831907460aca02bc62f07fe0edc198805712a118be24189648b6b1bac86b4483866a00ac2be83b70852109c97593ae876f0edc0158335038607142be81a10852109c49f896511be0dfc3a1859f25d620a446588c3172e24ac1fa901b1726249441d895e876f00ac19a81c3038a24fc46f83f70f0e2e4c92284df12be0adc16682d3125618bc49241e18dd6120a02bc33509be24fc40d802b066a15f402b85b50dea21ec1db905303c1015e01583350afa10a421280572671206e2ce83348e230b9497e45ff866a00ac8bf812b0fae21842ff47078e221c1c0c847cf823218aa3dbc2cb25ed13d627a8c008f630f745d4478989ca470a3bfd3150bcd1b6e21e84e5274a12f230dc6710f6d17161a5861a89ab04f427b84d50a8205a404381948b13136c2dc413f84a2006a015c90300560cd42c486db0a3e04fc4a585c511be04f4499413f827e237a36dc41b0efe1d0c2bd859f0852109c36d477f838e24fa2ffc423085215e428245898f12240a0f0c67f0efd00ae481802b0b1225944af81e112b215ec4a885ff073206f22ffc59d0e1a16ac3c0867f09be17fc3bf479f8b3a465a2c4c5890f06259230bc119098916264b2895112f24a9c2c484b9206d162636b86170846109403085891ea91dfe212842709be1342015c02b12051bf63e788af0df90e2e0b181670a8100ae1c585950ed2035c7f690370a3e04644af8429129600ac49945c58afe22021c5c8df0efe240a1c4c429084e16dc2e2887b07160e24415477f866a166c20d893f0efe1e2694e895e8eff071c21484270e8215ec36dcc2d232d17162148427062a0e441c991968a23137c2dd44e38af616da23dc3610a210cd64ac81e18b8a078436d889712ca1dfc27187b083c3225c0f0842308521d0c2e285a30f1206842c0833510ba11ec28285030df2046409586c51272120c49947899206106c44b46db912e1e443cf44e38cfe1bd427143358852109c3a185a3105507860f08887066a271444a89b683c30cd40f089650b524822271c429084a109c2d084d110da149223dc429084a1b6a0f0c33513b61e240f04335912e171423d84e30f2210a4212894b120621e41e981bb126648cc46f893902b60fbc19a881b0a4d17162e2895089c717142d1895088f7171444b847b0b32168c90489d088f711ec44b837f12961e443a184e3037206842148427128a257c3ed85830d8a224223dc897129606843a185c509c6108c2148425084e1e440dc91ff0b92166426c8951128a237c4af858310d2209c0ad884d127211ec1b381851e9d21a63a185a310d1225e443893e9127128c0c845c58b4e221c49f85870b8921a6214842510d12246415912e8a27091c01384430a25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aac1fd8add15360fa494e8a4f141a0afc655877b080e0d243c1870f212e1cd404d8cb10aaa19fc8a78ad70b4215942c084ed0256226c07191091006201c400826f10be20bc44c80b5097a136427280f71f62135c567846f1ad912f62c984bd0a1213044b5822311e1226e1a4825107d2164c15f897f1006226c14e81fb067e0d0c1cd840120a2040c33584d90d6525fe09584ed0b021f54824885f240202d4282850708660be4261866b22691dee55583fb15ba2a6c12883e9253a293c50682bf106220cc400885f0d120a740fd870f06da1cd419f8ad707361604276812b2596325239ac78319621044371922507360e648508673052a06443bd86370e69238e25f84c108861294013475ba5b612cc38845bd84ca053a17dc71108020bea162d36f0dca19ac16283168a13164c33985bd0eb610cc28448a381360652376d0d708e9179637688e28753137435a425f87fa1e0c65885e507520e6c451833d04be0642451c7830dae42822f2c5e50d1e228a4bec133048e157c75e441f8cee107a4bdc251126641bc89a4979869e1f922fac5f5157125de2128ae489032e4412c833285c30eac170848084df094415c8803100a1f548248835036a09bc17b87c4927b0f041a5826d26bd0bee16582fa811b0dd4046492d87ba036c06a81b70e2204bc172408d811a04c449e47e587d64c6a35bd03707170db41c5427384e61adc0ee916a8beb0fac54d8a8915560af434383bd04a20d2c2fa88310fc90e2e1c5819a8f331a1c15e8f3283d7196c0f5824c84ab1e0c12a449586f20b4404d892c86d30b1c1048c6f092a0da43cc492d83ea2e82456c087004d07c61b6870f2662026c165932f041231bc12188ad0d3603a40f880268fcb179c20382bd15d51e6607580e90fca009a39bc09d1fcd0bf60b582fc811b0b1c12b808c8e23026c16581008d97021c96b44098f3244c2199c1310282009a046c08d12590bee1b491f684ab1554387909706da158c2ac868f0d1a1c440c886e10e6e1d6a0e7c3cd0e820b6408e86c905f61b2c3dc833304aa073a0e9cc2b081107460e881d3104925d608c921e926f094415c92e48e9f44e45084605857a0aec50b436f83ce0dbc66e86050e9e4db2389c1751c591c2e1fc820906d6099496945f98d9a17e22fdc3cd0e150a460f3900712220a442fd435b86b6116231fc3e906960b6431f87128bd30b1c8094521859614822ecc34b13e515ce15f89fc889f1a9c752435b8d3a190435f82ae80770d3c1e0915d106e218c01d42a186b61e1c3878937212e0a8433385e8889b113422785d8876b167c1f786f9076a15142b948ef8b3e23ba4b9d01f03250c8e1918b96876b1ed40ad83b492e323343d18ffe886b0d8421a4713877a0fa4389496f82b62ac24b6cfaf157525a62cd85b692cf0afc53d49658412087a4b1c6eb084117a698986950c8617a20f8c1f1067925861e8923e92a70f4416989378f0e48a2448c25d12a521ae49880548d9f2a3449b8abc875f2a344998a9e841f0354168835d03ce401c2fd8259075e0224107927c8ae30eac1ce831888f71b9423d43b58df221aa0b9c07302e50c9616a8324868b070c526430b92722a1a10bc6cf1489085618583b50ae107de38a83f9034a0f641b0821705ba34144488215107e06440b68345216207dc013831704ba0c1a4afd3b1076115861f385608da31e34368486f90de064a4aec4330925256e8238af692b3027c085495787d64e6a4a9c3f921c105260a4813705cb03a4075802681070fe40d283dd04ae035416382e5010525461b582cb0412027c911489f81d203ac44f457186c215c24a7c3bd147d054e3448152929b246c3b6494b874a401a4a4c59f00411d9e2cf81cb0ecd251e8258722928b210c5294943879a0f1c521494185aa3f2249fc6850d12289248dc685153d1bc60e186f086cb070c1b246db8b1a1b6a0d7c351035d21c60e0887083eb0ddc0fa49139c3a386a432c35110c90c46356891282f305e448d430786220c1a456c3f9115924f61eb928892770e047d949398b3a0cd2300c1830c0119660e3865884070de410147118e121c42373c3cf0dcd125612b8494829f0fe40a7421787f2085a14bc2bb052d1eb61e687ac84c71d04131457187ae15c2450c579114124c61f483eb153d1d7e2bd83c106290d1e059802682df0d3c49841478f06018203cc1a507f61c7c2d5875f0e8e0b748c68147026a01e4112864302de0d1a49bc3bd199d24d615b886892670fa415c90b892630efc8ae47c5877a1f12496c0c7200d24ae0108ac882a70aec0a946e99a0a1ba40c848699fa2495443443598d0e0d62494c4e1053521ce11282828d27198431b869281bf0dec12540cd84ae037c12b887304160cf496380cc924f061471e49258b561d7a491cc652745247e3528e948e371c6c0c8463b8c76092a48ed1cf0a6d246e6f58d54923315642b284c2922f319429b49159e32244c7c886a51f29244e35086ab1f2524460f38c0b200d243e3938496921b156c474923b0a6d146e9638678842b08540b7851a92174154393863d265614f2484c44709251bc631a904b0fbd163e2c786f0920f156c5d6490589be4cea481c22d0335240689190ae91ff13bc29b80750d7923f61f583e71579107e2c9841e91f70cf421b48f995822a8c8bf8a4691ef15ec2be8a7091eb) (ReplayFast.packedGroup 6 0x2a74645898187122a7a4bfc03b25662a724a4cc8f153910d62bd819309c2490a148c333033908162be857914b900ee01d8a8e814b0f2405284be807700ec4ff82050a1e25da102c6e7153e167c16b8a9d0af60f3c20d8a410de22a5c2c68fb90b3e1bc454b887d086a1eb454c83b5152100ee4ff803b040a2dbc5208a9d127229ec13bc0d90521089621a887c840b323c6458b6f1526290454f893112ce15f41df859f214d00ee2d7803b126a21e4112894915262a7454f83c1126208140af422590f2323c5498a9f152e29ec49889670b3e228201dc5af126a0f642628135191609dc0d28a93153a00ec54884fd231a087c039822512fb24e453d4977838629024aac3c9014925262bd8579164524d6287855691f70afc50948f1857e295244bc2bb112d025e04b903e91c70914021932c8b9b137c34482bb0b99221e24692ff016a221a464c4e10515226e26f8948912715f41ac482f90c620bc7e585b2911315ec1ac48158cd622223ddc4df0f75201626d85b2900715e41c44139a30a04e408a91588f9315f49d847c38126042a3ddc1c51ad51e360e2841885230ddc148477f838e011a3bdc3bd0572417238cc3bf038a1c623b5c3e9057a2322148c2d105211d6e2ce86f08eb30de404d8fe68e3315f42fe46ed8af615f453245fd8b3a17f2281c6c50a0517f626f84228bef21f449a90a68b830ef421445138af633f41cb44bf8dd642fa20cc57d0ed5011e2cd83e7078215ec20c4041a222011c0208100822708241fc836b0e1e1c6499792c10d36467419e80e901d6044c32d8043004d0ea62d58bf30e1a1a3c47f8014865b16ac5f9870d065a1bb2177c37b01be090c32d932485d7160c43842ad87660ab213ac58d0a2502f616a80bd158907f61fd870f06da077e0b19246834710f40d190ac817b02f455541c98b064e6205ec0b7017a2b8a0d1c4a3097e439c36d40bd856e0b4416582ef03fa06f428f839b07320464175834b06a202f457c8a1b0ed22e2c584802d161902f61a8851f023206f41cc839b03560b2c61583bb056e19c41d48b6b11821ffc2e082710ba209d40d181df03921f0c05e45c186a24c5c5108b8b005a2c921d4c35115ae1da4506427184a219c43a0827085d730ac1dd840710662a6c544867104a209b20fec2ef18560eec2df85c10ce207f2138c27105d6098c1d441fda63e1d0454d8a4f04a2160c0fe826304e1170661583bb080e20cc33885ff0b8209b2177cc2b0776102c4198fd116d60bbc54485fd06a217dc5908769144117f6544875915350bbe1dd8c2b081620cc98f82ef237629642fe8a5e85df30ac54485ff0eb2297a138c741102a0bbc8718270888312fc84a844111251cf613688328027004c007817a8e2f4e146c046e18e1a1cf2008c01126111b7604a808b004d084e7bd8ddd09963e2205bc0b7250e084a36bce050316361a2f2c10f21b9084e05b82130dae0f7c06c867b0bd2494c34b85e51d351b5e30480b68beb0efc214425982ce0962178c1630a1109660b180c6842717d436e80b720221b8436b83df01b219ec2f487650d2e0bc40c883ad0e5a1cbc04d82d10496084c05b82d103ae09641ef80d90cf617a4880470b857a0a7236ec0b707be036433d85e90bea1d9434b83ad0f1a1e6c6478a371442289c51d868b057a06f44fc815102560b446fb463f80e6066a312c2d30df517d605b83ad0f062b922f2c1bd0a6917061288a5e8b27157c4714565a50a124a2aac555031a060c6a645559aee060471944bd84a20aec00d80e3111212f43fe4197832e066c0998143010e009c12e897c8a13026c7f544bd89b24b0a21bc36d2281102604d810287530aec55943a185aa48e205bc0b704522b121c2c70b03210c6627785e50b5610dc47d87170dba1bb216bc5930da1074e32b8190816f2a240e980b7253a097c16b41d3816e4a7416b81d319162f1c98f83ff0a6a0afc5558a4f15362ae443885490c7d0b5e1ff853512ed074e3b180b715560d4494e80b7149e32ac1ff931f0a6a0fec15f81d3155620c441985c11002152454d83e904a24c3434482d7053a07ec07bc70f233902e604e84e5020502de05b80f70b260afc94e8cab141a2b9499b80b915720e1455583db2456234c3d4840706924dbc372875b175e03a4075862506660c621c2c34b0efd02e605b8a0d01ee4cdc57286852456233c44e82bf0596026c4a892f7159e19341d440b781ee4a742c980b701710bb6230873a81732d0415f8cab141a4c7c5728a9b15721d0c34385f504a20e841ed87fb1062226405c834926de1b9404d866b04ea44d435980b503ba136418b810305ae038c3dd42c589ba1f2205cc40721920fac59440b7941a03dc2c9929d153602dc555835f05ba02e417e8adc81730f6c1288ae5057e329c4659049058902de54d8ae5266e2554527931f057e32ac05b8add017220c4203834905f902e69888ae4816f094434382bf0b46329c217801b1196233c46982db209220143d4829d080e017c17582ef05da0e1405b80b90136102434b8d911aba271c6a140f784be03da0a3c4e5087a4b9a07bca0d01ee164c3c1870d028e0acc1cc905110824ca207bc5931b9603dc54d8ab915560b641a5825107d24a7498f8a0d1956179c41888250f060e0465f40f78b26372c07b426f87f62004433829d03f64d3c641908e81ef)) (q (ReplayFast.packedGroup 6 0x3e5a1b9cf9d0d563e621b7c109096604020f9c2c704ae0f5c0f942a184ba3af20c7c079040a04340c7836f0dce284465388cb1fa2106c4f7837305ae283c15092ff05a64a3a1b7c18f05ae13e44a486e70386294c2fb8ca711963f441b784e289f3106c0c7c5af126904361028079031e043437385ef0e4613e40ae8a0f142227bc14d84d909c208d4503472390f213e22f7c1b909f328243e0887b1f9e329c508415d8af615f44fd410d831e081403c815d021a0b7416b8373079e147439181e109f217bc2fb86f512d21dac782894510f91c8e08682dd05ae0dcc1e7851d0b9a25a43b5887b10fa210c7e7872310d2329c529486985ba0dcc62783f3079e069461f8c5104ca17ba391c96910fa3f444448193151904361e78747021905760c7820500f20b5c1b986e70cee15ec4b4887d1fa20f3c0ae835903262a345d58a53059e21a233bcabb076a2b9a0aec5cd12d21dac1ac887d15b6217c7e8815d0326294c5468c3f01c2046480086c5059e244230bca5115b21c8c54544f183262a1218ec19314fd063e03c8205031e13c418e45f58cba09322cbc3c1214d0c7618e903d0b3617dc4b488850f520fa415e83970832294218ed03d11ee25a45638a4710fa0f343ea8fd1036206cc3aa8753023202d433586c5063913c6647818f80f208140c785970bee13c22cbc4f110f21732278c27d12d221f44428fd10f524cfc540834583262b1a0c7c079040a322c0c786e507b6166c13e85f50b2e0cdc16e83610ce619dc132834509e2064432b9092868b09f4258834507d212422fac9ef142217d450245978b3625bc1f484190ad3294c1da8a44831f165c64586e526de19ac1ed8079040a09f443c818f05ba0d8418b81dd068a25ec542856915190d1656085691591063e102827d068a185c0c743458b360d120c7c27d0b3625b44b78963069e063c7d7496f95620ed4564496d82b625bc4b1ca7f0b822af2450cac10e46291a1a2ca0513fa28241f488a084ef0d14505407984ee01e4102841b149a25b40e18a0b12c6252e16980d91296405a4b1c963150d25b620d82d715be258c54383cf149a0b4c1b98869119617843738ae092c70b5c0a98ade8f5b042408380870abd1bce0ac86f284ef01e410287ad1a0a09dc4b148d595ce235456c4963a3420b5c198859d099a12c44b183231299258e2ce832315cd25768128192917713845298a4b0b3e22ea494cae712522b4213bc2d304ed21b64368a3e929b054c54647df8ba6066a3d6c0790f5a08123ebc119097d1eb616b894d0662106c3d68949271217844658fd103260dbc21847ad86620b5c4ae841b129a0d641b2ca1114a60d9456d858d0f5a4eba1b2c7df02461bc41b287d70fba153426c8861118a14140c992ff08662a3433591ae92bb25343b5478d816a1e324a6c5cd029617da4a4ca0f038629424a3c939141d24ae49c8fb9128e2b62436c15314a120562ce8a531496137c45d478d84a20aec43681928ed70d64573462d838a29322fbc57b0afa2942248d0a70f1a253a03cc079092208122b4c57906b11246561850f0e32293213bc379013612542c78ba10c7a19e203cc20504ee01e428781c50b5e24d42668a4b0af20af426f8689092229441e08fd502a619ac24a85be8923137c2ce850f07b61b946478c8b066e124440a8a5280f301e426685f709aa15a22fbc2bd07d20f6c3728c8f19160cdc2ce866b0ed62b6c4508a8c89c728fc0c98a50854327bc4fe883b141d01e627180790b3a0a8426f829b08460f0457342a18afa173443c82a080f3138c03180790ad31c6415040798b9a15a41eb84c500f2137c2e682bd07d216742dc90a9110a0f043d4896d141d15a667e85688b9b15ec2bc8ad88ad324cc1cb8a8a89c70f6c3728c8f19160cdc335876b0b9a2a3213bc2770409018e2d5870d103a16d427784bf11fe14dc83587ed00c509de13b84e3158e15ec2ce84df1256054c540859d0b5e24d42878a470c3e1c341bc939d0d8a121439d890b0b1d138e2878b6f0c5a2ac41f686e507b6323c645833704fa4e54564427789c62b1c2878a470b3a137c14582771501138e2878a470afa322c208c35915910a862898a5084fb0af415d8a80840b2a3c01dc03b040a067a04cc09d0131081613e820505421b9c54f8fef15221e54520837905a603648d2866b21ea4bfa150c2050dce2a7c2cf827d0af60de43ac8a7b152e064c45c88bf11863f3c433886110c610d454a809d05423ecc0cd8a990232056427686290b66141422384d912b90a8604e86e7153e0de48a09047152109f654e8229040b2a4c0e291a11481067e01d819f040a2a7c2cf827d05420f3c1bc87951fde0b4c5208a9110d20fbc465894c84fb0a8413e8a9c85430a841bc8a7b153e167c4648193152a230c8d08fb30f4e0c3452042a185ae2a72102c6e7033d043627e9219043e0a842b4810c833f138c01d819f040a2a4c4988a9f0b3e0de43ca84111481138e01d819f09c608122c7c09b24f9138e2718a97028a258a271ca9306f2138c54c87c110fa30f481e8a4089c7187c54883e709aa29041bc859d08230f041eb857b0bee138a102c97d033f252401d8205153a0f6c208858f033e2a4c53d8a9f15322a449c387b51f7a4e6a102c97f040918b637283db06f20b7438a862d062e088439d49838cae1cea102c2051526) (ReplayFast.packedGroup 6 0x5cc0ce819b02820b5c0cf80b311b10b8652581c5158105ce1bc809b0336067416592230cba082c1268333062603a4176817285af0c3c10182d711a2218c40242d7a6ee07149bc42038b3e4b8c0f9c1c514a506fe56381c514a1067e3168ac280370ba400d8129899e063a00dc3cf074200243ac86e705d2407403c803b00360dc40a9859b151a29fc5428b970df213b446680250f460c3c37985288037468400486e706e20ba480e82290eb200ec03c8a8b14a22b9c46a859b04a20aec1e48b970d0e0c3c00d88cb1f66027427280e30faa0464962411f81661eb4075855f24b6009a004c047025215dc0048dcb037d002609485790afa15dc174800900f2166c0cf8047023e06fe8d085f6823f1b440f9825d027a06fc1019293016a077408f8ac084bb291c2e08a5283e728fc9498a84825309740f982e90012067c09480790b3616dc43e88851fa21ea4499834484bb322c17481f30252002403c859b033e16dc44287a9126610420f9c12905d2002403c819f04521b9c2cd85b710de1daa094c2e9001204a43738a8103e62a2c1e0819f07d201e42cd827d214d07ce1748009033e04a43738a8107d201e42cd90bd04fa1242094ca8d05d200241ac819e823f24cc837877a8013011c00486eb099a047c0548129027205ea0ccca3f03762a02094c2cb06f20514375857101d6082c5b982ab0746159a08fc09b033102a6165837505ba08246378d232646009c074825d0a4101f655d8ae70f6a2b7a004c0472342047c00480a91519002608f84b10012011c094807d14fd047e2588009023e0b5c52382bf06ca097c529411f8962002412f81f3023e3f34023812911fa0f2415f90a6823f011c1bc811e83e712c40f9800885af002489d804683e7011c09481f305ae2ac20f9c25f05ae2b2403ec3ef00f906ce15f836482530de41ed874503e611ea08fcd050dca0f6c20f83370ce6064438389828153097c004ca75076a2a14023901d150228fc5458009151a167c25f40099516167451f83cd034224840238fb909be21ec43e862720a6219c3ea8fd10cde19b40d881b3044a0464094811f09fe1b1c17087cb150e02a422680bf0a4e1ef400487970d06135a1dbc65b174d0ed649c8a75008e2b6480e8ac7057e02cc1b28ae70b3a137c7dc8379092218bc43d83e70232219c55d82e105ba13f40fe8d2315be056401384ed0a4e02442248ad109ca00aa1b2c59f07d61242170c3791a0a1c345f9868f0d1a0cf4374911f0e750ad647e840a8543341438682a117e50ac68238a8c85432fac19e42259fd24dfc51f41f78d8a4d520f9c2dd1a460ccc0d4889083c3078410d8233056a1c1439d41e185620aac3468221052a1cea0b9c497093212bc15040a1814219740cd82ed180904d6163825703ad04363a383fd186e0f5c16380d9021a0e7c1ea410d87ae095c16380d9016607cc144919105c2009a023c2e9021a011c052c257058e018e06c9006808f0294434806303c2467c08c80a510f217341ec81a505d2043409a81730b3a23dc43e885f1fa2064c2788a871502011c8008a7f0d8a0fe416e8361029e20fc18b81ef04c905ce174810d03ee24e454088eb14fd04d603181e1233e04d405288790b9a2b1c54582bf077a08942ce90a707d60f9c5738abb09fa05cc10f422585d204340fb84c71575078620d8063814a21a4174810d03c2018c2ce80a50bee08941b28617150e2a04546804712ca29fa1b2c5f70b3e185c5408a3f14b60edc0af86ad005d089605282e9021a2b7c5288a8b158e166c15f841907d60f9c57389651575018e11283b506ca018c2138939147d109e49c875b15090ed611280a50bee07841da8a47084e28fa1dac59f044a02942fb81e1076a230c0c98a81097f137c1db43b58f4e218c68487d71141089605285f714a22a2c112836500c624aa112c0a503c22b1c2fb838883c302943738869079e02942fb83b5097e07845438a3f151608944b441e19f9a17dc30b8adf14a22b9c4b4858910fa07843ea8954876b02942fb84bf1f9a16f430b8a8714fe0ed4546461783260a2c46488c309b2218c31a896915aa293411a8acc8b7b19dc56f45898b7a185c1e58671005d12fe05285f706ca167c25f8a3f15161bc454286eb0b1a435c27785fb150621f42c444bf8b3e12fa2dec7d50fba21f4462863503262b6225fc0a50b7a12fc08c84df0c5f17dc2dc828b10fa29443ea937086cb02942fb836515cd16f62fb892b12722942052cc8b05ae02942b4ca0513fa109450840a5883e0ba408683db0dca0cdc33985bd05ae322c05288790ad218bc5468803150918be444883710c610943178ada8ad32ac45648ac107de15e403e40a5883e0ba408683db0dca0cdc33985bd05ae322c05289450d9e251c36a8568928f2a1c2128ae08d9f21ec4428fcf0f521b3a4a2c96f158523de31a896915a91b3e3678889150e1ed453f40a5883e0f6c37283370ce60ba408685bd05ae322c0528510914312c47dc40a5910a1ea40528a7f150205bc51f40a5910a1ea443e87d51112291c450857d0149222647e939a8167097407484a5019202ca2eec4e521590b8607582e0883f176c2ee841e90d3251c4fe47cf8f0e1f3a421d07522cd1c8e2368f768d43156c93543b3855e0aac31b83b28bdf38f42918f6a89f30f242be81b086e7334c1b986a10d4a))) (q (q (ReplayFast.packedGroup 6 0xb6c8bf8ae701360b2c56d92f7000e0b5a03fc07f05f6002412a8a4280ff167401b80e30632294c196807f09610cb601b80e30632294c26f85af0b7e0024196924309c5051e04e81468677026c3db432d84be1cd419d431989be1a1489c882f11a10bee52982f7884a28fa101c2470c5504a60948a9311260c64564412985ee167419a825f158d00de01b8a470252080c17d8a930afa0d645648a810633167419a8735158d0bee5408939158e097c54082f792722b1c059857d25c616dc43d8fcf1592411c19b8ab10dea0b5e0ef86e30725080e01b8a810252080c54982d702a61cd40df42d7948e15f444d81f28407080c01b8a8109220c3c2ce843504be06fa101c20303e600dc523857d09220c3c16b84e1033e16cc43d8fcf208e23b455842d7840604a418782d709c216cc43d905310ce138410181f30d0a112426885530a4e0db40ac8196835306a41ea42ed8e1e077a170c71914f506ce0d98fb8853f33f485c425d89de0cb203fc7350bed01d633f86f5056e0d2434d403780ea13c40948037001201fc2a1857d148628fc520825d04ab0954288407f86ca01fc1dd8511110a06cc3d4863914f506ce43e88851fa21ea40c98933075e1cd454e407f801213345214075825200dc26f80090b7622143d4829f0b7601fc0598075036622143d4829910fa3f4415f81930bc6039416dc88912a22b4a03ac00900ea29f203fc4db001216ec44287a900fe0a7e2be8a43147e09544ab8a5280ff16ec05981b30b3a01fa0d9c8850f5221f40048a7d147e0a641c48a7f151a3f443ea858d0e6a1c3c54581df0bf6110c443407f8b7622143d4887d20921f541de88c9057e4e6c9b5840d071e0f9c03a85031f6a0bdc89a866b00fe039639a81f1157501fe15a8ae70a420e743cd4075801211340d94037825200dc2a385430a9215142a585b10bee01d42d785bf038a290412883e9057e00241ed84fb0d120a7c07282db061e027421e84e51b0201fc7ac42db838a29041de846305b6067c39a81f3085e0b6447682ec85b71a2412883e9057e1124268885310aa216c829930d0f461ea4404889905b6149c3e2829d117a3ec203ac0370bee16c42a1854700120f6c2d785bf025201d40cf831903e60fac9158685119e234c3d287a909a2179c223834b22920bb203ac0370b62124418785f70a86151c09484490e6a20f40f94037825200dc187809d087a139405c81090936124c064823d1f66066c03a8246806f07141708a410252071443680370e6a07ca170c5af0b7e04a41708491061d0b860e282e1033e167423d84350706294418c81f285c313840e2859b086a16cc25d8a508253109c094800911ea4ec447c4129884e00241ed81290b3e0b8417d8a930bc2232c46887d510c6107c05a84090647136485142fb884e23d4094876509be11ec20c887b09ca0bec7e788ed208e0bb2094c1f3084e16bc2df800907b604a4549827d064612fe1ed8a4705c204ac47a878309be11ec7948f8f1c0e1a2443f80ff09ca35247d3889d1b1a0c3c84486b508de3e02094c2e1148e097c09481be884f12fc21345178962140c29484b1126216743dd4427884e12c428185170a5311847dc45178ef22a142128ada8a0728fc7dc842504aa294a213c00914fa290c20889390e32109a278c27d12cd133638c8204898f24e412f8aac897f12c42d785bf038a002425f833b948211ec1f481c507b621ec43e887f110a3f3c7e8889d0f5217843a885e703e60d2c17687830ca6137c19d44bf896211ec0e2800910fa3f443a884bb8706097c0f9449790fa11ea248c4e525b511ee2ce92a888c321f444287d50f5245fc14c8ab5150a24cc0f88a9684ab28fc43e88851fa21ea427182991266291412a8a40889b21f44428fd10f52064c4998427955a097c10241b3801229f40d98aae883300241ed841911ea4b8c2d9887d0faa026c08180b5083f291c90082e088330714258820303e616cc43d8fcf172e4b6c520441194fa109455742fb89ca0bec20843db87b62a8a208c19f09620b5a0efc36d26620fe40ef802687b7071452143d58b1a15d4252827483ef15ec2cd87db03ee16ca0afc2bf02bd0ed6230890e8727050c22185168723071414c437186fe026c16a8c2705dd0d161dd834486bf1e4c78d40f1857e03c21a2c34b0fc90cde26f86850ecd04a6366859d09be4e72054c2bd11e100262878009015216bc2ab82e9025102a605485771fda15e42be8759149502a600480a90b5e006c49a426f83262d2a0b9c95b160502a68d080a88263166c21a40a9826205cc004801b05d202a403c859b0b5e16fc137830f086a1d8c0df426f8012006c2d785bf05d202a401d826f0647054c0df426f85d202a403c8009003604c41af873705c213b42d785bf007609f427281730b3609441ed868909be16cc43d887d10fe09bc42f889d07220e4c359882b0cd6127419b8503097504c6004801b02e60ba405480790b3616bc2df8131061e10d464581be8263002400d817305d202a403c851d007616bc2df809d06f2066c0ce813102f601b464580b90f1a06fa0b9c009003607cc17480a9007601e42cd8322815300240b9830f015216bc00d85bf06f20d140cf859b086a06fc37287830fb50d1639081bf0b3a10d2176cab1038a2912054c0a90012006c17641f383e62b22176c3790136) (ReplayFast.packedGroup 6 0x1a5c52082d10f3107ce1e0857b0ea61b1400380d9058e026418781e587021f6a0efc59d01c906fe2c6859283770fa438541998afe49ca0a9c36b02a5065e1dd829c82270b2c089418f86ea163a0b7c1c102dd051e1028b14806f098401b414382fa011a066c2e9031d01e6174807880770ba401d40c385520332060c5591219025e30581e48007030c00180c08047008c012c1c5158e001c1d6878300430714003867b01b2137c2ce83df0bd22a4c2be802103e5008e0df800701b20f7c33d85e914820eb43cd87831029001e01b8197000e008c0dd81b915160dfc2be858d0012009454384ef06620b145468a7f208e232c7e882250d8a0e4c7eb90d7274604cc541896b02861f6c16a809b012e242c1264025806e008c003837f0a3a0094541843d013a13942b28146804b00dc0cb80070046137c2ce81b915160dfc0048a7d078a15f40fb8787273a2a343628337004a0e4c37a86f914f629fc05981de832f00dc003802307fe06620a1c0b305ca23640cb4037806e0c540034037800e00240a1837b0136066c7d991fd012e00dc4b583b50015050e04d800706f60b540a18023037600240dc809700fe22dc2fb80730232091c16d824d0cae02cc158906d03260b144618fcd0f4e232427c8a4885b722dc04d809706f6002c0598370856324a454e4143800e0c54003802303760b6c2fb800902860b541bd809b05de22dc1b8800b006e0934187864d09c20ac454f8ae705762572005c2210015050e0a18023000e0dec04d8b730166104a17dd02b03f1050e0038023001240648fe82d506f6026c1d082ef00fe22dc0398143026605ec836890b0bb61912158c59f061e058c21a8a9c8047008c54282b10836001a158c023000e002453e8a3f025608a45458b6b005a22e45438fcf058a0cc41588a7e8397072c55242e18fbe067204bc2d505dd00de16a85f48047001c01b8331000e008c04b803700120dfc19291fd05aa026c17788b706e2242c005824c804700dc16d8a75000e0b5404d807f086e05940b4855f0b3a042c26c85b310f621f47e78fd10326008c8238aba82c7167c1ac8025061d025e1e99018806f001c20d803680fb1a1c25e403785b6001c18a82e100fa001c1bf8009006e072c7d9809d0336058c0aa837f1f66013c2728096806f001c7e6807d001210d401b82cd0136082417742e1800e0dfc53a800915522ab455382fb09da064c7d984e5013a22e445f81190336219c430850502b210cc484862880fb001c00482e105f6072c03e83158f0e47f20e5ca4915a22b2c187926680fb29d47e6843509c2072c03e42fb95522ab40988aa485c30dfc7d9809d1a92066c087817a85b708a400342d78b362b0a101c59f04050b160b58508853f0fa454e429d87ce4e3a146c159114509f643f884f10f6219c99c8c4708f1080e1f5831482a70ff438787d081ef24e455640e589b61fd2043c1931186218c2bd847a800f001c94e8769010e16740de839d0a3e04bc06e80d700122a8c5408ac1158e2dac46188630646080c17281531525021e0438007037a0e641cd929d0ed200242e680e514fa2a2c54286cd16d617144618a7f10c62e2c3e08a8681cb001c3b4929d0b9a021c0de83b90a3e04bc06e80d701ca0a342fe8a9c81cb0b943884087800e4a743b48009010e29f45458a850b3a028626f87f4810f001c0728769253a17340de839d07720e641cd851f025e046406e80d7010e038c17284f101ee064c14e88bf10c209f436687f30142153428340a18692001c3b480dd0a3e04bc172829d0326230c431832311ba0c3c00380dd0a3e04bc17280d7013a4a743b485950012066c02984a5098217b4050427d82a6081207bcad9153a167426f83e9112e1a04403408780123af4101802709b2021c08082b70e2203dc0c988c310c609f414ec153152d03de5568ad9153a16741f4868904a2428c43d888510021ea414e87c503f60d2c07b8aba84fb167485140e5837a0e7428f812f01ba4a7406b876901c9080e75e88ad0205039600480e514fa2a345458a8502531e7489c40e58b3a039407182e5126204a40c988b91f9e080c3b682558d12246a101c94d153d04a65738937153903962ce80b91d7a0c3c0138087020613643888037032622e44618fcf10c6428c56d85e1152d00de46a8a9c8047064c5734007800e167401180e50afa002454084df0b7221f43ea812911f1008e0038023158e03942be85af0b7e064c461886308f5008e01180070012097c549827d006d06ce0878154806f097c5498735097d008e072803701c6001c2d785bf09be1674564868504062a4c01181b3037d008e34283c9032619c445987ab11820adc823889d1562008c358411f859631bc08f420384fa04fa0d9c00701ca15f401b80e301d203ac0d9809d09ca0b2c1c0893b023e043c0cd41b38d0a167426f830f03662ac4476819f058a214423d41b387de411c45588d10892218c0cf90a304062b02072c007148d01fe04d9320800f01fc01b800709e20b8400384cd01ca1d940e28517038a15f40d940e5838a15f4498829e800f07142be8009000e29f41c48fb9151a22143d4839103e229fa003c0e9000e07142be8cfd001209541c881c50afa24e47dc80e508c109560e284c6800f167400481c5082215f410e81c50afa0afc9cd93af111210341f587d52376)) (q (ReplayFast.packedGroup 6 0x28402a800301861d342bd89ef03ae091c1638fb910fa06a481383e70736054c50140c380aa000c05080c304be091a061c00300aa05744fd8cfd01c90286318828480ab028402a81c7207a001c001929d141e147c08c80d7077619c40c982bf118a1ea40cb8a03005a282c492867f0fdd00b60018a0f005a04c450481a3061d015605081db01e2079400a80e100aa030c18540558b3a15ec40d821d00a90386078859d0142076c1a8857b01c21dfc4b4810510fa22147e887a9063a1034089896683cb03c40ed861d0b2a3eec49c8a8481870ff42ca83dd0f620b1c12b81490556030c94141db81e21d340f240f1814203c441081db0be622143d4829900aa2aec089829e81e302840ed83510b2a4a747dd85cd01e22a2a0edc003253a283a070c57b0b360eec1a88969187e03843af887d110a04641c688111fa21ea417f8755081a077433582b7050d028613a80a1002b1c342d581a50e8e13bc84185370946129447f801503b619049a584c48143000c318829b253a00cc2ce80a115810a762728958853718c414d82850c3a2b0214dc63104fb4a74563427581ae000c31882d704ea208413e8033207a068c1878435150109f613e829b0c620b5c19a8a80853709f413a863105ae2b0c31880d7078e0f742ca87b10af606944b4887b10fa21fc8298fd1109e1d5433585e9152619ac318874709be1a2414d8433087a142c55f844909a211e424e864d0d560b442ba8f290ee60dca14dd1af0986139424e8607157d0a160018a0484fb09d44108631158d09d60018631253a09d428f811900662b0c0168ac0806700cc51c42758c624a745a382d70b6e21f47e88ac716d62b02123c9ef0e3227fa103c5dd094a441c21e832b0dba11540ed42018f62052404141f79402070c52140f781ee29f2003c00713f907ce164836310b248e20f2d03d03ad077e1fb878724ad068e27281a283af001c43441cba2ae3c220dec1bd0aad06ce1cd937a833f004c0d9417f89da17e20b4c3430fd20d04103839b07560c241424163a29a41e403881008157154c26840a987760d4443e888510221ea402a840d071a0fa415b80a914c20364055410586a2071c1f4875e81cb000c14c8719145e044c51140ab8cf60a1c1809010806f1394055401b800616bc2ab8a4300360332019c1c7158d006e02b801a804b06e45044003800e008416983d106fe10541d280d9051219ac0cf86fb087e406400184df0b3a15f4012924325fd00962be8ae702c62a72010c00705a2001c010802504ae075c56380d90b3a137c0018099157e00cc56090a301ca21f45518fd124aa46c2019c025000e008412b81d7158e000c2be8497016603647e892ff0cd617a404d838116e6104a012c02102d2001c12b81d7004a000c0e2857d00663ee4272800701b20274082800310fa3f4497f84df1e2e0da41c092230cba05fc18840338b3a1d0400181c5000e15f40d581a1006e137c2dc887d10fe1f547e89027109e4d947da8fe925fe0f5c01986030396077c553892f0d8e13fc280866d232e128405f87bd0f2e193c225847883bf22143d48003038a001c933839106d22ad20b4c00704ae075c0128003038a15f426f864b0b1a02cc3ea8fd1204e30ec2fd84f3110e2dcc842402580060714003857d07123ee45738885021a1ea45568003000e0e441b48aba8043000c003802102d2137c549859d01b2009404c8abe804b001c3048ac7004a2b040728aa3273a0de43628910804b001c3048ac70d1215f40b2858d158611242d9939d10f621f436290531fa2134497f849d0aa619ac2618381004905a62ce800302d2137c1df81c50afa108a0b4c00701b2000c0e2857d040a137c2dc887d110a1f547e887a91f6a45fc1c88119152e2a442c687890e6a0db40b48a95153a11242fd8fe909d6221c3628025886609f2010c0030afa06ac00385af01b216740ef84df15262b2434483f105361db40108025119602643c98fd1157e3fa436281e483bf000c2be81c50e3226020d4c3c510fa2ed4442419f85a6036404c416995321a6454b40a58ee211d201dc4b50402100c18140238d7e359a001c003083602941748023000e000c169837f087e00ec1698a510bee294c4a180d90bc2469463088ca807700ec52040a5800600ec102800707a20b4c52190170dce03641d180990ace22ec524403b800e0d5c0014023800e1894001c007207a291c00185f70046182400340238006001c2d79011075a433c25840038006008c01d8079877617f4520403b800e0b1c12b803b03ae17da01dc00705d204d4528838914a63ee443e88851fa21ea4059875119820a643628a4507260bb2011c0031486008c03c803b0b360fa415e80a50bee165c52840a5991e001a011c0a5000d000e003903d148e000c0f98007207a008c2bd8a4109be067c0ef847a82cb1d1c2d584ef103a05940b481a904e9077e15e83c110fa21fc4428fd1113a1ea46608fb12192065c362864d06922eec522419f800e40f401183c10006290434482bd0fde19ac06c84531485000e0f98007207a008c06c8037051e0b1c086809907b60c3c0fb81df14da09740cf835b089236c478780030f7e202c16041f7861e001c81e81df149609740cf835b08923c3c20183811e7d07ce003903d148e16bc003903d00461d343c98a5307d648ac4658fd103e6) (q (ReplayFast.packedGroup 6 0xf9c216402f80062b92016c0031555009694d8ae68043000c571401b80062a6a004c2510b9d001e5628003800e00240e281c7000627bc00180070012071c2878a01000e00240e380030036009481e8021141627f40168a0901420c3c26d92bc805b0024012812900410096003929d000600240e38a0e8043000c0038009038e01e200dc003000e00240e383ff0b5e155c287929d01ae147c81e8a01023200b44fe40098042000c00380090386284400d802f07ea00940d58033086220ec45c8fcf008e09dc1be91df0736021c02ac7150fa1011e00481ab0006001c0128033086220ec45c8fcf0386006c0108a1102621ed4187895101c100ce00d928b005d006e0038003001206ac0e189ff005e006c01285e111963f4497f883b0cd60154218401b8042000c00386110013001c0128003006600bc00d804703ee015c0044047800e006c945802114a60b343a6804704ee138c45c8fcf0106021e823938281070fd41b38715247201d61cd87d0808f001c4f7802114a6006c10b8047086204c44a8830e808f3fbc023401b8af6001c00d83c7000e27bc4bb802114a6167c2bd874d172e232c7e8875509c619ac02ac0d905a60df48d2402f805e00ce01986d3207a2a0404380248067106c81e8a93019a00849718025150225cc5cb4025800e00940198003129100ce1148032808f085c4f74033804a00be00385af0185009620d929d000e000c0194007800e000c0234007804a001c02a8075005e167c04180a9155a1bc455380e50c4e1364270823515490396335867101ee29f2054c007005e015403a82cd004a15f426f86850c8e105c55040838006001c5004075800e0094072857d07122a8a017c00701c9009600380831485001e054859f00ea15f41e285b710fa1f541d88007005e0092070c003140500962cf857d01c216da003c0750afa02a42cf85b710fa1f548bf83b10006009403a857d0152167c2db887d0faa3c2408c917f076222143d4887b1f9e001c00181050f6a0a64519862b1469041602a81350b3e15f42db88850f52000c5158957142901d6054859f0106015403a81530006001c05480750286167c1f78105069a020c528875f148d041604189fb020a27d20a1c59f010629ac53383eb020b04143af407580aa4ac40a18054800f02a42cf80750afa0f142db887d0faa0ec400380e1005f000c02a8a0f005e19ac07b81d681c321f43ea83b1000628144418a0e800f0154054859f00ea15f42db887d0faa0ec444287a9026a1d740018a0512ae001a03ac0a900ea03842cf808300aa054e52885f7078e00bc2db866b10fa3f4427180f781b205da070c5af00ea008446f407580ea06e407080a911de03da0a1c13501060bdc523407580aa1d740548083096201d452340e18152000c04180e113ee050c0dc89f48287000c0418055026a10944f840e18152000c04180550af201d43ae89f4815303842be895f015104161a885d880eb0fac1dd859f00aa1bbc101926100ea429a07bc083148d0386041802114a5020e81e80f7253a04140708083028629f40af8aac820b106c070808302864a74597857b00422cc42cf85b710fa3f4481e819315d903de0708083028603960108aae81c3038404180e500aa008404180e106a203dc94e859515ce15ec30d8a8d0b3a080447e875e81ef038404180e5010603841a88021253a03dc5a9903d0af6186c58540f7a53a0084041861d15cd039698a865881c30384072827d078e15ec3a6859f004201542db802f10f621f43358fcf1fa21d4c36280f701ae137c082815301e20a2c0b941538b5e00843c985950402054c1b592f082a709bc57e410584fa03942cf80210b2a01549bb833504022a0207bc66b010609f430e80550ce2035c57d80f187ba17a2072c0cd01c31b4c02a40cd80422b22041c0a9019a0fac94e859f0006011c02a80e10a8e15ec51483bb09be22bc212868501c62874634808311c1038606683890151033620d82848153000c03cc02114210156010800300aa081454f89ff0b3e01e4520857d01c101e60108055153e167c00189ff040a106c54983bb06a231a4010825480ab01e402a884880f3000c066802114222abc2ce807915ce15ec0548a5301c30e1c1d840a9804201e4573859d000603345578a11083604145644079804216740548adb00060384529857d037201e2070c0210b3a02a456d8003019a2abc508841b07c22b2412a886b057a137c41a889d0f5d02a600180cd00422abc50885790c6a21f444287d50f522e244358a5308362b22050c0d709ca081a03cc0cd004228445578ac91262207a02ac90511a1008601080550c6216bc001893480ab000c02a80a1038e2802010c63100f20084023407980f2000c02a80a901c21bb40508aad078228047dc88850f52333c0898aa081c302a402a903d01ed02a612f8078814301543188aa280f3015410280790006033405085131559028602a820500f2000c06682bd07d2182453e84df099a0ef42ce8a43215220842bc8aa680f301543188003019a2a8a02ac0a102fa015431885af0aae028403c87c9076101e60708079015215ec02a8fb9110a1ea414c8113148902a603c825f00aa294203cc0e100aa02a4528857b00f102a6050805501c21d34054851081c318c402a8a468143015431885af0142030e01085568143) (ReplayFast.packedGroup 6 0x203411443698246072a0c9c1c70326081493381d686cb1ed4343902282c7160c0e09398828f19c40a3816302ee0d4418541478382051a185c3e904a21cf43e242538f260b0434b830a82df160c1e087550546051c46281190f520e5c0b7825306ba10e20a3c58307821d5415188c502421ea41cb814685eb0bd497f4359813a13a4085435788522b9a1aac46b1b050d4e23b8722868b087c3c943418d12006a19bc0b70041060e7a581831c850cd62ad91a6865b1864197432b9dce3bcc2918e22832b1fb48e78019001e066c0ca837902a90c8e1458006863b1a143448b1e863315748bc43158b0e44fc068411d823a1cfa143c2bd050e058c3bb814686130c240cf82bd04e902ae37c80aa84df09bc15d82768623075c15e826086173ccc184827502a61e640cf430985760afc0af4303a08e08a2180c3551ad10bfe33883cb07ce0afc1a7927085ef0fac45742918b0e139c45441a986f20a420a7c14f05ee02dc0d442f783c62a2a0a7c14f0a1e28fa0a7c2ff07822a1c2d1842914f602fc2d182dd0b064c140a781590dea45f417b88cb119a2a143d1858517ba17ea17fca8714fe0f043da88cb11a61f543d48d09199e046445b89fc85ef168c4b8917c85e703bc17041c5838a1e7c0e542d3817e19c401042898bb6434a141c5551ced077e01681df1fde078420d812905320364169928700420f1c3a0928b00360f44144843b049e0774902880f04b2197c13e41dfa516006c7f781e107da106c094829901b20b4c9438021078e1d041e8866b25fe22e445f8fcf240a204c127828303ba096413e81df01ed096616c81212519074e39d91930cb6074a072c25901c907be0f784f485df3a346ad84691d090bb618889150d4e1abc7d542db873633fa16bc003078249c2164c45908be18ea042c48f008a1112000c3290d721b7c380800111621fe40424003800630aa163c00324d90b060019252817b000c05e40b7800602da158c0030a6904ee001813a8537000c99b429980064c7a146c0031ff50a2e0018bd8850f000c5e3428580062cf213ec003141909de0018a1a84eb000c575426f80062882130c003164d097e0018a7684a7000c58c4247800629a211ac003165508a60018b36844b000c59f421d80062b5a10bc0031475081e0018b3a840b000c5a2420380062d420fec003161907de0018adc83e3000c5a441eb80062d520f2c00316ad07860018ab883b7000c51b41d780062d320e8c00315e5073e0018a268397000c59941c780062cb20e2c0031669070e0018a2c8373000c4fc41b7800628f20d6c00315f106a60018b10833f000c57f4193800629ba0bbc00314c505ce0018a7282c7000c52f415f80062c720aec003169d054e0018b1282870ddc5d040ab8b421dbc46688cf0f461e94055852482671c7464c41318b4e1fda093c7490e96064208ec72b23823302072c1e707ae401c240919481970e648d140a780062b14009c003019602dc571800d8006032c55580cb0252000c07280a70196003405e920b0006033455c82d922de2b5c12b858307fa026c1c081eb00fe22dc00981190266498c0bd82e50d8a078436540cd80062f6490580030bfe2a22053c0030196293c00180cb019a003498f80bd023a000c2c18bd907821d0454d8ab9072e0d2c16c83530b8a20c4419937303ba205c90280a703960464093828d039d04760018583019a2f641e08add15362ae415e834b05b2065c938883301b202643358811159e058c21d844903ba4cd46d5400d8006032c55580e503e2003205fc0031511003600180e501960334527800304c230ac1fd870f06da0c841e08741263e1d9405e858300360af409883970f66403441888330cd619b433786c903a21f548dd848d1a123c0405a811d024e0bcc412824f04a60a2405f839b0f7a0cfc453800d0f2e415c37f84511df104c600182bd0b0607f41e08747017a2b7434480d901320e7c567816309ba11247ea8f151b563c4c33581ad0ee610ec6fa81e91fc205541ea850b18c903360018a4f000630ac2c180cd27322a22066c00318560f0498f85bf019a2a6a072c003019602dc0728ae2823f000c56e8ae5194e2a6a072c0030196039408f8aaa8253000c527411f80062b745728ab91032056403f40e5800602f45558003016e1e4c07080e5149e000c99b925d01ef000c9158ae481cb000c1b680e514f244e44658fd116d629cc059809b1fbe104a072c00315ca44e44658fd110760da42df40e18006494c34b8f33057a2a6a01dc03b061d032e03e85c70b0a0f0c072407d908a038407b807d15ce0afc41d88c50f52139c5578197157a047c15f81a1077a24c40658a9e80fb038407b807d020a2b7a03ec1050b460afc1de8aad068a139c55d809b00fe047c2008a9d065e19ac03e410587d6175a07bca5314a244e495e88cb09ba3f4452480370ea1038642280e101b62a32070c0e1077e161c27385c30ac6036c5458a7d0b0644e446587d51fa2089497f8b6b0d8a19ac542915912ea2392072c8b7033e01fa070ca3f01b7139c05040cd89e2032e13885fe818701c48c440a988563a7a050c09b0f41019e0338a7e810f000c5798b11090e2c22041c71701063e142398f5a810711dc9b3407980062b3a02cc0db07ba103c0db80cb11d1015e46c802700b214f40cd845708b9011e82b82488067))))) (q (q (q (ReplayFast.packedGroup 6 0x184043803300ae033c0ea4057804600540308331066e021c019870d0702235c02b80c503a900ce05b80c1207a04cc019802d051604f40d6842d040d04f6406821c806704cc0e78277042e00cc0e1413386e60d02060c37103b5021e5f9868d0b561c343b486bd11fe41cc1d440618226005619b8023017a02dc0308015010e03040f0816500b3008c016834b05b21c3410e819922de046402c8128810f1c341fd892502d60db434c88ed02d2222a00ac0c10006008c016827d00360d4415e8777090e04a400a821c80c30cc400380bf0266006c01180030572094419b8087064219c449e81cf06e60182043c1e10006008c05b801b02660cdc3a08251057202f438683fb124a0dac0438671027a1fec45c85d1218e0be4016413d8cfe2bd44008395037620940fd8c93208a238a099c33106120e0401180bd026607441628efb069606b2099c09b026610dc0f0413380360ae41c08023017a3bec07ac34b0059021e011801b00c2073c166827680c3000c1988363080e20cc7e880b7004601840e881c5002a051a030c0b700460b341758087002a28fa011c3770046018407a8171014b0af400d402380c203d40b880a5004602dc198919f0042155c00183c1081620cc7e880030aae04a4186812d907602fa07ac17101830cc400340a5a542008e0b880b706621c3408c80230542029409e802102520a5c61986c517fd02960b88331000e05c40118331014a0a8405b80210aae006c1cb827d106616d43ea821d0c1a04a2052c17100460cc4386831701820a842d58007016e052c0d28d05052e035c272827d0042006c15e81e11f5e20cc7e8834f064608742bf8cc10f66186c362866b017e1cec35088e70ca9008e01180618b5604cc5f9868d0dd2341419e870d0cb61cea011c1710662008c28780610d7e087c2ab8e7304fa07841a7800680c31c342d580610046143c052850f00461c342d580612266087c1fd91c9124a190c0b685e5210e157c48b40a58e1a0292030c06121250296480853c80c7007c7a240618d7a13bc48e40019caa396c0008eaa8047008c0a0814500c21c34031872d0c3e242c0b880790b560cc4386865b031e111418480a50f024db411984dd1e2d02962d580a51082241a031c73b22aa026c041402380f21c34031873b0626455404d80230491018e0b88061028a04f430f85ab06621c34485872d00c61e041d3936d06ba01e40c7809b04660c240ca830080c7187c030890b0282051427b85ab0eea0294611863710821a542b5856f088a199c07a830718ca03f4121406180f205c468285ab06621c343a3806125920acc1d18399074e086c37086370322018c3328309210608fc09e8485013645540ca812c847f01e40de8e6f0a1e08cc11f913327024224177421ba6b62f9a0b8c785240502a60548e10822f2e34106819080b7043c0b8871521fd002637c800880a3181447d4027804e1afc23f864900b6086c08440278d7e11fc10d8221004e0aa4028807785da24541d0836680a319248b38027054a0a9c0028051131a1884324829305ca01dc0fc827f0a3501de16f8307022d009e01384b90d7e086c14e40278c42086c35f8027075a11fc324916720aa192403b86a118b2130429d84a30e3501de03b91f0875b12dc14e4027a0aa1924013816d22cd009e02886bf043601dc01380ad05390a4e296853105250e8648a86a30d523cba1c9c5d302f10e4642280b6871b1e2c05b43699c8606046c3413586d20e3409a40c7818e21ca00fc9271b01006600f801901d90e3e170810a8107020c24d807885934534164438d8d5e247a1c4c3891cce3a4c3578ea287130e2435486ab1cc10e2673286ad1d210da6732844f1d210d7600291d3094e420a1a3c8b5150103ee0ba813b1c5103d6049808901ea03ec1a342aba0ae459c1554353889201e21a0c1c30696073a187c49906a601e2166c67106150b1e05f8795017e023405f81df000e04a41df80bf016e0b440108583058d0a5e2878007016e00842ab81290b060b3405f80b980360ae412880b70042000c1a082971166220407184dd016a02e403c42cd80360af416880b700420f04163c0d9013201e41a084dd1faa19ac24a41359cc21a8c7344079826a47e403c4135957e04d4569928100f109ae1ae826a826b0b3416383bf061e1a1489c85a51f8221344658429056e2a0c54a80d9026a095c568900723762a92166c30f08490b1e03c8a491f8e4a74802830f00f23f042129139160e232c7e882cc82570b1c0dc81cf0256085a163c2c706d205da166c2b7057e0af452b8ae909ce147c28782cd15de04dc5b58b04870f006c424802e83bf252c0ef4063874a0b44031430d8b060efc205900d10661b143ea830d08410e0e8bf90290ead0dee2c0881e80eb13a403a436387820f2c0cf42ad87fa0cf4156431787b2069416e918d0e3e24948b986430cce07be37481ef062d0d561cd923883af1b040eb41f38f2207ca1a9d34706a60d546bf435986f64a9217dc09323d10b360598b8f0abe1f0c01341f3859a172a093c1270ad901d61ac809d05e60422021c07503e6010a03ac363274d010e1b1820900ea116c1fa82cd082a406c1ce92b50e4e091402182fa86cf3cac34f8f2c80eb0d9c1fc807523bd0006319800086f338e479f81851afd0dce1a7835104690dc60e381d7040a) (ReplayFast.packedGroup 6 0x21c40bf82cb053d015e00482d505a22a045518703158d011e0d5802b05961a5c02c8349017a1474168805709d2197404f903f093225ac023405780b200ac28e80910012015c07980ff229a084a02bc17d0dae361c02b81851c85016605e84e7059602f402c86d9221d0166015803701223d2c11d805881230b2c12a40599e96361c7c4823d02963e62015c8950179002605e82d1001200ac287929d2502284404889fd14020164507409185aa0024502402b80120b54502802b00120b444fe8a010062283c11f805980b20b2c4ff4031908a02f2015c00900560184507402b85aa002450282d113fa27bc05e883b11723f3c940874e801300ac2878759001202f427383190b0e03e404e80910061002605e858709ce22a4168800911ca040c067801103a2197403084990512459a067c0bd09ce040c05980eb035100e68a9819a801302f40068039016a0324069858709ce22a4940823305a208d432682b705964a841ba822704aa0464199819b02ce05640048829149a232c3ea81b4801300342768235019e06d451f8a41148a294c00483650df2132c29540cf8fb2227435a80cf0389034e05e84e72502161c45482d505a22b0c5408a4715920f242c082cb25422a4c08c93ad194d00e606480bd09ce0c3c9508375250a0cca015c0bd0b0e139c168831900720274454802b222a19741879057019d00e605e84e70b924a04068858711520b54168814d0026098c04d82cb047a0c7436c819b033a043c09f80d302aa1cb43c5834700722b1c25c86711f3904fe16a80bd25020c7427380d10b320b4415b810301c62a4c540813f1591098e04d80bd0b0e139c454830f1a8e01fa0dac1b50b02003212fcd5b1d0a05ac746425d9b0a3d740b58f78846b0efc4a74125801a048c0928a42844b03bc1c9421785aa4762103cf071e2e06ec6b442038a5e04a42ab8e6f062209ac18441cf82d635e20e5c1290b06207c01640b9800e044c0e5801506da02f405384fd0172039418440b9814e04a405c82c68397044c05b8021025202dc0e58557000e000c0e4826b017d072e00380030045070e2ab8e6e804f0c3c01380828373026c96d810109b202d413941a18e823f4498087b8826704cc10d81da83333f3c07b4193a47207820bbc129016e00841e6817d027602f40bb812b001a048c69482a30fa619ac3388fcf002a02fc06c91b1070d05de0f08129016e00840be813b02ee00bc82388cb0faa1e3c68487d7005905de0be8015027505ce016833701ab0f1c3a082d90aae0a6405e81290c6200bc1f780f71196462c40887b90236035412783d101b248b2095c0b702e604ac016800d066e20340f0412b825608fc0dc81c3042e073c0db874307de06842c183c505b206643668b6b117222fc461882510261e9c1278305036a077413180b504ee0f4442341738aae064c099825d02ee080c0b9820703960f9c3bb4177844a08d42b08176844b2194112825f07ce0dea12ec1b90386085c0e782c3036d09667858f1502d635b2124d1f904f9091e8c5823e80a318140288a1e847f2844114d28104f9087e6b4816b1e0d086e0998229069a071a0eac5ef1f1904166ec8dd702e2376a000c0011ce903f688b8e8f1d32025c0b88e88812f453434e8108806b15fc01a86bb012d036e2aa82831ab2061470a40ab86a602aa050c0fd0b9101f67188f3f0a463d32004ca4114a60024522400d801a2b048fc821c801b041406d8aa7043a0284006834b06a22ad4504882301361adc03e400d801a2a14082848315b502860068a85020a2b6c24180db154e0034542810515b62b6402c8a970142292c1a58351156a282404d838b03a9016633882bf07d60944185826d00b2232c2a88b96801b036c553821d1f8e0e445258ad90b06086c3118ac10786005455a800d07ce207c504421b95b608741c88fc71496028410d40db843a036c10dd1f91581036e030810501b62b6a082d2810439036e050850f1495028656c80a101b6041454240a195b2160c1f59399150a086c54b825718aa0adc10e80d909ce401c55387770142282210dc3c110e9036e0e08a0901b6087205ec0b7017a0082100c671017d02f605e82d5000d02f610f80bd040215fc16883ff07d202fc33893990aae087c1ff83e905a202f4100857f056e1ecc2df828f0435087e165801a817b143c05e4201843a02dc01082d5000e0b4416582d5017a21e405f82010aae086e05c812884030b2c00182d1017a21e405f81c9025107ee29c80be83c73df47c581651ec1074619680f4818f0b44063407988fa01e20e2c4dd00f106ee2398078832b11c403c419188de01e20c7c46d00f105c6235807882d711a403c416988ce01e20b2c46500f1052e23b8078828f194403c41458c9e01e20a0d075055504f605b834481eb139c18a405587f20152006c3ff001903c61bb83b681ab0f1412c401387fe004a067c3810fe103362c88200818b0b4421d40c181aa03c2043c2d104f50216309808480c3078c05b4059879609c2015c00f0055015e28c9110802b05c400a403389ae153c2694023805a01640104015802a044c198802300660cdc02b8007005a0a2c02cc27d0eee04a202bc331000e005412e802300ae03d40f0405781360e0419b8033004600b402b8173048e1fac0cc4057866e033402c81e080670cdc00a80230662)) (q (ReplayFast.packedGroup 6 0x12b400882592572143c09e80390305019e00484b30972081a02ac5bf0a72006a024c0090486001405b841d0092424486f8663249e1e1c05b841b025200241b790910cd6193432e82c100a6136408584b905c2081c137822501b5014e05b82f5004101260048243000a19ac326901b20b20a0491e83e50216136416086b103322262007c0b701ce096c04340058012090c004800f03ea003c00480d90202042c2728049237e4694065839f207a185400281e90cae014c2f482e520620e6c02a8b8d022e428414a91c502c224643be40558cae139400e869101f2076402a84a3022a155c2d685750956019a029c019003a1a5c08e88a4803340f405c80150031012600480d9234a40f405b87930e5a02e400a85150033029c13e855702a5003e32e800f0a1e002400c810b0212012406482e100a643a45c782e50aae1fb4033813923a5014e0048053030606147e44019801e143c00480b709b205fc00c80ab04a6053400a82c88157002405b841d079e3884393841507460e941f283f705821a5c334865703de116412e8f2301560aec3388260803300248e984af1fce040400c81831c423f2483f818587ee0b0434b80db0491060e00483090aae398a0bfc00f001207b40bf91d3095e040417281398dd604e20bfc00f0a1e0024874814d20f6473c1ad87cd02d7005400e414d816e097403380210ce216fa007c615001202dc4b581f9029a003c17d84e520f605e40ce825d036e19c413b4153803a04cc0bb80151c11053e004810881ef451407b41258636272c2f5411d8e124b4a081c129016e2b1c2ab82050706071a07cc0090f8e227c8fb40f7816e076c07c81f081c3054c3e280be811b00b4432800c803b001c00480b70f2603840818337000e007409281e1011a00bc07b88d30f52065c01684d5058e462c094408d800e0afc0f080b70f260074092833701ee02fc465892d011a3f44094802d0b063fa41a586c507020472081c0b70f26001c00480e1003a001c06080bf000e02dc3c98009057e3ca2060c92d011a004a00ec007066e0f040b582bd057e00bc00d814f1196234c7e887a9017e0074060866b0205007600481290aae409c00e83d7026505ae19b802f029e234c3d4817f02d6001a0bfc3c1000d05ae0928407056a24d409941678012070a0adc00902761c4a0acd35900970024022804a82a70d44016414fa2720c0a0a6c2430496013495c414b907239cc0c28e10808f1a5c023404b8096042a055c153035a09d40fe868b015504fe12d826522e5049614d8006824705d409d8e0d1c2605a470541038eaa15dc7dd40ff9e86073c79d403586f200d4031818f0c0235ca07cc20503ae071a079c2590806097a075c00d03ee1b0401640d383063a6a067cefb0e52019205ecefb031a35a2058c11b0576006a056c009021502867b38f8302d6364a04ec2cf2441019e6aa8e8102d63a22030c0b1015a130a02ecf611efa05ac6c440599eb236040b58f6a808f0b047994031843e3c3a015d36d128100968fc8ac30b163eec01292e10062162c7dd929b004a21e49708adf029a00ac5438ae10baa2aa2015c23f1432071495e402581ae4a6c94e832f0cd62b7c006857f261e217445c400980ce00ac15b8009004a011c16a805900ae0b44030823500b90166023802505a22a1c030800900ce21e4023802515520d4402c8adf056e0b341658a988123053c5874067808e009416a8ac3017a4a04023802505a2019c00482d500ae251a033c047004a0b4405e858b0b8e0164030800d150e2b7c447882880c3009416a80471585015e56181c11499011e14880bc806b38e471e818f1a9500c606b81a2804b0b540188035008e015c02c8ac700b22ab41688a8b004a1754004402580b2009405e4059817a1e2c050903680af1474004817d017a015c52983c3005605d45228151024a056c6f0405785aa291c0048a4306a20b442418a3e808f00d4018800905aa0b4415b8047147e291c5218351059a0b2c5204047806a011c05e858b00120b4415b84e724be015c5578a8d06a20b341658a9e80af011c1f582d10e9a2bd400482b700ae29f41a8929480af02f428f811901ae011c3a682d10ce2015c0d180f5001a10cc276857f0a0a432c98740578ce20adc02381c5118d011e05e874d05aa0b4402b800d00562b2434284e701ae03d418c81a3212a071478e8f88806b00c416a80350a1e291a01ac06105d200c416880bd00b20f0c02383c10a1e28fc529867107d6168c1658a4104a22e5c3fe88cb20923f440d085d10eaa00d4863405980c2011c0048059017a0adc28783c10a3a05f40ba8a45069e056c4bc8e350f0a294a02cc009056e0d8402c83c100ce21e40158a4512f2294a033c00905a200342bf850f147e0bfc522405980c2011e2878a50806300240188061008e016408c8123001a1bac0048377063608c40bc40598012070416882d516020adc02c83e7069e101441987d50596019a02cc2cb0012070416880bd056e019c3ea883300b1019e00481c105a20b54580860d1a1206c40068a9d0a8600ac1ab405980b22a2c55d895707862b9a02cc1ff0546019c1e19374808f0b541688a8100c22b1c0238ac91076168c45c8fcf172e0b2c5494047a50202f2018c047001a00c400482d100ae18343ee88c500b22ab441d8a7c80b300240e08581056e) (ReplayFast.packedGroup 6 0x38942bf82890e5e087406b86db08b1006600a800d801a004e15f80be801b0ffc05b8793066e00bc0068201003100360048f1a8017002405b800d0026076c013800b04ee0afc11f876506bd002e81e800a804f002c81e80b7002606dc00681db04ee0afc338823f0eca006600480b70f2640ac81a8f308027002c28f812f01ae40f42ca80dd23421da40048099000a026c1c08101049a092c1729307265a474c030400d8836002e0028009016e002c13e800d014202e424580130676094a009c0a7000a002404d8142801b04a416280b70042077c004843f0086003408f400b8016004c11f82490eca0072009c129000a00241c0809b049a0774009801903be0cdc0fd801a8033004c0048381000a026c12681dd014e050c19b8309025201540244013801200141c0809b0496093401381dd0252006400e833707fa001c00980c101e207b405f800f107619c415f88c10eb21ffc44e9135037213941278843088a00ea00cc1e1001210fc19b81df003207f48c581e48033002421f833703be00bc3da800d91963f44096400b84fa005400e837f0012077c002809b06b2236c0068019049a002c05990fa80330dfc002800901360d6403f824d009a2362006c0050012026c06f4005801a09f400c841b006204a40158005044202dc010802d02420a8c3358671018a02fa018c02b006200340b981e0803300c400e800d005604cc00a813b02ea0062015c02b0a1e00c400e8765000a08b4115800d0aae005411f813b02ea052c6a2402b800a08841158009083a1cb40154031801200c47108031000a08240068009016e01041018039041e0c22020c03105ba0014110822b0e5a3f140504031800a082401880410612013c029c0091cc5013e1848039000a08b4115800d001202dc3c980bd0451010681e8031000a0884115800d0252155c050833710ee00b2018c0b70062013c0208020809f0c940028209045a08ac0068009017a3fbc058404180621d84393872d064a04a4002822d04560034004923902f206cc08c8041222205441518225009e19ac4914031801a09f200bc1771c2d00460048215021a0072006c00d000a0824006836d05fa001400b822d0cba117c014865b00de19340048509116e0bcc19c82190176042c00880ed094a02bc029803120b640f407280a680a712b48aa84450e72074c28690d50cd100c6004836d05e6042c00884d9116e0bc402e866b00a60c24018405380120c9421f81290582014a02ec0610b2a16340a6821702a9005e006836d0136002408084010335003600288b700fe043c039855f000a019c1bf863d00d21cb403f8073116e41b4110802b0cba00241168101063e03a400b8413009e017419b802d0d9a0032034d1fd00cf0014033820b02d601a40bd810f116d01a6002822b1205019e002822b045a18f431f906c800b019c00280090482026c034827d015648f481e81290562054c08681f5000e0cdc335816e80d3001404982390112019c32d824100d200741e880c70012195c20e809d0e5a1c9c173867880d3026c05b813f010e04a47f78793066e155c43b826b0059019e0348761000a090404d808f0156024c00480b700ce03e41294067800a090404d808f0156024c00480c902da1c5403382e5265d03260478069000a026c4e59127034e0b8c064839907f20c24262816681930014120809b011e02ac32b865b047202dc19f811d0e4a049403381270a3e0f8a055c70f07f600540558342811f01a4002809b0cae090432d8009011e00743b28015047e056c09d8175061238d41fe82ad17ee086a047c76100d301a420d800504821c9c03480c90e5a022404d86570cb6002405b8793002a12240ba808f06120ab4173854107fa032c06d408f8012023c032828481b71c9c39680b70bbe4714361808518c9032e00282410e4e01a4064809b016e1e4c00a81750276069432b865b07360eac0658ba5026638c2065c009055a0c2471340c9813602dc1a183250f260fec00a80ab867e0b8c89340698e4e0014120800900d202841f98355067d028605b80b90f2501a6094872d000a026c120823903c201a42ab811b005605cc05b8247036d01a6002809b04fa001404d82410e4e04a411c872d00d202840f080b702ee02ac01080bf0ce2099c11740ab92263862050c009011e0782034c06902ea41ac18d90bf0255011e05b87930012011c052800680cf002405b82528093007400a80a702520cdc00782c6803338c43998e46801f001c14581c8800b012400c80050e66003c184803980123ca2007c337000a00641a480390cd6003c09480070b06029416b400f8c1e08dc0074039846e031200cc005003208dc06280b700720082024c37d000900e605f8005003219c47d18733000900663078009046e00641fe8039041a0ab406c82db0e661cc48504039801202dc14485df055900663078009016e0064822867d0cc6493c01c401980320df400e40198fc24b32002c0190092002412180050c1e195c033828104f209fc0f4810105ca19d433c8385258e0ff400e4067801202dc84890df0bbe198c1568039911a007200cc0490012090c00280b70032197401c828104a500e634980b70f2600240858101237e12b405080ff01e6057c343815c8033012401c927d003100e6024800904860014184836f0cba00542f880670216))) (q (q (ReplayFast.packedGroup 6 0x1a5c01182410136003400a89cb091208b4004916923ee327c000807d00ca0cac054805500c2100c1348af68003000c0098019006245541208021002200b4816801513961a5c00491f7193e184c04d822d07660f9431b823922d241c40428441016a02240df8137018a008c00680571d3e398c0008269004a2bf2001c013002a00c44e580130136003400a84890042006c00787270e66034c01a800300ae3a3c2648e88806b004c00a8489004200240ea86a700c900c600c8013010a00c42b1915900421cb400d403389de0442009c0210012004c0844025947e02440d78af08027006401080ad0022004c18781590066006c00487330e5a0e3c8ac800d0ba600d200cc0210032009402c4019806e008401e80192296019a01bc0ef006d006600c803d80420124012c01100250066035914b003200942658f54804b00840358239003201a402f8165004a00f400d872d0e4e1ccc0f18f7f039a012a00cc0190042002478b8f5900d6026c006806904723b1c0398f6b0a66084400d80331d1e1c9c007800b01ae0172039c019229601aa00cc02100d6012422e802100123c5c7c28641003101be0c48e8e80d7038c037404f8042013a034c02100d223cc034806b032a01cc35f8eec80e7038c034914b00df00840a7406b80d21afc77040698042012402c8069045a3b82034c069004201640248165045a3b9a034c02100b201241168eea80cf374c6eb81651bb1004e01080090026009c04b40619ef201761a9805680b3016402e8d7b02ca35fa02ec059031e06ec7aa4055a6a60c9c1948e4480a31abc0ab404f8e66006a026cf991f1205c47bd404b9e7e3d140b28f36809301247ac8f5502e23d6a024c0491ed605a47c2404982ca06547bb40259d8e05947624003804a000a023c0fd0005010e9408002808304c4001403f83a2000a01dc075000500e64168002806f03d40014033866a000a018c0d1000500be8178002805b497c001402b91ca000a014c8a90005009e2d380028043139c001401b8b92000a009c5c3000500462c38002801b08a40018011001a07cc00980110ad2000c7e389ee8027000c0118021079a2844008801b0026139c0e28027140a3f043558e90804f4bfc42b8a04804747e400140218722283a00ec0c30211006e009809f002d00663528f888027004411f86851d36000c124823f0eca004431b9071065e03642b440118026197400880168027000c148800309ce0024008810b01b2092400c800309ce002404b80228023027c00180150022139c004914d003600840a381450d561a9400182490022139c2c38009141600747b78f711eea497c11f838d0cc2347c34b902b205a41c41448f73051e088c06c86f90dee3b94083882701c6127c009401b800600548a682490022139c00d866b004600747b6824104723cf476380c5080609a450b40238006004427380090041006e0018015229a0044273800900360086786801d86a6282a00dc003001200fc00a914d0022139c50583531eda3dbc00d89ff10821a247b8401b800600548a684e70022282c1a98f6d005201ec2c38009003610cc02584b9010a12a403c81071096038c172905309e600cc2ba86850b52284200dc003003603bc07a401b800609242738009020e036400cc5731409004e17b8a048023004400980178006139c004810b02120c3c068808300e2169c25c918900ed00561488002802719740e2400d800624fc34b84e7001239a474a8eaf001e00340858011813e0712007c7910005003606c80508017028c001400780d64622002c14b1ae5000e00380052516000a002c01b016e0084006828d001e001401680070836000c1e8800b02fa002406a8192801f00140168007083604a4006800b0f1e06643e940078006002c0be8007207a155a003c007001a011c006829b003a0cdc0028003001605f405b808d019a008a006c0050006002c00689530172005419b914501d50036001800912c2000c0078257002a00241fe8141001605f40028175016e00442ab800d02a61ca405481eb03e21bf40e54011a07a000a007c015001e029400880050006002c0be80f6802302dc188800500160a1c003400f801605f40ba813b0012389a006c01700150016001800901b2401c1d28fc9001a000c005817d001202dc002801d0f26083c1014005801605f400183d7037a002406c90070756079c0068005001e050c1bb8015013e09149c090550245003e001820f0171003626780110007000c003800f0026009c006800b02fa001400480b700860fd41be802f0f0e48fc00a87cf073a04ec0ba80190282392c7248e3b0d4a1abc01b8e4d1c7e05a40c88f1d274235f2007c00d001e010c015802f805e02fa007c0130252000c005817d016e2b1c0cf855702ce0284007402f802604a405b802103c2462c017402b801605f43c3801502b5004e20d8012804f02dc1694019801a000c005817d0206010c09540138006001a006c003000e02fc05b841b0252008441d88b91f9e18c41c340038032000c009800b017e0ef419b8163001a04a40f0801b069e09448648027106500361ff800d017202fc00c80030026002c00d8251004e20cc28780e0804f19c4136850f0059006600681130026002c0be801902b605d409d80bf0516002405b802103c207dc0b18671069e0bfc067812901f6) (ReplayFast.packedGroup 4 0x8e010801b000200a44748d1f00121c9c09a401980320024010807b0216000425c8082803300640088021001a006c399814a803301ec00080158006010401080090212042c036800309724b9a000c021001200041c4400f8042002408482250215002e00580210032008c00980628017008c00c8021001e002c0128f448017000c04a808b0022008487f80270072016c005400f801e0052012c02100de3802011c0030042013c04f830e802b00846c0400f8042003c03d804f061d003e008800d002a0084011818d001e383a011c021002a38bc007c07b00420024084810b0ba6003a00ac015003300440064015804206047474013813e000a008c381001200ec001400b8066002a000c65d0001003e0078df9031a37a2007c187031639c2001c013002a453400080190042002400184b9001e3dac0288f0e801f00040108013002a453400180ef020a006425c800f09963e12007c021001205c478b86ab1f0d000e0048001004200640098045007e011c0158107003600548a6809b001e0034001805d1ed63c3c3578f768007004c010801b071a010c00a914d0002006481e851f1e3a052412a804c800300640098011010a00840018637005a41c4816844101de004c001863700320084008802d20e202148168031011206fc09b8239018a)) (q (ReplayFast.packedGroup 2 0x6010802f001600043f08e988017014c00e86af0015007600a80190042001c0128d530102008a003c0210012001c00e40258d5e014a011c023002a415c0048037055d008e001809f0032000401080090212354c01180711aa213246ac8841061d008e0108009021247c4085401580060004011809f0029) (q (ReplayFast.packedGroup 1 0x6c39980bd001e0da400286a7003d0016008800d0026003c002400b8026005a000c0010016005400c80030042002404f81091aa635646ab87e30fcd) (ReplayFast.packedGroup 0 0x180410026000400380210a7d0006009800100220084004800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29997 : (runProg 6 (evenMask 217) (s29997,get4 s29997 0) p29997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),(R (R Z4924 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1620,(R (R Z6266 u44 44) u108 108),Z1620,Z1620⟩,⟨(R u49 Z2526 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3762,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1140,(R (R Z5211 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1847,Z6456,Z1847,Z1847⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4122 u15 15) u79 79),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1329,Z5462,Z1329,Z1329⟩,⟨Z2156,Z6616,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z7641,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z570,Z4364,Z570,Z570⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6020,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2336 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),Z4974,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1659,(R Z6304 u80 80),Z1659,Z1659⟩,⟨(R u113 Z2558 113),Z7323,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3843,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1175,(R (R Z5235 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6488,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2844 56),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z471,(R (R Z4193 u15 15) u79 79),Z471,Z471⟩,⟨Z1360,Z5567,Z1360,Z1360⟩,⟨Z2204,Z6656,Z2204,Z2204⟩,⟨Z3051,(R (R Z7668 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z6086,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6941 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3331,(R (R Z7825 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R (R Z5059 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1755 102),(R (R Z6376 u44 44) u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2613 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3877,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5261 u15 15) u79 79),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u102 Z1974 102),Z6534,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2933 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,(R (R Z4212 u15 15) u79 79),Z499,Z499⟩,⟨Z1409,Z5701,Z1409,Z1409⟩,⟨Z2241,(R (R Z6757 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7699,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z789,Z4548,Z789,Z789⟩,⟨(R u29 Z1504 29),Z6138,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2475,(R Z7035 u64 64),Z2475,Z2475⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5113,Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z6426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7426 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4056 u15 15) u79 79),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1287 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),(R (R Z6574 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2983 124),(R (R Z7590 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z536,(R (R Z4248 u15 15) u79 79),Z536,Z536⟩,⟨(R u124 Z1443 124),(R Z5972 u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6809,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,(R (R Z7751 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z905 u20 20),Z4686,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1536 93),Z6210,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z967 84),(R (R Z4930 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1629 u64 64),Z6276,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2530 49),(R Z7296 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3767,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1145,(R (R Z5217 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1854,Z6464,Z1854,Z1854⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4132,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1342,Z5489,Z1342,Z1342⟩,⟨Z2161,(R (R Z6630 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u124 Z3029 124),Z7646,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z577,Z4374,Z577,Z577⟩,⟨(R u29 Z1471 29),(R Z6042 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,(R (R Z7799 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z35,Z35⟩,⟨(R u84 Z1023 84),Z4989,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6316 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z7338,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3852,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1193,(R (R Z5241 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u102 Z1956 102),Z6496,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2852 56),(R Z7479 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z477,(R (R Z4198 u15 15) u79 79),Z477,Z477⟩,⟨Z1369,Z5580,Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z6666,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3085 124),(R (R (R Z7672 u44 44) u64 64) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4476,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z6102,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),(R Z6970 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),(R (R Z5063 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u39 Z1770 39),(R Z6397 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),(R Z7387 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3881,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u84 Z1232 84),(R (R Z5267 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1983 39),(R (R Z6544 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2953,(R (R Z7546 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z503,(R (R Z4226 u15 15) u79 79),Z503,Z503⟩,⟨Z1413,Z5738,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6770,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7713 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z4568,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u29 Z1508 29),Z6150,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7088 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z5133,Z1108,Z1108⟩,⟨Z1822,Z6434,Z1822,Z1822⟩,⟨Z2731,(R Z7430 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z329 72),Z4072,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1307,Z5421,Z1307,Z1307⟩,⟨(R u72 Z2074 72),Z6582,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2987 124),(R Z7604 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z547,Z4314,Z547,Z547⟩,⟨(R u84 Z1447 84),Z5988,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2321 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3233 u64 64),(R Z7767 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4704,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),Z6220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R Z7194 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),(R (R Z4936 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1645,Z6288,Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3794,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1149,(R (R Z5223 u15 15) u79 79),Z1149,Z1149⟩,⟨(R Z1865 u108 108),Z6472,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7462 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5501,Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R (R Z6638 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3033 124),Z7654,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z593,Z4402,Z593,Z593⟩,⟨(R u29 Z1475 29),Z6062,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),Z6878,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3309 124),Z7803,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),Z5002,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,(R (R Z5247 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u102 Z1964 102),(R (R Z6506 u44 44) u108 108),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7494 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z488,(R (R Z4202 u15 15) u79 79),Z488,Z488⟩,⟨Z1380,Z5607,Z1380,Z1380⟩,⟨Z2233,Z6678,Z2233,Z2233⟩,⟨(R u124 Z3093 124),(R Z7681 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z694,Z4506,Z694,Z694⟩,⟨(R u93 Z1496 93),Z6118,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2450,(R (R Z7002 u44 44) u108 108),Z2450,Z2450⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1785,Z6410,Z1785,Z1785⟩,⟨(R u56 Z2640 56),(R Z7400 u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R (R Z5275 u15 15) u79 79),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u39 Z1998 39),Z6552,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2969 u60 60),(R (R Z7550 u44 44) u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z508,(R (R Z4231 u15 15) u79 79),Z508,Z508⟩,⟨Z1425,Z5845,Z1425,Z1425⟩,⟨(R u45 Z2305 45),(R Z6784 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3180 u64 64),Z7723,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4651,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R Z6168 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R (R Z7111 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1117,Z5146,Z1117,Z1117⟩,⟨Z1830,Z6444,Z1830,Z1830⟩,⟨(R u56 Z2749 56),(R Z7436 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4096,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1316,Z5437,Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z6594,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R (R Z7615 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R Z559 u79 79),Z4326,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1451,(R (R Z6001 u44 44) u108 108),Z1451,Z1451⟩,⟨(R u109 Z2325 109),Z6830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z7772,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z925 84),Z4906,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1568 29),Z6244,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z7199 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z4960,Z988,Z988⟩,⟨(R Z1655 u80 80),(R Z6300 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),Z7307,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3826,Z182,Z182⟩,⟨Z1158,(R (R Z5229 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1869 u108 108),Z6478,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7468 u44 44) u80 80) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨Z1356,Z5527,Z1356,Z1356⟩,⟨Z2187,(R (R Z6648 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3038,Z7661,Z3038,Z3038⟩⟩,⟨⟨(R Z615 u108 108),Z4428,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6900 u64 64),Z2382,Z2382⟩,⟨Z3319,(R (R Z7819 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),Z5010,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1736,Z6354,Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z264,Z3873,Z264,Z264⟩,⟨Z1203,(R (R Z5253 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u102 Z1969 102),Z6518,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2895 49),(R (R Z7515 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R (R Z4207 u15 15) u79 79),Z495,Z495⟩,⟨Z1403,Z5671,Z1403,Z1403⟩,⟨(R Z2237 u108 108),Z6696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7691,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4532,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z6128,Z1500,Z1500⟩,⟨(R Z2459 u64 64),(R (R Z7018 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3368⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5097,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),Z6418,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2668 124),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4050,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u29 Z1255 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6564,Z2030,Z2030⟩,⟨(R u124 Z2975 124),(R (R Z7571 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z512,(R (R Z4235 u15 15) u79 79),Z512,Z512⟩,⟨(R (R Z1439 u20 20) u60 60),Z5938,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R Z6789 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,(R (R Z7741 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z6198,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3455⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z1128,Z5186,Z1128,Z1128⟩,⟨(R Z1839 u44 44),Z6449,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u102 Z2779 102),(R Z7441 u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u72 Z391 72),Z4114,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1322,Z5449,Z1322,Z1322⟩,⟨(R u109 Z2128 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,Z7634,Z3018,Z3018⟩⟩,⟨⟨(R Z563 u79 79),Z4346,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 Z1455 124),Z6008,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),(R Z6838 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,(R (R Z7777 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z934,Z4916,Z934,Z934⟩,⟨(R u93 Z1590 93),Z6256,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7240,Z2522,Z2522⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z958 u20 20),(R (R Z4925 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1623,(R (R Z6268 u44 44) u108 108),Z1623,Z1623⟩,⟨(R u49 Z2527 49),(R (R Z7273 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3763,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1142,(R (R Z5212 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1848,Z6458,Z1848,Z1848⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7447 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4123 u15 15) u79 79),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1330,Z5463,Z1330,Z1330⟩,⟨(R Z2157 u44 44),Z6618,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3024 u60 60),(R Z7642 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z571,Z4366,Z571,Z571⟩,⟨(R u29 Z1468 29),Z6024,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3291 124),(R Z7793 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),Z4977,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6310 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R (R Z7325 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z1181,(R (R Z5236 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6489 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 Z2846 56),(R Z7474 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z472,(R (R Z4194 u15 15) u79 79),Z472,Z472⟩,⟨Z1362,Z5570,Z1362,Z1362⟩,⟨Z2209,Z6658,Z2209,Z2209⟩,⟨(R u124 Z3079 124),(R (R Z7669 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4462,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z6092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R (R Z6945 u64 64) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1036 84),(R (R Z5060 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u102 Z1756 102),Z6378,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2614 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3878,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u84 Z1228 84),(R (R Z5262 u15 15) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u102 Z1975 102),Z6536,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2942,(R Z7530 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R Z4214 u15 15) u79 79),Z500,Z500⟩,⟨Z1410,Z5716,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6760,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7704 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z790,Z4550,Z790,Z790⟩,⟨(R u29 Z1505 29),(R (R Z6142 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7074 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z5122,Z1101,Z1101⟩,⟨Z1818,Z6428,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4062,Z300,Z300⟩,⟨(R u93 Z1292 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2067 102),(R (R Z6576 u44 44) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z2984 124),(R Z7596 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z541,(R (R Z4250 u15 15) u79 79),Z541,Z541⟩,⟨(R u84 Z1444 84),Z5976,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),(R Z6817 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R (R Z7752 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z906 u20 20),Z4688,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1552,Z6212,Z1552,Z1552⟩,⟨(R u113 Z2510 113),(R Z7188 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z968 84),(R (R Z4931 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1630 u64 64),Z6278,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2531 49),(R Z7297 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3773,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1146,(R (R Z5220 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1856,(R (R Z6466 u44 44) u108 108),Z1856,Z1856⟩,⟨(R u39 Z2807 39),(R Z7455 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4136,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1347,Z5493,Z1347,Z1347⟩,⟨Z2171,(R (R Z6632 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u124 Z3030 124),(R Z7651 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z579,Z4378,Z579,Z579⟩,⟨(R u29 Z1472 29),Z6046,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3302 124),(R (R Z7800 u44 44) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),Z4991,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6318 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z7341,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z218,Z3854,Z218,Z218⟩,⟨Z1195,(R (R Z5242 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u102 Z1961 102),Z6498,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2853 56),(R Z7480 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z478,(R (R Z4199 u15 15) u79 79),Z478,Z478⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨Z2215,Z6668,Z2215,Z2215⟩,⟨(R u124 Z3087 124),Z7673,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z671,Z4488,Z671,Z671⟩,⟨(R u93 Z1493 93),Z6106,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6973,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,Z7833,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1040 84),(R (R Z5066 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u39 Z1771 39),(R Z6398 u64 64),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2626,(R Z7391 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (R Z5270 u15 15) u79 79),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u39 Z1984 39),Z6546,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2964,(R (R Z7547 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨Z504,(R (R Z4227 u15 15) u79 79),Z504,Z504⟩,⟨Z1414,Z5741,Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7714 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),Z4572,(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R u29 Z1509 29),Z6154,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7091,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z5136,Z1111,Z1111⟩,⟨Z1824,Z6436,Z1824,Z1824⟩,⟨Z2734,(R Z7431 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z332 72),Z4074,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,Z5426,Z1309,Z1309⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,⟨(R u124 Z2988 124),(R (R Z7605 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5990,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2322 109),Z6823,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R (R Z7769 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4708,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),Z6222,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z972 84),Z4952,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1650,(R Z6292 u64 64),Z1650,Z1650⟩,⟨(R u113 Z2551 113),(R Z7301 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3797,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1153,(R (R Z5224 u15 15) u79 79),Z1153,Z1153⟩,⟨(R Z1866 u108 108),Z6473,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2835 u120 120),(R Z7463 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5502,Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R (R Z6640 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3034 124),Z7656,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z594,Z4414,Z594,Z594⟩,⟨(R u29 Z1476 29),Z6066,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6880 u64 64),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3314 u120 120),Z7804,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),Z5005,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,(R Z6334 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z7349,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1199,(R (R Z5248 u15 15) u79 79),Z1199,Z1199⟩,⟨(R u102 Z1966 102),(R (R Z6508 u44 44) u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7500 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4203 u15 15) u79 79),Z489,Z489⟩,⟨Z1381,Z5633,Z1381,Z1381⟩,⟨Z2234,Z6680,Z2234,Z2234⟩,⟨(R u124 Z3096 124),(R Z7684 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z695,Z4510,Z695,Z695⟩,⟨(R u93 Z1497 93),Z6120,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7008 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨(R u29 Z1056 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7404 u44 44) u80 80) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3886,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u72 Z1241 72),(R (R Z5276 u15 15) u79 79),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u39 Z2000 39),Z6554,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2970 u60 60),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z509,(R (R Z4232 u15 15) u79 79),Z509,Z509⟩,⟨(R (R Z1435 u20 20) u60 60),Z5852,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),(R Z6785 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),Z7724,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z6184,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1118,Z5173,Z1118,Z1118⟩,⟨Z1831,(R Z6445 u64 64),Z1831,Z1831⟩,⟨(R u102 Z2768 102),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u72 Z385 72),Z4098,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1317,Z5438,Z1317,Z1317⟩,⟨(R u109 Z2116 109),Z6596,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R (R Z7616 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z560 u79 79),Z4328,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 Z1452 124),(R (R Z6002 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3245,Z7774,Z3245,Z3245⟩⟩,⟨⟨Z926,Z4909,Z926,Z926⟩,⟨(R u93 Z1580 93),Z6246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),Z4961,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1656 u80 80),(R Z6301 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2555 113),Z7309,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3827,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1167,(R (R Z5230 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z6480,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2839 u103 103),(R (R (R Z7470 u44 44) u80 80) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z460,Z4182,Z460,Z460⟩,⟨Z1357,Z5531,Z1357,Z1357⟩,⟨(R Z2188 u108 108),(R (R (R Z6650 u44 44) u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3041,Z7662,Z3041,Z3041⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4432,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z6078,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z6925 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R (R Z7821 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1032 84),Z5037,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1737 u38 38),Z6366,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2604 113),(R Z7369 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3874,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u56 Z1205 56),(R (R Z5256 u15 15) u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1971 102),Z6520,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2902 49),Z7517,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z496,(R (R Z4208 u15 15) u79 79),Z496,Z496⟩,⟨Z1406,Z5688,Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R Z6700 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7696 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4534,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z6130,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7020 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5100,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),Z6420,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7418 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z290,Z4052,Z290,Z290⟩,⟨(R u29 Z1260 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2035 39),(R Z6568 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2976 124),Z7576,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z522,(R (R Z4236 u15 15) u79 79),Z522,Z522⟩,⟨Z1440,Z5939,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R (R Z7748 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4671,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z6202,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1133,(R (R Z5208 u15 15) u79 79),Z1133,Z1133⟩,⟨(R Z1840 u44 44),Z6451,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u102 Z2780 102),(R (R Z7443 u64 64) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u72 Z392 72),Z4116,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1323,Z5457,Z1323,Z1323⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R Z3020 u60 60),(R (R Z7636 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4350,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u84 Z1456 84),Z6010,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2332 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,(R (R Z7778 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z936,Z4919,Z936,Z936⟩,⟨(R u93 Z1592 93),Z6258,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R (R Z7241 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z959 u20 20),(R (R Z4926 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1627,Z6270,Z1627,Z1627⟩,⟨(R u49 Z2528 49),(R (R Z7274 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3764,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1143,(R (R Z5215 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1850,Z6460,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7452 u64 64) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4124 u15 15) u79 79),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1332,Z5466,Z1332,Z1332⟩,⟨(R Z2158 u44 44),Z6622,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3026 124),Z7643,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z573,Z4368,Z573,Z573⟩,⟨(R u29 Z1469 29),Z6030,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3296 124),(R (R Z7797 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),Z4978,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6312 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z7332,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z5237 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6490 u64 64),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 Z2847 56),(R Z7475 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z475,(R (R Z4195 u15 15) u79 79),Z475,Z475⟩,⟨Z1365,Z5572,Z1365,Z1365⟩,⟨(R Z2210 u44 44),Z6660,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3080 124),(R (R Z7670 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z6094,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6958 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3335,(R (R Z7828 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1037 84),(R (R Z5061 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1762,Z6382,Z1762,Z1762⟩,⟨(R u113 Z2615 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3879,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1229,(R (R Z5263 u15 15) u79 79),Z1229,Z1229⟩,⟨(R u102 Z1976 102),Z6538,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2946,(R (R Z7532 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z501,(R (R Z4215 u15 15) u79 79),Z501,Z501⟩,⟨Z1411,Z5733,Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R Z6764 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7705 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z793,Z4551,Z793,Z793⟩,⟨(R u29 Z1506 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7077 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z5125,Z1102,Z1102⟩,⟨Z1819,Z6430,Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R Z7428 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z319 39),Z4064,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1293 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 (R u72 Z2069 72) 102),Z6578,(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R u124 Z2985 124),Z7597,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z542,(R (R Z4251 u15 15) u79 79),Z542,Z542⟩,⟨Z1445,Z5980,Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6819,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z907 u20 20),Z4692,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,Z6214,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z7190 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),(R (R Z4932 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1631 u64 64),Z6280,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2532 49),(R Z7298 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3774,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1147,(R (R Z5221 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1857,(R (R Z6468 u44 44) u108 108),Z1857,Z1857⟩,⟨Z2828,(R (R Z7460 u64 64) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5494,Z1348,Z1348⟩,⟨Z2180,(R (R Z6634 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u124 Z3031 124),Z7652,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z582,Z4382,Z582,Z582⟩,⟨(R u29 Z1473 29),Z6050,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u124 Z3303 124),(R (R Z7801 u44 44) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),Z4997,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7342 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,(R (R Z5245 u15 15) u79 79),Z1196,Z1196⟩,⟨(R u102 Z1962 102),Z6500,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2856 56),(R (R Z7482 u64 64) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z483,(R (R Z4200 u15 15) u79 79),Z483,Z483⟩,⟨Z1374,Z5603,Z1374,Z1374⟩,⟨Z2230,Z6673,Z2230,Z2230⟩,⟨(R u124 Z3089 124),Z7674,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z682,Z4492,Z682,Z682⟩,⟨(R u93 Z1494 93),(R Z6110 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6981 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3351,(R Z7845 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1041 84),(R (R Z5067 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u39 Z1782 39),(R Z6400 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2628,(R Z7394 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u102 Z283 102),Z3883,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u72 Z1235 72),(R (R Z5271 u15 15) u79 79),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z1987 39),Z6548,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2965,(R (R Z7548 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z506,(R (R Z4228 u15 15) u79 79),Z506,Z506⟩,⟨Z1416,Z5745,Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z6775,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,(R (R Z7716 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),Z6156,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5141,Z1114,Z1114⟩,⟨Z1825,Z6440,Z1825,Z1825⟩,⟨(R u56 Z2736 56),(R Z7432 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4078,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1310,Z5432,Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z6586,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R (R Z7612 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z554,Z4318,Z554,Z554⟩,⟨(R u124 Z1449 124),Z5992,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),(R Z6828 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z7770,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4730,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z6228,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7196 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4954,Z979,Z979⟩,⟨(R Z1653 u80 80),(R Z6294 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2552 113),(R Z7303 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3799,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1154,(R (R Z5225 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1867,Z6474,Z1867,Z1867⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7464 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5516,Z1354,Z1354⟩,⟨(R Z2185 u108 108),(R (R Z6644 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7659 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4422,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z6070,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6882 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3317,Z7808,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),Z5006,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1734 u38 38),(R Z6336 u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2591 49),(R Z7352 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1200,(R (R Z5251 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u102 Z1967 102),Z6512,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7501,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z491,(R (R Z4204 u15 15) u79 79),Z491,Z491⟩,⟨Z1383,Z5645,Z1383,Z1383⟩,⟨Z2235,(R Z6688 u64 64),Z2235,Z2235⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7688,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z696,Z4526,Z696,Z696⟩,⟨(R u93 Z1498 93),Z6122,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u44 44),(R (R Z7009 u44 44) u108 108),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1057 29),Z5088,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,Z6414,Z1800,Z1800⟩,⟨(R u124 Z2662 124),(R Z7406 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z287 72),Z3950,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z5292 u15 15) u79 79),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u39 Z2001 39),Z6556,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2972 u60 60),Z7558,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z510,(R (R Z4233 u15 15) u79 79),Z510,Z510⟩,⟨(R (R Z1437 u20 20) u60 60),Z5855,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2308 45),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3182 u64 64),(R (R Z7734 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z6188,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),(R Z7136 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,Z5176,Z1119,Z1119⟩,⟨Z1834,(R Z6446 u64 64),Z1834,Z1834⟩,⟨(R u102 Z2770 102),(R Z7439 u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u72 Z386 72),Z4102,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1319,Z5441,Z1319,Z1319⟩,⟨(R u109 Z2121 109),(R Z6600 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z561 u79 79),Z4330,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u84 Z1453 84),(R (R Z6003 u44 44) u108 108),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2328 109),Z6833,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,(R Z7775 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z927,Z4910,Z927,Z927⟩,⟨(R u93 Z1581 93),Z6248,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z7229,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z4964,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1657 u80 80),(R Z6302 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2556 113),Z7318,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3829,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1170,(R (R Z5233 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1871,Z6484,Z1871,Z1871⟩,⟨(R u56 Z2841 56),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z465,Z4184,Z465,Z465⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨Z2189,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2189,Z2189⟩,⟨Z3042,Z7663,Z3042,Z3042⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4442,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z6082,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6932 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3325,(R (R Z7823 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),Z5049,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u102 Z1749 102),Z6368,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2605 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3875,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u56 Z1210 56),(R (R Z5257 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1972 102),Z6528,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2921 113),Z7520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,(R (R Z4210 u15 15) u79 79),Z497,Z497⟩,⟨Z1407,Z5693,Z1407,Z1407⟩,⟨(R Z2239 u108 108),(R Z6730 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7697,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z6132,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R Z7021 u44 44) u64 64) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5108,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),(R (R Z6422 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7422 u64 64) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4054 u15 15) u79 79),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1281 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6570,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2978,(R Z7577 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z528,(R (R Z4246 u15 15) u79 79),Z528,Z528⟩,⟨(R u84 Z1441 84),Z5954,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),Z6802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R (R Z7749 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z883,Z4672,Z883,Z883⟩,⟨(R u93 Z1534 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3759,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1134,(R (R Z5209 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1841,Z6452,Z1841,Z1841⟩,⟨(R Z2782 u120 120),(R Z7444 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z395 72),Z4118,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1327,Z5458,Z1327,Z1327⟩,⟨Z2144,Z6610,Z2144,Z2144⟩,⟨(R Z3021 u60 60),Z7638,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6012,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2333 45),(R Z6847 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,(R (R Z7779 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z953,(R (R Z4922 u15 15) u79 79),Z953,Z953⟩,⟨(R u93 Z1594 93),Z6260,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z7243,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),(R (R Z4927 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1628 u64 64),Z6272,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3765,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1144,(R (R Z5216 u15 15) u79 79),Z1144,Z1144⟩,⟨Z1851,Z6462,Z1851,Z1851⟩,⟨(R u56 Z2796 56),(R Z7453 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4130,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨(R Z2159 u44 44),Z6624,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3028 124),(R (R Z7645 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z576,Z4370,Z576,Z576⟩,⟨(R u29 Z1470 29),Z6038,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6865 u44 44) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u124 Z3297 124),(R (R Z7798 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),Z4986,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6314 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7336 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3850,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,(R (R Z5240 u15 15) u79 79),Z1191,Z1191⟩,⟨(R u102 Z1951 102),Z6494,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 Z2850 56),(R (R Z7478 u64 64) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z476,(R (R Z4196 u15 15) u79 79),Z476,Z476⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨(R Z2211 u44 44),Z6664,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3083 124),(R (R Z7671 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R Z6098 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R Z6964 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),(R (R Z5062 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3880,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u72 Z1230 72),(R (R Z5266 u15 15) u79 79),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u39 Z1982 39),(R (R Z6542 u44 44) u108 108),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2952,(R (R Z7539 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z502,(R (R Z4216 u15 15) u79 79),Z502,Z502⟩,⟨Z1412,Z5736,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6766,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7712 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z796,Z4564,Z796,Z796⟩,⟨(R u29 Z1507 29),Z6146,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2485 u80 80),(R (R Z7081 u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨Z1821,Z6432,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z7429 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4070,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1299 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6580,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u124 Z2986 124),(R (R Z7598 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z546,(R (R Z4252 u15 15) u79 79),Z546,Z546⟩,⟨(R u124 Z1446 124),Z5984,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),Z6820,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),(R Z7765 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4702,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),Z6218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z7191 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),(R (R Z4935 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1632 u64 64),Z6284,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2549 113),(R Z7299 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3793,Z176,Z176⟩,⟨Z1148,(R (R Z5222 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1860,Z6470,Z1860,Z1860⟩,⟨Z2831,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5498,Z1349,Z1349⟩,⟨Z2182,(R (R Z6636 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u124 Z3032 124),(R (R Z7653 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4384,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1474 29),Z6054,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R Z6877 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3306,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z5000,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z7345,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3856,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1197,(R (R Z5246 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u102 Z1963 102),Z6504,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2859 56),(R (R Z7485 u64 64) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z486,(R (R Z4201 u15 15) u79 79),Z486,Z486⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2232,Z6676,Z2232,Z2232⟩,⟨(R u124 Z3091 124),Z7678,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z692,Z4496,Z692,Z692⟩,⟨(R u93 Z1495 93),Z6114,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z6985 u44 44) u108 108),Z2435,Z2435⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z5068 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u39 Z1783 39),Z6402,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u56 Z2634 56),(R Z7399 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u72 Z284 72),Z3884,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u84 Z1238 84),(R (R Z5272 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z1996 39),Z6550,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2968 u60 60),(R (R Z7549 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z507,(R (R Z4230 u15 15) u79 79),Z507,Z507⟩,⟨Z1419,Z5746,Z1419,Z1419⟩,⟨(R u45 Z2303 45),(R Z6783 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3179 u64 64),(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z6164,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R Z7106 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1116,Z5143,Z1116,Z1116⟩,⟨Z1828,Z6442,Z1828,Z1828⟩,⟨(R u56 Z2745 56),(R (R Z7433 u64 64) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4094,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1311,Z5433,Z1311,Z1311⟩,⟨(R u109 Z2110 109),Z6588,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,(R (R Z7613 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z558,Z4322,Z558,Z558⟩,⟨(R u84 Z1450 84),Z5994,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),Z6829,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z7771,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4904 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1566 29),Z6242,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z7198 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4955,Z980,Z980⟩,⟨Z1654,(R Z6298 u80 80),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1155,(R (R Z5228 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1868 u108 108),Z6476,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7467 u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,⟨Z1355,Z5522,Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R (R Z6646 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3037,(R (R Z7660 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4426,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R (R Z7818 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),Z5007,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1735 u38 38),Z6350,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z255,Z3868,Z255,Z255⟩,⟨Z1201,(R (R Z5252 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u102 Z1968 102),Z6513,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7505 u44 44) u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z492,(R (R Z4206 u15 15) u79 79),Z492,Z492⟩,⟨Z1400,Z5658,Z1400,Z1400⟩,⟨(R Z2236 u108 108),Z6694,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3100 124),(R (R Z7690 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4527,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),Z6126,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7016 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5092,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,Z6416,Z1811,Z1811⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7410 u64 64) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3970,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1254,(R (R Z5293 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u39 Z2002 39),Z6560,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2973 124),Z7567,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z511,(R (R Z4234 u15 15) u79 79),Z511,Z511⟩,⟨(R (R Z1438 u20 20) u60 60),Z5856,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2312 45),(R Z6787 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,(R Z7740 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z6196,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z5185,Z1121,Z1121⟩,⟨Z1837,(R Z6448 u64 64),Z1837,Z1837⟩,⟨(R u102 Z2777 102),(R Z7440 u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u72 Z389 72),Z4104,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1321,Z5443,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R (R Z6602 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,(R Z7626 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z562,Z4332,Z562,Z562⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z6004 u44 44) u108 108),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2329,Z6835,Z2329,Z2329⟩,⟨Z3254,(R (R Z7776 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z929,Z4914,Z929,Z929⟩,⟨(R u93 Z1583 93),Z6254,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z7234,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),Z4968,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1658 u80 80),(R Z6303 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2557 113),Z7320,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3830,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1172,(R (R Z5234 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6486,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2843 56),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z466,Z4188,Z466,Z466⟩,⟨Z1359,Z5541,Z1359,Z1359⟩,⟨Z2203,Z6654,Z2203,Z2203⟩,⟨Z3044,(R (R Z7667 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z618,Z4444,Z618,Z618⟩,⟨(R u93 Z1487 93),Z6084,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6934 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R (R Z7824 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1034 84),(R (R Z5058 u15 15) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u102 Z1751 102),(R (R Z6374 u44 44) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2612 113),(R Z7376 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3876,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u56 Z1216 56),(R (R Z5258 u15 15) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z1973 102),(R Z6531 u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2928 113),(R Z7521 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,(R (R Z4211 u15 15) u79 79),Z498,Z498⟩,⟨Z1408,Z5700,Z1408,Z1408⟩,⟨(R Z2240 u108 108),(R Z6747 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7698 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z722,Z4546,Z722,Z722⟩,⟨(R u29 Z1503 29),Z6134,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,(R Z7030 u64 64),Z2469,Z2469⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5110,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,(R (R Z6424 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u49 Z2687 49),(R Z7423 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4055 u15 15) u79 79),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6572,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2979,(R (R Z7581 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4247 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1442,Z5968,Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z6805 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R (R Z7750 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z900,Z4676,Z900,Z900⟩,⟨(R u93 Z1535 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3761,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1139,(R (R Z5210 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1845,Z6454,Z1845,Z1845⟩,⟨Z2787,(R Z7445 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z398 72),Z4120,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1328,Z5459,Z1328,Z1328⟩,⟨Z2146,Z6614,Z2146,Z2146⟩,⟨(R Z3022 u60 60),Z7640,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z568,Z4362,Z568,Z568⟩,⟨(R u124 Z1458 124),Z6016,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2335 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,(R (R Z7780 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z954,(R (R Z4923 u15 15) u79 79),Z954,Z954⟩,⟨Z1606,Z6262,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29997 ok29997)
