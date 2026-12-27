import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s18019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704904257503260) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 127556637229126) (lf 26940786663461) (lf 26940786663461)) (lf 12544308436063486623812) (lf 3178869)) (node (node (lf 40134926016521) (lf 6443155486) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605713) (lf 7852564549) (lf 107215269134366)) (node (node (lf 26939175837705) (lf 98962489540660) (lf 26939175837705) (lf 26939175837705)) (lf 352283) (lf 3162371) (lf 112163273048140)) (node (node (lf 84122774184073) (lf 82472901722126) (lf 84122774184073) (lf 84122774184073)) (lf 57729796874311) (lf 3391803) (lf 702645111196188696))) (node (node (node (lf 1335443) (lf 864776896133988380) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 16375529588) (lf 57728186064937) (lf 57728186064937)) (lf 47834326425623) (lf 13086818339)) (node (node (lf 756683911430455428) (lf 92365419888680) (lf 756683911430455428) (lf 756683911430455428)) (lf 64325255864341) (lf 13282128667113555558440) (lf 107213658701864)) (node (node (lf 10134659219) (lf 112155958018120) (lf 10134659219) (lf 10134659219)) (lf 499741) (lf 3195149) (lf 702640709794234384)) (node (node (lf 1279055281468424212) (lf 9932505108) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1679437) (lf 3342661) (lf 7084324427007554584600))) (node (node (node (lf 13221568645) (lf 810742494416699422) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 108860241657904) (lf 3154485291) (lf 3154485291)) (lf 12691760790363645214744) (lf 878287699444989976)) (node (node (lf 81000834017446539126980612) (lf 954857684640268332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 101167016493206) (lf 1941737) (lf 6442999854)) (node (node (lf 99516071190661) (lf 639585917098639368) (lf 99516071190661) (lf 99516071190661)) (lf 11806492703664705601584) (lf 3408159) (lf 6641602564839673528336)) (node (node (lf 1351843) (lf 11006246948) (lf 1351843) (lf 1351843)) (lf 129756131000460) (lf 3424597) (lf 7822284261949826400280))) (node (node (node (lf 4764917767) (lf 954862082686615582) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 936857582734803014) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 942183) (lf 107212852936732)) (node (node (lf 25840603766799) (lf 105558888153134) (lf 25840603766799) (lf 25840603766799)) (lf 1515701) (lf 16443416757) (lf 105559559241763)) (node (node (lf 83573018345606) (lf 882780302345797640) (lf 83573018345606) (lf 83573018345606)) (lf 97926681115941660810297348) (lf 3522861) (lf 810727104206766096)) (node (node (lf 125906229469349) (lf 966704) (lf 125906229469349) (lf 125906229469349)) (lf 53331750395921) (lf 3408225) (lf 954848888546902044)))) (node (node (node (node (lf 548883) (lf 918820090991198236) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 13288603718) (lf 26940786663433) (lf 26940786663433)) (lf 119311307415701) (lf 3252619)) (node (node (lf 79791760605864921497911300) (lf 92365419561000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7717953587) (lf 15638241445) (lf 112163272884254)) (node (node (lf 10035389090457605750796) (lf 98962489655348) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1466539) (lf 3326211) (lf 116561319559252)) (node (node (lf 119309428007063) (lf 107761669537806) (lf 119309428007063) (lf 119309428007063)) (lf 57729259986953) (lf 3350935) (lf 810731499300306968))) (node (node (node (lf 1409359877) (lf 85768350007324) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 7969876235535350530084) (lf 92919941079177) (lf 92919941079177)) (lf 12618104419557713788950) (lf 107212047630352)) (node (node (lf 1006739467) (lf 94564442816556) (lf 1006739467) (lf 1006739467)) (lf 93091568025198314593222676) (lf 1908965) (lf 810742495423397932)) (node (node (lf 29139004497941) (lf 954875276960628812) (lf 29139004497941) (lf 29139004497941)) (lf 12685058221) (lf 3522833) (lf 774698303697960976)) (node (node (lf 10537304204) (lf 129752305074196) (lf 10537304204) (lf 10537304204)) (lf 59928820162573) (lf 3375437) (lf 810731499300438040))) (node (node (node (lf 11074183301) (lf 94563771711518) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7969876246530466807864) (lf 1417261) (lf 1417261)) (lf 679963) (lf 107212584632344)) (node (node (lf 95118293082253) (lf 954857684774584364) (lf 95118293082253) (lf 95118293082253)) (lf 11946737814) (lf 15839592656) (lf 918833285130903604)) (node (node (lf 6641530511650192507012) (lf 108860778528776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953551032) (lf 3522847) (lf 7822194185559232315408)) (node (node (lf 1351717) (lf 127554355527716) (lf 1351717) (lf 1351717)) (lf 183623811153990) (lf 3408215) (lf 7822338305145354944536))) (node (node (node (lf 11208302727) (lf 918839882200645662) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 548899) (lf 107212853280796)) (node (node (lf 79174434898054) (lf 6443040814) (lf 79174434898054) (lf 79174434898054)) (lf 1515689) (lf 16443449529) (lf 112163272884296)) (node (node (lf 48929945346069) (lf 8560226073697495678984) (lf 48929945346069) (lf 48929945346069)) (lf 1026937276495052932) (lf 3506479) (lf 864770299735310352)) (node (node (lf 8412526040113757855906) (lf 127555697705016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14027423888) (lf 3514795) (lf 756690502392545308)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 127557845188696) (lf 57727112241161) (lf 57727112241161)) (lf 118761551593620) (lf 3375485)) (node (node (lf 84122371432583) (lf 864783493203755048) (lf 84122371432583) (lf 84122371432583)) (lf 1466515) (lf 16443547845) (lf 13086933022)) (node (node (lf 114908697043081) (lf 105559559307328) (lf 114908697043081) (lf 114908697043081)) (lf 4362575917) (lf 3514795) (lf 6346364587667236257808)) (node (node (lf 828746454143238280) (lf 129751902421006) (lf 828746454143238280) (lf 828746454143238280)) (lf 57730333745221) (lf 3506497) (lf 954846689523646488))) (node (node (node (lf 2483134469) (lf 85768350122012) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7969876236634862157862) (lf 128104447402121) (lf 128104447402121)) (lf 48934106603545) (lf 864770297789153296)) (node (node (lf 1155085) (lf 7822230229749414133804) (lf 1155085) (lf 1155085)) (lf 134702322458773) (lf 7315742797) (lf 918841537910636588)) (node (node (lf 46732801187861) (lf 9932333076) (lf 46732801187861) (lf 46732801187861)) (lf 4362592303) (lf 3211543) (lf 79169669283856)) (node (node (lf 1288046537603203086) (lf 7969732111551181389844) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 12249124496039062568972) (lf 3359055) (lf 83568655450136))) (node (node (node (lf 1006706695) (lf 4832215070) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 891820486949388356) (lf 59926672416805) (lf 59926672416805)) (lf 193520556769360) (lf 107212584845336)) (node (node (lf 112710479093893) (lf 98960878764078) (lf 112710479093893) (lf 112710479093893)) (lf 31339638497305) (lf 7852679253) (lf 105557948653632)) (node (node (lf 17044108140563) (lf 9127772168) (lf 17044108140563) (lf 17044108140563)) (lf 565315) (lf 3260709) (lf 864770297587679248)) (node (node (lf 88253503491431971867082756) (lf 107763280150566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1712209) (lf 3359067) (lf 83569326866456))) (node (node (node (lf 13355835527) (lf 112155286896670) (lf 13355835527) (lf 13355835527)) (lf 26941189365801) (lf 133056209371298) (lf 107212853395484)) (node (node (lf 9664848006) (lf 116554675683374) (lf 9664848006) (lf 9664848006)) (lf 12416622745) (lf 16376332472) (lf 13086933064)) (node (node (lf 31337759285257) (lf 134149814779916) (lf 31337759285257) (lf 31337759285257)) (lf 1630402) (lf 3375413) (lf 918813495263854608)) (node (node (lf 1368103) (lf 118760409858116) (lf 1368103) (lf 1368103)) (lf 102158438002440724053245970) (lf 3211625) (lf 756690505747988508)))) (node (node (node (node (lf 1335431) (lf 810733701276532764) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 15570223208) (lf 31338833158153) (lf 31338833158153)) (lf 65426915254343) (lf 3473789)) (node (node (lf 92919001325701) (lf 92365419773992) (lf 92919001325701) (lf 92919001325701)) (lf 64325255864371) (lf 7047274535) (lf 107213658374184)) (node (node (lf 114358941237388) (lf 954868679890862144) (lf 114358941237388) (lf 114358941237388)) (lf 4094074909) (lf 3260681) (lf 7822104113566684741648)) (node (node (lf 972878684850651272) (lf 738668407435853838) (lf 972878684850651272) (lf 972878684850651272)) (lf 57729796874249) (lf 3195205) (lf 756688305114120216))) (node (node (node (lf 4630814725) (lf 954855485616750622) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 972885277557686320) (lf 128105521160329) (lf 128105521160329)) (lf 53332287332425) (lf 107212048089104)) (node (node (lf 42333143965709) (lf 7527136367765052981292) (lf 42333143965709) (lf 42333143965709)) (lf 9002839869819446395028) (lf 15906676941) (lf 98959536537635)) (node (node (lf 117108525670547) (lf 966683) (lf 117108525670547) (lf 117108525670547)) (lf 70922862534705) (lf 3440925) (lf 79171279896592)) (node (node (lf 303139) (lf 108861718052886) (lf 303139) (lf 303139)) (lf 129756332400836) (lf 3244369) (lf 7527082313574408159256))) (node (node (node (lf 1543626759) (lf 6442827806) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 8707836088069808390212) (lf 130303739076749) (lf 130303739076749)) (lf 843877) (lf 83568655622168)) (node (node (lf 7527046280383705464964) (lf 98962489376814) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11511056563710483300376) (lf 16443662549) (lf 954868679756505152)) (node (node (lf 10256524826167014998022) (lf 1044909887320358920) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1614019) (lf 3211559) (lf 79171280027664)) (node (node (lf 88255274414894044026257412) (lf 13288128560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6510223433) (lf 3490139) (lf 810733698323562524))) (node (node (node (lf 1122313) (lf 954875276826345502) (lf 1122313) (lf 1122313)) (lf 26941189333009) (lf 7047258149) (lf 94562496643102)) (node (node (lf 44531361898509) (lf 7822284277342989189172) (lf 44531361898509) (lf 44531361898509)) (lf 516157) (lf 208915800162364) (lf 112155958018083)) (node (node (lf 10330428896601853558792) (lf 7305793435686459179020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 48933166964805) (lf 3178809) (lf 6346382606463792283672)) (node (node (lf 10847144904496058220550) (lf 13154304068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 64327403610181) (lf 3195245) (lf 774704902646890524))))) (node (node (node (node (node (lf 548869) (lf 810733698323693596) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 129755660517446) (lf 22542605918217) (lf 22542605918217)) (lf 12544182333624451366932) (lf 3195253)) (node (node (lf 40134926082057) (lf 774711501327269928) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 7852564517) (lf 4832387102)) (node (node (lf 44531361882121) (lf 918833285802065972) (lf 44531361882121) (lf 44531361882121)) (lf 11584834534455200006170) (lf 3187075) (lf 116554004594755)) (node (node (lf 119307280507029) (lf 6789077437138304417806) (lf 119307280507029) (lf 119307280507029)) (lf 44535120453641) (lf 3473723) (lf 756688302966554648))) (node (node (node (lf 1597587) (lf 864776896805077020) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 16375611508) (lf 57727649128457) (lf 57727649128457)) (lf 65426781003799) (lf 13087014947)) (node (node (lf 756688309476966532) (lf 810742494416715820) (lf 756688309476966532) (lf 756688309476966532)) (lf 64324987297813) (lf 13282128667113555558440) (lf 92369916264488)) (node (node (lf 1220629) (lf 116554004594760) (lf 1220629) (lf 1220629)) (lf 12953559221) (lf 3244301) (lf 7084252365015470014480)) (node (node (lf 1279055281468424204) (lf 101165002326036) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 59928551710733) (lf 3162439) (lf 774702703623634968))) (node (node (node (lf 10000375941) (lf 864785690750451742) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 972891874627551280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12691792317210304249880) (lf 83567380250648)) (node (node (lf 86321394720907) (lf 94563771940908) (lf 86321394720907) (lf 86321394720907)) (lf 12349489318) (lf 1941713) (lf 13087014958)) (node (node (lf 117110136316053) (lf 9127198728) (lf 117110136316053) (lf 117110136316053)) (lf 11806492703664705568816) (lf 3440927) (lf 7084324422609508073488)) (node (node (lf 1368227) (lf 107763145932836) (lf 1368227) (lf 1368227)) (lf 5436432455) (lf 3490133) (lf 864774697110732824))) (node (node (node (lf 4765048839) (lf 98961818288158) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 1044943973791891526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 843843) (lf 878294296783290396)) (node (node (lf 2080514063) (lf 105559559241774) (lf 2080514063) (lf 2080514063)) (lf 12953526425) (lf 1103514964915290292) (lf 105564055797824)) (node (node (lf 1253401) (lf 7674737322161552801800) (lf 1253401) (lf 1253401)) (lf 117111747289221) (lf 3359023) (lf 864770298124697616)) (node (node (lf 99517413499013) (lf 1048624) (lf 99517413499013) (lf 99517413499013)) (lf 53331750363153) (lf 3440993) (lf 85767678574620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888547033116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 118761215164496) (lf 57727649128487) (lf 57727649128487)) (lf 134704738771093) (lf 3449251)) (node (node (lf 79791760605869319544422404) (lf 810740298346299432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11289920812058490978322) (lf 16443613413) (lf 116553870237726)) (node (node (lf 10035389090457605750792) (lf 918839882200711232) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12617924778) (lf 3350935) (lf 6443155523)) (node (node (lf 101715094446217) (lf 108861181181966) (lf 101715094446217) (lf 101715094446217)) (lf 48933703852101) (lf 3375425) (lf 864774695634059288))) (node (node (node (lf 2483101701) (lf 918820091662532636) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8560262117887677497380) (lf 128104447402149) (lf 128104447402149)) (lf 1777753) (lf 774698305241579536)) (node (node (lf 2885804043) (lf 7084360466799689891884) (lf 2885804043) (lf 2885804043)) (lf 134702322573477) (lf 15638241449) (lf 878300894926897196)) (node (node (lf 46731190542357) (lf 954875277631717452) (lf 46731190542357) (lf 46731190542357)) (lf 12685058205) (lf 3195157) (lf 79167924453392)) (node (node (lf 12617752724) (lf 134150351650836) (lf 12617752724) (lf 12617752724)) (lf 59928551661581) (lf 3391821) (lf 864774695634190360))) (node (node (node (lf 13221666949) (lf 94564442800158) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 7969930289725995352120) (lf 59926672416811) (lf 59926672416811)) (lf 190221015138330) (lf 878300893584719896)) (node (node (lf 112710479126669) (lf 954857685445673004) (lf 112710479126669) (lf 112710479126669)) (lf 1515577) (lf 16443662515) (lf 98961818411060)) (node (node (lf 7822122132367603810436) (lf 118756383326216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1581244) (lf 3178789) (lf 774698306516647952)) (node (node (lf 29140078370853) (lf 11006820388) (lf 29140078370853) (lf 29140078370853)) (lf 1504246260973486094) (lf 3424599) (lf 918817892639277080))) (node (node (node (lf 13355786375) (lf 954868679756480542) (lf 13355786375) (lf 13355786375)) (lf 91276186993368266130636814) (lf 106994141370981130044981282) (lf 918841536836894748)) (node (node (lf 79174434898054) (lf 954875276826345518) (lf 79174434898054) (lf 79174434898054)) (lf 1515673) (lf 15638143161) (lf 116553870278723)) (node (node (lf 31337759301641) (lf 1044909888931430408) (lf 31337759301641) (lf 31337759301641)) (lf 1630279) (lf 3522863) (lf 79170609152016)) (node (node (lf 8412490009117514285188) (lf 12348997688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5839167571) (lf 3539297) (lf 6641584557038233780252)))) (node (node (node (node (lf 1597573) (lf 810733699665920028) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 14496481368) (lf 31339370061861) (lf 31339370061861)) (lf 134154915848340) (lf 3391869)) (node (node (lf 92918464454791) (lf 864783493874843688) (lf 92918464454791) (lf 92918464454791)) (lf 1990835) (lf 16443547813) (lf 6442999838)) (node (node (lf 79724123619464) (lf 7822338327135587500096) (lf 79724123619464) (lf 79724123619464)) (lf 4362575901) (lf 3547567) (lf 684626311284719632)) (node (node (lf 972878684850667668) (lf 134149948997646) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933166948361) (lf 3522881) (lf 83568655319064))) (node (node (node (lf 4630618117) (lf 774711497837576222) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 7969930279830390702118) (lf 101716168319113) (lf 101716168319113)) (lf 53332287348809) (lf 878307490117713936)) (node (node (lf 42333143932939) (lf 810742496698466348) (lf 42333143932939) (lf 42333143932939)) (lf 6936804533563976614036) (lf 7315693645) (lf 94568939520044)) (node (node (lf 83418980840614172431630340) (lf 13153894427) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4362592287) (lf 3424537) (lf 918813493921300496)) (node (node (lf 1288063580369010710) (lf 8560027921910960783380) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 130306155323589) (lf 3408207) (lf 83569326538776))) (node (node (node (lf 1543577607) (lf 112155286683678) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 7969930296323065118788) (lf 59926672416781) (lf 59926672416781)) (lf 193522637217880) (lf 918817891968114712)) (node (node (lf 112711552966797) (lf 918833285130780718) (lf 112711552966797) (lf 112711552966797)) (lf 35737953443865) (lf 7852679221) (lf 107215269199936)) (node (node (lf 17044108140551) (lf 7231871349203642138632) (lf 17044108140551) (lf 17044108140551)) (lf 581699) (lf 3309861) (lf 79169669414928)) (node (node (lf 88255274414894044227608610) (lf 11141038118) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 5436448841) (lf 3391835) (lf 756690501989810204))) (node (node (node (lf 11208417415) (lf 116553870278686) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 7315726437) (lf 85768349966364)) (node (node (lf 9597698182) (lf 6443155502) (lf 9597698182) (lf 9597698182)) (lf 12953526441) (lf 134155989614776) (lf 6443040835)) (node (node (lf 48929945329673) (lf 9396207628) (lf 48929945329673) (lf 48929945329673)) (lf 13356253318) (lf 3424565) (lf 954842292282884112)) (node (node (lf 56627600613383) (lf 127556503011396) (lf 56627600613383) (lf 56627600613383)) (lf 1744981) (lf 3260777) (lf 774704900902060060)))) (node (node (node (node (lf 1597575) (lf 864776895194464284) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 15570305128) (lf 57728185999397) (lf 57728185999397)) (lf 48934106488855) (lf 3506557)) (node (node (lf 92919001391241) (lf 918826688732299304) (lf 92919001391241) (lf 92919001391241)) (lf 64324987412501) (lf 6912794663) (lf 878307491728326696)) (node (node (lf 114358941237384) (lf 954868680561950784) (lf 114358941237384) (lf 114358941237384)) (lf 499765) (lf 3293449) (lf 684626313969074192)) (node (node (lf 237595) (lf 747675606690611214) (lf 237595) (lf 237595)) (lf 57730333745161) (lf 3227973) (lf 756688306053644312))) (node (node (node (lf 9463472261) (lf 92364748423198) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468516) (lf 1044942872669356080) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 53332287332377) (lf 79171280199696)) (node (node (lf 42334217707533) (lf 7822284272944942678060) (lf 42334217707533) (lf 42334217707533)) (lf 9002857884217955877012) (lf 15906676909) (lf 107215269134382)) (node (node (lf 86321931657349) (lf 1048603) (lf 86321931657349) (lf 86321931657349)) (lf 11806208975238779568176) (lf 3490077) (lf 756683907067609104)) (node (node (lf 319523) (lf 118757322850326) (lf 319523) (lf 319523)) (lf 114362968211596) (lf 3342675) (lf 810731502253277208))) (node (node (node (lf 2617368583) (lf 864790088797028382) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 1044942874280263748) (lf 846771849111306380) (lf 846771849111306380)) (lf 827459) (lf 83569326710808)) (node (node (lf 7527046286980976582794) (lf 105557948629038) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12953526453) (lf 16443662517) (lf 954870336271843392)) (node (node (lf 10256777027746147745798) (lf 7305793433487435923464) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1630403) (lf 3227943) (lf 7084360451406527102992)) (node (node (lf 99517413531813) (lf 15570108464) (lf 99517413531813) (lf 99517413531813)) (lf 5436416017) (lf 3539291) (lf 864776894657314844))) (node (node (node (lf 22541666164743) (lf 112155958018078) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622097) (lf 7852630117) (lf 13086605342)) (node (node (lf 26939175854089) (lf 864790090273521716) (lf 26939175854089) (lf 26939175854089)) (lf 516147) (lf 208915800096828) (lf 112163272966220)) (node (node (lf 10330573028832560988180) (lf 7969876222341210996748) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729259987013) (lf 3211577) (lf 702645107840745496)) (node (node (lf 11342766215) (lf 13154385988) (lf 11342766215) (lf 11342766215)) (lf 48933972254741) (lf 3244397) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 548871) (lf 864776894657445916) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 134153707094086) (lf 57727112241189) (lf 57727112241189)) (lf 12544308436063486623764) (lf 3228021)) (node (node (lf 79790579942186610048679940) (lf 864783491727212584) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11215908654132547092496) (lf 6778560549) (lf 13086818334)) (node (node (lf 44533509398541) (lf 918833286473154612) (lf 44533509398541) (lf 44533509398541)) (lf 1548467) (lf 3260675) (lf 116561319477332)) (node (node (lf 101715094462601) (lf 9529851918) (lf 101715094462601) (lf 101715094462601)) (lf 57730333745223) (lf 3506491) (lf 774702701744472088))) (node (node (node (lf 7158066364012550996100) (lf 918820090991411228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 1048694) (lf 57728185999369) (lf 57728185999369)) (lf 65426780905495) (lf 878285499884830736)) (node (node (lf 756688309946753158) (lf 864785690750468140) (lf 756688309946753158) (lf 756688309946753158)) (lf 93091568025198314593337364) (lf 1621353597059530792) (lf 107213658783784)) (node (node (lf 15944596496403) (lf 116554675683400) (lf 15944596496403) (lf 15944596496403)) (lf 12953559213) (lf 3293453) (lf 702640712478588944)) (node (node (lf 103914386137229) (lf 107762072190996) (lf 103914386137229) (lf 103914386137229)) (lf 59928820162629) (lf 3211591) (lf 774702704563159064))) (node (node (node (lf 11074117765) (lf 918828887084204062) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 1044953867785797680) (lf 11611234443) (lf 11611234443)) (lf 14564368537) (lf 107212584501272)) (node (node (lf 112710479093899) (lf 7822338316140471222316) (lf 112710479093899) (lf 112710479093899)) (lf 12349489302) (lf 1908945) (lf 864790088998453300)) (node (node (lf 117108525670533) (lf 101164197019656) (lf 117108525670533) (lf 117108525670533)) (lf 11806492703664571351088) (lf 3473695) (lf 774698305577123856)) (node (node (lf 1400995) (lf 108862657576996) (lf 1400995) (lf 1400995)) (lf 5436399631) (lf 3539285) (lf 864774697781821464))) (node (node (node (lf 9597689991) (lf 98962489376798) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 8560262142076933308496) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 876611) (lf 864776894858919964)) (node (node (lf 3154255887) (lf 116553870278702) (lf 3154255887) (lf 3154255887)) (lf 1581241) (lf 16443580633) (lf 105559559266368)) (node (node (lf 13745439023113) (lf 8560181037701221892104) (lf 13745439023113) (lf 13745439023113)) (lf 954875284410613892) (lf 3408175) (lf 7822284257551779889168)) (node (node (lf 125906229502117) (lf 107764488110136) (lf 125906229502117) (lf 125906229502117)) (lf 12396644407632368042000) (lf 3473761) (lf 85768349663260)))) (node (node (node (node (lf 1106053) (lf 85767678705692) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 13959610448) (lf 31338833174537) (lf 31338833174537)) (lf 134704470204565) (lf 3187075)) (node (node (lf 79791760605869320014209030) (lf 864783492264230952) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1482931) (lf 15906676933) (lf 116561319460894)) (node (node (lf 79724190736521) (lf 954868679756546112) (lf 79724190736521) (lf 79724190736521)) (lf 1548349) (lf 3449251) (lf 13087014998)) (node (node (lf 119307280490633) (lf 114358739402766) (lf 119307280490633) (lf 119307280490633)) (lf 57729796874309) (lf 3408193) (lf 83567715794968))) (node (node (node (lf 4630585349) (lf 918820092333621276) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 9002983975657512042532) (lf 101716168335497) (lf 101716168335497)) (lf 53332287348821) (lf 107212047761424)) (node (node (lf 9597722763) (lf 810742495758942252) (lf 9597722763) (lf 9597722763)) (lf 101716973625493) (lf 1908905) (lf 864785690951942188)) (node (node (lf 46732801155093) (lf 112156629188684) (lf 46732801155093) (lf 46732801155093)) (lf 12684992669) (lf 3277077) (lf 810727101253795856)) (node (node (lf 12617752716) (lf 9933078548) (lf 12617752716) (lf 12617752716)) (lf 12248998395249496195084) (lf 3457357) (lf 918817891967942680))) (node (node (node (lf 13221798021) (lf 98959536537630) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 7674737355146901635140) (lf 59926403964941) (lf 59926403964941)) (lf 70925010280529) (lf 864774695835664408)) (node (node (lf 112711552868493) (lf 94564443144236) (lf 112711552868493) (lf 112711552868493)) (lf 35737953542185) (lf 16376553650) (lf 98962489499700)) (node (node (lf 7822230218758660702340) (lf 127552476479496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1581240) (lf 3195173) (lf 774698307187736592)) (node (node (lf 29140078338053) (lf 11006902308) (lf 29140078338053) (lf 29140078338053)) (lf 183623811153934) (lf 3211609) (lf 918817893310365720))) (node (node (node (lf 10134610055) (lf 105558888153118) (lf 10134610055) (lf 10134610055)) (lf 11142112670088899674150) (lf 1876163) (lf 954870333855924252)) (node (node (lf 79174434898054) (lf 112155958018094) (lf 79174434898054) (lf 79174434898054)) (lf 12953526453) (lf 16376463576) (lf 116561319460936)) (node (node (lf 48929945346057) (lf 639588116121894924) (lf 48929945346057) (lf 48929945346057)) (lf 5839069255) (lf 3244337) (lf 79171280240656)) (node (node (lf 8412526037914533249156) (lf 108864805060676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7718232147) (lf 3162467) (lf 756690504137375772)))) (node (node (node (node (lf 1138823) (lf 7527082315773431414812) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 14496563288) (lf 26940786647049) (lf 26940786647049)) (lf 1098997070629994644) (lf 3416479)) (node (node (lf 92919001325703) (lf 954855485617012776) (lf 92919001325703) (lf 92919001325703)) (lf 1482805) (lf 15369543845) (lf 13087014942)) (node (node (lf 936828446616682632) (lf 918839882871832640) (lf 936828446616682632) (lf 936828446616682632)) (lf 532541) (lf 3178761) (lf 7084234350616960499728)) (node (node (lf 7969822186296669536392) (lf 9530425358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 57729259970569) (lf 3547567) (lf 83569326407704))) (node (node (node (lf 2483200005) (lf 92362064068638) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 891813885987192880) (lf 128105521160357) (lf 128105521160357)) (lf 53332287348761) (lf 107212047974416)) (node (node (lf 42334217674763) (lf 810742497369554988) (lf 42334217674763) (lf 42334217674763)) (lf 9002857885867424759972) (lf 7315497005) (lf 94564442988588)) (node (node (lf 86321931657363) (lf 14496235547) (lf 86321931657363) (lf 86321931657363)) (lf 4228243487) (lf 3375389) (lf 954842291477135376)) (node (node (lf 1288063580369010702) (lf 972858891963138068) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 114912724033677) (lf 3457359) (lf 7084360455804573614104))) (node (node (node (lf 2617319431) (lf 116553870065694) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 8560226106682844512324) (lf 59926403915789) (lf 59926403915789)) (lf 193522637217872) (lf 918841536568459288)) (node (node (lf 6346382602072256233604) (lf 954862082686615598) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1405154423310975000) (lf 7852433461) (lf 918839882200670272)) (node (node (lf 47830836387863) (lf 882780298319101960) (lf 47830836387863) (lf 47830836387863)) (lf 614467) (lf 3326245) (lf 954842291477266448)) (node (node (lf 88255274378863047984037892) (lf 12348489776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6510223437) (lf 3440987) (lf 774704900767727644))) (node (node (node (lf 13355901063) (lf 5771952158) (lf 13355901063) (lf 13355901063)) (lf 26941189365777) (lf 7852597349) (lf 107212853477404)) (node (node (lf 1187857) (lf 864790089333997620) (lf 1187857) (lf 1187857)) (lf 12953526425) (lf 15571026104) (lf 13087014984)) (node (node (lf 48932092846101) (lf 9396289548) (lf 48932092846101) (lf 48932092846101)) (lf 13356253318) (lf 3506485) (lf 79171280355344)) (node (node (lf 10846892702916925472774) (lf 129755526299716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 64327135158341) (lf 3309929) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204363) (lf 7527136358968959959068) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 134156257230956) (lf 57727112224777) (lf 57727112224777)) (lf 65426915254295) (lf 3539325)) (node (node (lf 6198790635083801870468) (lf 954855485751328808) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339638464533) (lf 1908841) (lf 107213658587176)) (node (node (lf 114358941221000) (lf 105559559422016) (lf 114358941221000) (lf 114358941221000)) (lf 4094009373) (lf 3326217) (lf 684626314640162832)) (node (node (lf 253979) (lf 828740400520232974) (lf 253979) (lf 253979)) (lf 630859) (lf 3260741) (lf 756688306724732952))) (node (node (node (lf 10000343173) (lf 92365419511838) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 972886377069330480) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 48933972287513) (lf 107212048171024)) (node (node (lf 42334217674757) (lf 864785692227010604) (lf 42334217674757) (lf 42334217674757)) (lf 9002857885867424645268) (lf 15906480301) (lf 112155286855726)) (node (node (lf 99516339658901) (lf 114357799878683) (lf 99516339658901) (lf 99516339658901)) (lf 96718788228421268288241712) (lf 3522845) (lf 756683908007133200)) (node (node (lf 352291) (lf 134150485868566) (lf 352291) (lf 352291)) (lf 1062963875027648652) (lf 3375445) (lf 864774696171208728))) (node (node (node (lf 4764852231) (lf 98960878764062) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 8560226107782356140102) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 827427) (lf 107212585041944)) (node (node (lf 7527046286980976582788) (lf 918839882200645678) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12416622761) (lf 16443547861) (lf 105558888177728)) (node (node (lf 10268893331) (lf 7674728314962298044424) (lf 10268893331) (lf 10268893331)) (lf 46734412161093) (lf 3309863) (lf 810727102596153360)) (node (node (lf 95119098552453) (lf 15838576688) (lf 95119098552453) (lf 95119098552453)) (lf 6510223377) (lf 3318163) (lf 85766739050524))) (node (node (node (lf 22541666230281) (lf 112156629106718) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 7315693637) (lf 98960543219742)) (node (node (lf 44531361898505) (lf 864790090944610356) (lf 44531361898505) (lf 44531361898505)) (lf 516123) (lf 208914994790460) (lf 112161125564492)) (node (node (lf 10330573028832560988168) (lf 7969885229540465754124) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 40136939708425) (lf 3277113) (lf 7084252369413516525592)) (node (node (lf 92370185240710) (lf 114362497499206) (lf 92370185240710) (lf 92370185240710)) (lf 64327403610133) (lf 3285391) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 548875) (lf 85766739181596) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 13288521798) (lf 31339370061863) (lf 31339370061863)) (lf 134704738771141) (lf 3277173)) (node (node (lf 79791760533807327459983364) (lf 92364748472360) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466419) (lf 15638241477) (lf 112155286855710)) (node (node (lf 44533509398537) (lf 954862083492184116) (lf 44533509398537) (lf 44533509398537)) (lf 1548459) (lf 3293443) (lf 116554675683395)) (node (node (lf 119307280507017) (lf 101164599672846) (lf 119307280507017) (lf 119307280507017)) (lf 48933166964745) (lf 3522875) (lf 83565970964504))) (node (node (node (lf 872488965) (lf 954848888547246108) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 972867685371478052) (lf 101716168335525) (lf 101716168335525)) (lf 12617969311018801217558) (lf 79169333739536)) (node (node (lf 756688309946753156) (lf 954857684640055340) (lf 756688309946753156) (lf 756688309946753156)) (lf 93091568025196665124454420) (lf 1621353596925313064) (lf 107213926809644)) (node (node (lf 29139004465171) (lf 6443155528) (lf 29139004465171) (lf 29139004465171)) (lf 12953559197) (lf 3457297) (lf 702640713149677584)) (node (node (lf 103364630315148) (lf 108861583835156) (lf 103364630315148) (lf 103364630315148)) (lf 44535388872717) (lf 3293511) (lf 774702705234247704))) (node (node (node (lf 13221601413) (lf 954857684640038942) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 1062968266563715120) (lf 94569476931722) (lf 94569476931722)) (lf 14564360344) (lf 878296495538143256)) (node (node (lf 86321394720901) (lf 918828887755554860) (lf 86321394720901) (lf 86321394720901)) (lf 12349390998) (lf 15906709713) (lf 107214463893556)) (node (node (lf 117110136348821) (lf 107761266884616) (lf 117110136348821) (lf 117110136348821)) (lf 12953551032) (lf 3490079) (lf 7527046280379342618640)) (node (node (lf 1466531) (lf 114360215797796) (lf 1466531) (lf 1466531)) (lf 5033746447) (lf 3359063) (lf 83569326751768))) (node (node (node (lf 10134560903) (lf 105557948629022) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 8707908156658962727000) (lf 26941189349391) (lf 26941189349391)) (lf 942147) (lf 85766739353628)) (node (node (lf 3154370575) (lf 5771952174) (lf 3154370575) (lf 3154370575)) (lf 12416524441) (lf 16443580601) (lf 107215269396544)) (node (node (lf 31337759301653) (lf 891787501600555016) (lf 31337759301653) (lf 31337759301653)) (lf 1026932878448541828) (lf 3457327) (lf 864770299064221712)) (node (node (lf 6641602578041397330052) (lf 108863999754296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14027432081) (lf 3490145) (lf 6346436651858344083484)))) (node (node (node (node (lf 1138821) (lf 85768349794332) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 13959692368) (lf 57728185999399) (lf 57728185999399)) (lf 134154915848388) (lf 3219847)) (node (node (lf 79791760605869320014209028) (lf 7822284270745919422504) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 16308936883) (lf 15906676901) (lf 5771911198)) (node (node (lf 114908697059465) (lf 105558888218688) (lf 114908697059465) (lf 114908697059465)) (lf 4362575925) (lf 3482023) (lf 684626310210977808)) (node (node (lf 119309428007049) (lf 118756785979406) (lf 119309428007049) (lf 119309428007049)) (lf 44535120437257) (lf 3440961) (lf 918817891967811608))) (node (node (node (lf 1409392645) (lf 954848889352650780) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 972867688056160292) (lf 128105521160359) (lf 128105521160359)) (lf 48934106603593) (lf 810727102260609040)) (node (node (lf 93468018966667) (lf 7527082324569524437036) (lf 93468018966667) (lf 93468018966667)) (lf 134702591025317) (lf 1941613) (lf 107213927022636)) (node (node (lf 46731190509573) (lf 116554675699796) (lf 46731190509573) (lf 46731190509573)) (lf 864795044384964764) (lf 3162391) (lf 864770297587548176)) (node (node (lf 103364630315148) (lf 9933160468) (lf 103364630315148) (lf 103364630315148)) (lf 12249124497688531386380) (lf 3539277) (lf 954846689523777560))) (node (node (node (lf 1105927) (lf 105557411610654) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8560181070686570725444) (lf 26941055082509) (lf 26941055082509)) (lf 1585337444088873040) (lf 878307490654584856)) (node (node (lf 95118293049477) (lf 864790088797028398) (lf 95118293049477) (lf 95118293049477)) (lf 35737953542169) (lf 2007157) (lf 107214464090164)) (node (node (lf 1237015) (lf 134149546344456) (lf 1237015) (lf 1237015)) (lf 1597507) (lf 3227941) (lf 810727101253926928)) (node (node (lf 55528894341157) (lf 11140464678) (lf 55528894341157) (lf 55528894341157)) (lf 183623811121166) (lf 3277145) (lf 954846690329395224))) (node (node (node (lf 11208351879) (lf 105559559241758) (lf 11208351879) (lf 11208351879)) (lf 11142112670088899674126) (lf 1990851) (lf 85767678877724)) (node (node (lf 9664848010) (lf 112156629106734) (lf 9664848010) (lf 9664848010)) (lf 12416622761) (lf 16376463544) (lf 5771952195)) (node (node (lf 48932092846103) (lf 107761535320076) (lf 48932092846103) (lf 48932092846103)) (lf 98531217821732469624815622) (lf 3195187) (lf 7822338300747308433424)) (node (node (lf 8412526040113556504708) (lf 114362363281476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839151123) (lf 3178857) (lf 756690505076899868)))) (node (node (node (node (lf 1204359) (lf 7822230220953321111580) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 129757942218856) (lf 57727649128485) (lf 57727649128485)) (lf 134154714382484) (lf 3441021)) (node (node (lf 92918464454789) (lf 92364748685352) (lf 92918464454789) (lf 92918464454789)) (lf 31339638579221) (lf 7047274567) (lf 878296496611885096)) (node (node (lf 936828446616682632) (lf 918839883542921280) (lf 936828446616682632) (lf 936828446616682632)) (lf 4094074925) (lf 3211529) (lf 684626313029550096)) (node (node (lf 972878684850667656) (lf 9530507278) (lf 972878684850667656) (lf 972878684850667656)) (lf 48933703852041) (lf 3178821) (lf 7084306412609045069848))) (node (node (node (lf 4630683653) (lf 864783491727163422) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 891820483057057840) (lf 128104447385737) (lf 128104447385737)) (lf 48934106505241) (lf 918813493921603600)) (node (node (lf 24740957921293) (lf 864785691287486508) (lf 24740957921293) (lf 24740957921293)) (lf 9002857885867424759956) (lf 13429720636300764741676) (lf 107213927219244)) (node (node (lf 99516339626131) (lf 16375513115) (lf 99516339626131) (lf 99516339626131)) (lf 1581121) (lf 3391773) (lf 79170608807952)) (node (node (lf 10551816850382935736334) (lf 107762206408726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 130305886822541) (lf 3539279) (lf 810731500642664472))) (node (node (node (lf 4764803079) (lf 5771739166) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 8560262135479863541828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1585337444088873040) (lf 954846689523949592)) (node (node (lf 7526974222789667537028) (lf 98961818288174) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1405158271937216536) (lf 13724904574675183108148) (lf 918841539252813888)) (node (node (lf 47830836371475) (lf 891787497708060680) (lf 47830836371475) (lf 47830836371475)) (lf 680003) (lf 3162407) (lf 79170608939024)) (node (node (lf 88255274414891845003001860) (lf 13153894448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 5436448785) (lf 3473755) (lf 85764994220060))) (node (node (node (lf 13356032135) (lf 6443040798) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 7047258181) (lf 107213658325022)) (node (node (lf 26939175854093) (lf 7527136372163099492404) (lf 26939175854093) (lf 26939175854093)) (lf 12416524441) (lf 8658002029) (lf 954875276826345539)) (node (node (lf 48932092846089) (lf 972854491231944716) (lf 48932092846089) (lf 48932092846089)) (lf 44535120453701) (lf 3522869) (lf 702645106767003672)) (node (node (lf 88859811084653856798556166) (lf 134153572876356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327135158293) (lf 3178861) (lf 7084324429206577840156)))) (node (node (node (node (lf 1597579) (lf 7822284264148849655836) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 15838658668) (lf 31339370061833) (lf 31339370061833)) (lf 65426781003847) (lf 3383707)) (node (node (lf 684626317392527492) (lf 954855486422417448) (lf 684626317392527492) (lf 684626317392527492)) (lf 64325255864357) (lf 1621353597059760168) (lf 918841537642201128)) (node (node (lf 1543675923) (lf 954875276826345544) (lf 1543675923) (lf 1543675923)) (lf 499757) (lf 3178765) (lf 702640708720492560)) (node (node (lf 1286173) (lf 972855590743572494) (lf 1286173) (lf 1286173)) (lf 876619) (lf 3293509) (lf 774702701878804504))) (node (node (node (lf 11074084997) (lf 94561087356958) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 1044943972181000240) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 53332287234073) (lf 702645109250031640)) (node (node (lf 42334217805837) (lf 864785692898099244) (lf 42334217805837) (lf 42334217805837)) (lf 12416508055) (lf 130307430383788) (lf 13086933038)) (node (node (lf 117108525703317) (lf 78074452492296) (lf 117108525703317) (lf 117108525703317)) (lf 11806492703664705601592) (lf 3359007) (lf 756683908678221840)) (node (node (lf 417827) (lf 10067296278) (lf 417827) (lf 417827)) (lf 129756332400780) (lf 3391829) (lf 7527136356769936703512))) (node (node (node (lf 2617434119) (lf 918833285130780702) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 936857582063714374) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 876647) (lf 85766403506204)) (node (node (lf 1171471) (lf 954868679756480558) (lf 1171471) (lf 1171471)) (lf 12416622745) (lf 16443547829) (lf 107215269314624)) (node (node (lf 10268893319) (lf 8560172030501967134728) (lf 10268893319) (lf 10268893319)) (lf 97926681079912863791333380) (lf 3162411) (lf 810727103535677456)) (node (node (lf 125905692598437) (lf 16375513136) (lf 125905692598437) (lf 125905692598437)) (lf 53331750395977) (lf 3375457) (lf 918820090991067164))) (node (node (node (lf 40133852274697) (lf 116554675683358) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 7315693605) (lf 105557613084702)) (node (node (lf 44533509398543) (lf 918833285130944564) (lf 44533509398543) (lf 44533509398543)) (lf 417835) (lf 8657838145) (lf 112156629106755)) (node (node (lf 10330573028832560971784) (lf 7969930265536739541004) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 48933703852103) (lf 3359035) (lf 7822122132363240767512)) (node (node (lf 1384489) (lf 118760544075846) (lf 1384489) (lf 1384489)) (lf 64327135043605) (lf 3482023) (lf 774704903586414620))))))
set_option maxRecDepth 524288 in
private def p18019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc12980c115260d7a55fc50314d52ad62c28534955b17d425245e78066179a544c48106c1187e13481f68c2b0104307c48706cd183619381aa8c1708c403480a0894f11141b444a5894e1164252440d881a29da304c3a706bd17a654485e88bff016c134849903ed17a623b84a08bcf0e9c55f40c3818600922eec47715bd002e296800a82b705a40ad45db87122bc22ecc20d15a1175e27f8ab4811f018c047455786b2155a2eac3851625174e02a8afa88bb017c22e459583722ab20dac19d0369074e0dc81d283b306e40ec41d1837207420ebc1b903ad068e0cd81a2836f06740db41b3833a06ca0d8c19d036107d60dd81f486df0d4c1b741f7837607da2a4c5950a9114f62ca853c8a53165429445838bd2160a2e1c5e90bcd16262f485c28a131624284451d8b121472283c5dd0a0d169e2ee85a68a4b177429245ad8bfe16b2293c5ff0a4d15ce30585728b0318542c045058c2a14122d5c6150b55161630f85848b7318242dc428b8c1e0a2a290c60f0a41140630685008897176c22545d18baa112a2ddc5d7089516162e8844a8b07176422545818ba6112a1f8c5bb07e10c0e2c283028adf160c18145058b020c0a145c56f0515002e282800a8a03140400545078a0e002a284c50900152b9e0c78ae695bb018c58142bd86b60af255dc1c115b92abe10d8aba848f0d6455741c5838a091a0fec1c303f907be0e081ee83db07040f641e9838207a20f5c1c103d50d961ac836483cf07040f34a9f864213e21b3c35906cd17361ac8a9e8aaf0ed41b342658722155a12fc25f060e0992221caf90b9a110a046c48d0119053614a814c95d3178422845cb80822bb22abc0370aae2a2457a4429841e2ba2076c44b0b9610a2007c00f01d92c7e2f085bf8c2a16fa58ec29502652bd61a8847715e92c6e29b833a96330d4c58c436186a20d820fcc1bb03f12c6620d836e962f112c2e5c5cb0c16175258ac10101112c4e23a8ade96171664045418b83162c2a588c07506e90dce1ad806b06e50b5e10f833905ad17e630785f8961f01042438ac7088a028a586c18d161700f40514b05890e1024582457f8c3e15fc1814b01823e05a41fd803702652bee0dd82091601023e20d8353041a126c0478b028b2f063401e809e8a5f0604051436986b20da2047c08f06dd056e01b83fb023e0d840ad85970c1a14ba22ec45d08b207e2046c3590119023e57d85a6811b011c1db836680030234000808e96130d440168360960b0d645824acb8a0615022cccacb0b312c1e0168af8960b012c1b44b038376126c0fc4ad1837605ac568808c960309a40fb4aff8bde1282574c2a101ba2ba257ec00d00361244203836895f717742ae4af986a212041fc836095ef01dc1ba4af587f60d82579c491080e2b1a53bc35914ed2bc656f80570bea2bbe045851b8bba146a576c18700ce028a56dc03b021a2b6a55dc1b915752ba60dd8ae895d700340b04ae98932017c0fc437186b60dc2573c23901490af6038837285730af418282b895cb04fc2094a23862a0c7c45549af9446273415189ae95c7070402281e695c30ccc55845618b2a158256fc49709452b7624a81ee81d302b40744adb815a036256cc2f30699161e18185950b0d2b5e17983468c07183c3014ad5838a0914012460786a6018c1b745fd8aa217f43034ad3838611c2568c1f9159f03c428a4acd811215362a68acb8c1e145a2b6c6090ad9168e2d1860d0a292b2620086170b83182c2e04ac786b201041b4433d86620cf2562c313067d0d7e1a8835e958718342d141d583720752560c067013d2afe1a88477071a0d7a55ec5230a9d2aee14e8479006a075a2abc4770722128a06ec2d50aae18342bc40db81b6003c06e4ab19562114a55cc19d066a039c0da4aa586622a9255bc31f096a13ea55ac31515671154558c341055f179c2f485908343066c22983fd0341029e0e0803f09260abc11981ec814b029c00680a4955f012c1b245338c1614ca555c05702022aac4ec4aad88f20752555c04f06e92aa617584f4954f0a341614aa5862a0d02551ca8d0af515f62fe857c95432a84251452b8c1e14aa550ca8d0be12a7e24a804d06cd2a36307854c8aab0124158814c8a17142c2aa45cf8bfa173a29fca8d0a7d0aae15584930996138a289c54908aa144c2f54a97952e14fa54ec3cb1537143c2a24a99865a0d0a54bc61f0bbd05160a2813900490dd61ad8374952b0c9c1a54a938b36148e30485228b63187c2d8459d82661674296c5fd0a5917ee30485fa8aef144c2bb4a918c1e16622e3c61f0b8d16d628185e08a1f143c2da4a8f8c261782546c61f0c21143628685ca95170c9c0d6459f8b3e17742a945cd8b32183c2e64a898b32183c2f84a878ae6182c30b4a85868a186a541ca7b067d157e2878527021114de2c685038c2a14da121c5030abe090a540c1db0652096a53fc3eb085129f60cd81a094f7184c2c64a79865604f40d542e785ce065a53bc49106d117b62a580f18c1a155a077c0ef002a03c22c9c5130b2515ae289856a88d7140c2f6846a8acf17fc2b345638c3e158a53ac1210049184e30a861294e7162c538c61f0a7d151e2f4854694df02c41304a6d86460d1a29dc0d30a230cb40d643458a2214ea1a1c13f03550be61a282f9068529ae0cd8313034129a60ce83330365) (ReplayFast.packedGroup 6 0x30362c58c0b94e22ae2359c6b30d6e11c2147c28f09b61332604c4df09dd301e55c8569866a15a2602c27b050222a2131c2630575300e077898518030394071885897ff29cc19d4bfd850609ec4444bfb81c606d20a3c147035d2fe613d8aa497ef03941eb810a974b0f5c5d24257896a095a5fac593067d04de0ed813705652e2e1958b8a97e7050c20a41e183c208fa5f8c2d305f1098e184826284af02ec12b4b6f842a2dba12dcbe704b52d7601a8b5c86c30dec1b041f580aa07d25e6c05517992f2e1c38bca96d3085c5b44b3b892e2cea5f2c22b167d176602a85d89793120c5f24b9780522f22549c0f715252e3618c8b8c9557009c555461f86522e5a0e8c03503a11826018860880b7016c30f43f186ae0fc2145c1bf0515090e0de82428853059c2144bb1863a2ec25f7c32103452d1601c8b44960f0e4c5834a89806e2a225d4c31f17512e1e1968b868bff082c2ff4bed864e0d0a593c04d164d2dd611b8b749577013455d4145835606b405681448aeb0c84281861314fa15d454f4beb82562fa61908a7c97cf03242c44b7b81962eba049c4ad01252c3e0da8b7b0215002e054802f0015266e0aa81b28bb70e74225413786120c140ed825c812f02e40d1409381920cb40ed82ef150208fc1848093012e0acc09b8ad48917122c5694361805a11dc2ed849708ee2b7c01685f10bde2a44561836108622f42108c055042105365488a8d029926660348231161d250601c848506c1080e4cc899b040625025f2c2a303ad142e24280390a152f8e04f80a1031e08ea285ca890546142a5f0c039090a0752022c22b00892bbe59b817115de154a59bc485166d2f7e07d80888ba711dc1af448f8936174a12cc3b30b990116022848f04b207aa5eec03b014514b624182a30a5907d6104826902d62dcc56781f497b7044401d80a0959b2b340ea4bd9840602225ebc06f01e52f5619084fa96f32ae4539833e8017002c099408f870e023a2d1c16d0836168a2cfc039090a167c5bc4bcf891a01045e745dd86f617722cfc59f06bd15462a88b5297a705841624abd957a0302158c04905612d4e10b8b5297a3015c1b74bcf87660d9a2f3c38d0bcd2f2e02b821917952f361068bcb82ee022a5e4c05302ca02125b3c0a901ee0302239c05708e6088c1c48b6695270eac5494bc7824a141a5e2c333067d2f0e22f849e9543085c5504bc182aa06c25d8c0bf034512e625c847085630ac45d84bbf86b20ee25dec5b508a52eee1ee8a550b6a11525dcc0e307ba06d454b84568a5314a42f54bb7836a297654b845294ab0c7405b81a292d329544b4837d14b92ed61f5843108092ece04d811c9763124c0f74baf827e06a22c4c32b0b112eb65c88ab697570fac2c24ba3819606a20d3c0b1034d2d7e17a8b5e972b2e8c30b4589827a069a2bac123172915a62b4826e86930bb41a441e9891e07a22b4c5470ad115c60658a8a8893048c20242a5854a15c42ba857f0b1211242024ba9896a13f25d3c09b05ee12b411f4ba5873a0eba5d1c5c108090cf6166833c97430c6c26a84f884b70cb406481a7026a04ec048809b15aa096a53dca7b09f12e7e1df83bb173b12341b44a878b06186a2e2ca7b09f515de18d8a8709f10aa62e2857705512e6e29e85c484b703240d3826104b604ec24781ec97330c8425784fa972f076c15a4b95899e0ada5c9c2f506992e4630d85c3089d2a6e07381b6879b2a6c1e64b8f85ca0d225c6c12914f92a1e54382a49717051c0d54b898b8210022b5c56b0b6d2e1e06481ac94db0b6c5364b8585ca0d325c1c04903cd2e0628783ca96ff12240f44b7d85c60d225bdc5270a89168e02a83870936022c2d1836e96f3121459c4b778e26039c3874b75891200fc0f54aa396860a7c5514b7380a203ec04245e98bd2145253ac06d14e92dc6083800096df2ce40808acc96db146c0004b6b838a0c2a2aac40b0aa92da60158101159a2d4a555c08b155600022b7c26f0ace15ba5b3c0890a3617d456f4b0b86720d344464af996162be2253c489009a129a544c3ff15112d9624a855696c701bc0fe4b618932128a5afc327068d07e607881f8965700a41c98b2a853b0e6425241d1853a07425a7c495169d2d7610a8483054602145adc54d03ad2d1e0248b46829b12140a64b59808a045a16cc33905b12d5e0248493056207b25aac04706c92d4e23c8b38955b2ab40444b51805a022a556c51b15592d3e02683688a5b14b40eb4b4d890e155a206c04b0819155e023855696970ebc2d685ba969308ac0fe4b47846a1224156c2ad03d92d0e14f8b42968b12141af4b438906075a304c4850c112d0614682c495472a8c16a452d8a5a04ca59fc07303f92cf603480a296770e042504ac1830e2b02074c065021a03a259cc031049e075259bc037053a075a576c03f046e2bb202fc05f03f12cd620285c10ba12cce06683bc830b019c0c280a2966308dc597c06903f92cb601c848516560a74285c5a10a16075a595c3fb06c12a865508594965312540f64b27892a07aa592c03f03cd2abe557855188f22a82296c52d0aa12c8e02080a096430b2c1634b19865606aa589c4790945053601c836103ae0fcc0a64211893208440fb45e981e22b722f3c5e90bcd2c0e0308b1895f70fac57ac45315e316042f04ad185261332549c47d0152)) (q (ReplayFast.packedGroup 6 0x140c3098bef17aa02c425783c087f70d645df83bb095e02c46138bd487f30fe41fd8c1687730d6420783b90776133c25780b1019d0ff6309850306b22a7c5f484cf02460ff420a86ec81db0e5423b80ec852311fc148497f92fe271c1278a42959b01a40c5495580a625524abc05700562b324aac02b02d60864045459d87fe2a24150859c8b3f255c4aa441b874e167a019c47d0065106620c89b9083a281a20cc41b083226fa63fcc7f134a0fe44d54c7f87fa0fec4fb4c7d878a265263dc47f18f5176624d8383020e176263dc25104260752541c32115062f525a8c049082518160c780a2806700cc5a840ed8be217bc2fa8a911586146c24b802d161225f45e8835f07d60e7407642ad80ae00a40b8808a8093012415640078c0218142358523000e03024bec05302d625f2081c477072a2c22013c027020602225a8c3ab06bd25f61ca8b508bdb126c100805b0bda2f824bdc25103a925e64bc837b070a25ea4bcc979072225f263cc3331565180e07183dd189115e62c685910a06184c2e1852f83422a7a0ecc03509060762148c251042a0a42230c067007a14ba22ec2d50af21184078845c88c315ec2bc860301e211822adc05b16ce148c2ad40dd81ba2b7263bc37913f52c56013820916292f660158bd898eb015410480888c0f126c303446189ae118402f4a2f885a114a221c3f9088528b651684f7145d2c7e58f845084c70ca40ed826298e72a3c54f4c7197d22b2c0d94c6f971a2b2c4cd4b9581ce0f3251bcba109aa2e524abc957072a0e2451b4c6d85c22a9a5e5c02b17952f2601a8bc89643053c590415b86a2056a11dc313047531ae18f84f898d30c740d147f7956e1fda562c7050de210b43764705886610e4382423b8476068a552cacb14d529be5428ab6947f0ccc4cd4a3b84ee2a924acc57517de0c24537476b86662b12023c04706cd1c6e38d8717086a1daa4abca3b06fa28fa44ec89d112a10b444b489d887210cc44e495592b225541bd895698cf0c7453e4c65855e0be2631c4e1082d1c6e21f871a828f0cac0a34c618626068a38dc4330e35317e62f87c1086a246262fc43b085a1f0a62ec315178902e605c87d498b7210c5d887da910b0cd44424c5986660d0262bc33511b93156165833e94bb29740d9430b851a0c2a628cc4f18a1314e13a88e098a3210c42782750e5d137e18a84de835b032c0d64c4f989e20fc13d8728989f09cc140872a989b291c4bb8c4b84aa289a624c333188f115454b81b498770cd45db4b6b96d620d4139883296d709dc13e883e939f0ccc5db44d989b2273a593c09b02352bbe59381e915c60ef22b7c3210a06184c5f784fb016230ea2a6c02d15dd0a46045854d03a9007600e829116d50086120856e8033071c010801902c20b220dbc26b058a053c0db4c458396224a621c19b033a1f9261fc13b187d034e19680d282f305e40d94c418396270261fc0d103512ed618a84fa8c3f04b45da4567863613f2135c5410a8a14142b382870c3e09aa5fecbfd14f930f617b84ad047930ee257825e986f0a4c1614c3596522a145d041dd859e08ec5c6409983ba026411f42ff98022fd2136c2ff050e09b2611c291058930563088535063229f414d8a9e864b0c941a5417b82aa05ea126c24d0afd2f060718bc08dfb1bf429c4c0186423002136c2c303e209b2602c4cf09dd300e24481ec899b0a4c26c84cc9803140c3098a7d05422a7a5fec2a3153d2ca618c813114f92b560268b28939f137423840cf8642033c5f740d9802a003406c40d5803e004c06a42b797f60cea0f5c1eb007e0aca0f5c2b3056e07aa04ec2e10139258e0a685f092870c441a047018a861bf6299817a89271bf43808024856f0acc24982b6813b0d3404e8c010dc7301437188e282f3150c29981788dc709ec13a88be8c3f07c4161453783f2152a1a3c3a516890b0625684c8819f14f4067423b8a6e0cfa084c0e5021107960708c1883c72ff4449827911c5052e0098023029505061bd8962813b0b8404e40cf8c3a13f204ec0cf013a0ca41a386e30dce079204ec09d051a2cfc162409d86520d1c471823b06520d1c37380f5112609e44ea89cf041a0a34160894300ce02740ae8140813b0ca4033809d03c630d20a0c3290616308c0a08ad483cb0a3430f81e509b611c253fc65d05a61a92351c43114fd033e35181db186e0ca460180f505de12b411d823f00d2027c067803d15020c2415946a38d460a3417081e518063054169865d051e2b4c1614c1585c23052351c6a30d4a0a3417081e5051e11c261cc3a909f530de600828d04f60ca45fe880f03b60b7418a82b50566133c0918a7d0a7a187454f8339182930d601e82b28bfb17f426b4c3396c60b0a15dc309057530c618a84f8985f076c12f4c2d83b630ae25e825e982b03d460a4c0385e2300a5fdc58b14e22fea614c33317f5309e5428bee94f7053c16244df94f60d020f2c32903ca137c15a4c2580ca0282069c0d3035d27f61b689fc980703d46014c2386520c2c15981e315a914fe29f84fc8abf157c2a24c2187b6307e1b683ca9803300460f423b895a076c11d4c1f81ea306260bc321182e29f260ec0e118370cd40da4c1981de261260bca85153d30560778c01130d300e60080ef130e265c19c8c02982729cc1a04c1186620ccc42c4c0f954a) (ReplayFast.packedGroup 6 0x301a15cc35907ce032c1dd4239888a049a0c4c1890cba0ae433a812904721b3a1dcc37b0de90ae60c4865d02460ae4091860d0dce062432e802300360d6400f8391082e0ee427486cf0e1a0b3c34a816102aa1b0c07980e713050ee61ac8c6284730624091835918c608e215cc709025a0ae21c8c35908210d1604186f485732c64367418983120ae45c986e7033e0d6c222870d0dea1c241c8818707720d141f6826306da06e44f343ed86b227cc23589d687730d6c1ac84e506160ffc4db89ed084a27e21c8c6f50e1a0d6c1ac839106da27b21c8c19f03121bd4222870917261b9c1ad835907fe0acc272834504c60e4419c859e8723279c4a2838913d106260c4819e869f0df44a642b386b60d644a782b314090ae60cf82b903130d3c14a818908da004c1ac844509d20bdc3868709061607b41ff82a313850d3e17886ce8573067c15c81870166067c22287090e1a11b4237829509c61354185c35b137a28142128a208573067c38684450e120fac37a863d17261b9c215812308da11bc1ac8191029e1a5419980b3013a06cc2a1850d084e138c26a894f05670df44fb426386b628241f6837b143508e6384812b0cb907ce3088ba0833f027c093818b97261b4a093c09f024e062c27f86f4824f049c04f86c6824f027c1ac86f509fe01743348127033e1bb40e2c5e10377184c5d0419f958a114a0c5c2f1051a017404f801b003e19a4195813d18da0c2c15981fd03b6071206ec23703d9027e06e809f1726006c0098ad90145037609280dd0dce10cc36f4127827e1042092c0dd033e062c092812683730ce44ec418b83160e441bc835b1401067e06e809f06b6049c11c818b06f20e44500418b86b60d644f9838513d9049e09380dd06b628241ac8c76824f03741ad812713ce0d641bc89e4829711fc4bd412786720d64093837913ad049e1ad89d8824b006c04f80dd06b2062c27384150249037606e84ad037503760dc81bb098a049c009801b013e028c0b1814b033e11b40f682f101ba0ddc52581fd040e28ca06ec46d002607b414a801b06b229240fe8a31040e03720ddc35913e206e41bd8a1083730d6c4ff419f86b60d640cf81bb1479067e1ad8359147a13140cf414b86b627fc1ac814b037206ee522837b147106e60a583590376067c009801b013e02841ac8bdb098e0f9c12f8977147206e452341bb8296006c04f81bb17b6131c62641bb86b2067e52183771471052e0a584c106b228441bd89f08297006c04f83590376052c5ed825f03e61a5c0cf8a1083e70d6c1ac81f306f625e41298a5883e728ac1288a66837713140dd81f306ee282a0f9c0130036027c05083591452296452982510d2e2ccc34f83df0d4906ee009801b013e028c1ac81f306ee0bac0dd41f3938e084c1758a4a837728a41098a4883730eac358419f86f6085c514414b8296294c1bd8a6482970e041bb8a56824f0db435041258e0a1c342178708813f0d6404f8125070e0de44a34125813e04941ad8359072627b2092c35b1291027e1ad835913e227fc1be894a80bb01ec1ad801b06b20ee41f683ef13da27bc4f98389070a251c4f883fb0296115c2f085030c262fa454f8bd5099e01740c7818713ca26dc21489d103fa0d641f7835b13da01ec1dc83ed13e60e140a584570bc2140c5f48389128e27c44f783fb0c262f5454f84cf00ba063c4f28187136e10a44e882a1024608a44eb856f0572094c355405d895e00bc09180b106b20d6c4f6834f0036004c04f80a3021e275c4c4825300ba02a42cb819f0a0e049c092864b04c6191a0cfc1bb037212ca0a5c3fb07de0d641ad89ed00f60ee41f689f3070a27c41c4894713de0d3c00d80130c460ff4059810f13ae262402e80a908d6028c32e8597029626940178bc68297004c00d807b06b20fbc1ad89ed07720fb44f98389128e0e144f883fd0166275c23580a30d9e0fec058819f0296102c0f945978aba154c2ff8b530967274411489c288d70d640c7809b13ca088435243fd87de0d641ad89ed00f60ee41f689f3070a27c41c48947033e0a5461a870908d60ff44d2446b8046004c0c6814887fb04a4222865c87f70fbc1ac835b13da01ec1dc83ed13e60e144f88389128e27bc00d801317de25bc281853d0222178430e8597013e115c54f89a5031e02cc15089e487df01ec1f7837b07720fb450d43ef86b628221f6c4c5141d0ee615d807a868b0d6c1ac834513da0e044f9434586ee0e3450042bb86b60d644fd8377141105061ca814083e711b4011801b002611bc00f81f309260ee430d834517d22ec409186b30652076c15d8a80877311b42378bd5156e12bc61786b283e70d6420b83c1024612bc1f68be8837f29bc5d841bd837a06fc28240b38c7a0274367407b8dea01ec0f986ed01660ff42f0845507a20ee41ea86e887db2a145ea40b387da02cc2f043ed88a61bd20f9c6f500f60d640f989f107da178422943ed8a06184c5f483ff153d07ce1ac83f913f502ce1ac85030c262fa454f8123099e105a03dc6f108560fec374819b0dea114c2f085030c262fa45f78bb1153e2f54091802f01620e8c05986af095e0eac25984b10b020fac1f783ed0dda11142678621069e006c00983590ca22e3436384d704c6180434e81fd014611ac280807b03e6254a1fdc3fb0dea0f441ac84570bc2))) (q (q (ReplayFast.packedGroup 6 0x42e294810a896710d42294493862a17141a0425386661c040d940c1972a2ae2059c131016502b62e085428087094c0604013815a010c009448b80a22f7a238c5ff159e2dca237ca0d132a03f44a8446d877a2aec4e3400b97d2002c5f7446b87d6109a212c38316e1004e0098a748843004c26c41458026051220bc0130915024e00980928817004c25c425b8026096a202c01315a50ffe0098470804b004c0124347871e0d1a003c00709ad0ff60878c2481bb00fc06e418196960d7a0a6c187058900f60908181007a0532013c6090b32009a1e6c05517b10ee611686048723125c589435b8706255a1acc47d0072094455040c787ba115204fc2cf013d030e00980c701850d1662f83448023004457543459236247421887c481072ca442340138026020a18ec28112850a2e145857e86172afc2f042ef861e0b3c19f42ed862a2b8216dc2190a990aee16d8b4085730e041cc895a85672c5c35142af813630f2131cbff147d067e4b0819f12cd080e0588118833f0dec4b540eb86620d02067c31d04a6068a04fca3f14e62f1202ec4ff0c05008e1898c78803f0c5463c401b87122572009c01300ba006c31c869107ba038c19981b514e2177c00f842b08a1007e04f86f08037008c02e80130036007c1ad836d019d007e0cf8333085618d427f8bb880370174314801f003603ac1018012819f13fc504402380ba004c00d801f01d6033c0118629040719ec07281ef84f62612011c01f003603ac011816106b607bc0aa862501c6262c212899483df260407180e70c59033e067842b00ba004c31c869107ba038c19981890369033e04f86f100260174067809f0046006c0b0801f01d607bc21a865083df26ec4c7815501c61892067c6450d2210d427f8a1480f72bc4228405d8026033c0f7807b00ba0f6433886410406198202ec01309fe01720f7c0cf002607bc222809f00f719a427f807a83df033c00984ff03de0f9c1ad805d0cd219c41ec836d14c107be00984ff019e0d6c1ac805d0cd219c4336866b06da0d7452840cf802607bc06782b906b60d6413186850d121a44346836d06ba13fc5284263819e2b1415c835b06b2067419984ff14ba28244fd82af0576098a157c6e90de20e742108af484ff16b42f241ef857207bc34486910c8a0f541ce843508a2177c2d8868504730db41e441ef802607bc1ea823909fe3124073864884730f54009820309fe312407386be840710d40c48a3e83df0ccc37d8655086a055427f8a5c831713fc6184179855e0cfa05bc3d508a9004e05b818b00261b4c36f836d0dbe193c1ad80230036058434081551371004e05b818b152a05e404f834d0046004c1ac82ed09d2105a0bcc0b7152a062c0bc86f10ca208e4334843505da073c363418b888a027c0c540b784062e4c36980b702f207bc1f386d70db61b7c340839d07d60db40ce85810b660f22101c2030472111c04f4239869a1b4a101c447013e0b9436941ef83de0b941a681ef82f20d6c36f89fd0da503560c48ab8816f11b400d8013003e07bc11c80eb056602dc33b81fd0cf609e40728a6d03da028410140b78036007c07580e3064a0d2c4c2832704fe035405b427f84fe09e435340b7816e1a5a159c23903de1a040bc869b0d76038c13c8335161e020436940b78cc61a6405b80e504ea25b211cc17915b21b4c04f842b0d02062455c86ba83df2e1431941cf88a216d45c64189952e11420bfc33518dd05e60bc83d90da505e6011801b17262e3c172830517a5049e55c839d01ce0f541e6412589c211145f940cf827e11141c840b396522e6c202408381661a945c286e7062a073c06787090472049c32e80830a66163c092833a824f05e433a80cf0e12049c0f7408383121bd421e808302fd08e60bc8675019e1c2405986a5170a1b9c1668a7f03df07bc37a4179970a1b9c0e780b30d4a0c540c4801b17d2140c2c6812506760b3436781fd18d9049635282770d85033e5c286e7016608e453f865d039e1a940c486950e1a05541a281788167033c05986cf170a1b9c1ad8359095a1bd40928ba70136076c2cf86b704e61b0a0f7c0b30d9e0624011801b00260d6400f82b9027a124c1ae89a4824b049406786cf05de12b427084ee824b2e1437384470249033e5c286e7019e049c32e82cf0d2a2e1437381cf062a0cec2c58a71024e19744cd870c839f0cc436141838aee187417d8bf4824b049437a40cf970a1b9c067863d04f61b0a093c295170a1b9c0c4846d08de049c11c870909c61c3426a89ab03060c2a067c295170a1b9c236846f019e026c11c86f50e12138c26a82b2819f033c14a8b850dce062401180130cba0b3c5c3814905d2268a067c29503fe2e14373846d06b6004c1ac86b703de0ff4140863d095a2e9c06789c513860ee44e440cf970a1b9c35b82810c7a0624236835b0046004c1ac81cf04a2093c20584cf019e19d415c84bf140627d44d483ff142d102e14a81890046004c1ac840b09aa1c2423584178292105a235c46d06b60d6415c84bf140627d41dc8a16881711b40118013135625c450e8149019612fa1fec295002611b40f78189134227041fe89d506b2275c242835b13b207fc0118013095a0bdc4ed83ff86f6258c56f43fd852a2e14373846d08de0b3c14f865d13be08e427143fb84e60fbe12083ed81ce) (ReplayFast.packedGroup 6 0x4442f88a8d16a616544b98249076e12fa088c9511432085c088411d92a2286410b803502962a342f8811184220e241c840439432085c0218a8d0be20af40888a068087085c5a98595029625cc1248a1f076e2b6a020c0431396003c4e9804f1432085c4d680350082287c0a58a8d0be2013c50c8063022311e424b849e8083010c4e5800f13a6013c50c89ad042e11e4246808d12e603dc0548b53049e07542a983a10a360d9c006804103fa254411f8b97010b0afc4df406395ee281a021c9ad092a010c017802912e625441b98a07078a155c506404380c625440218229165d010e0318951092a013c50c89d30bfe15642908373140e0f145068bcf0b9a155c50f83a112e603dc054804280c7013c50c89ad01f6018c0b8816513d626fc15f89d30bfe157428d8c75071201d65888a0680c7088c23889d301f6173457b8a0708e60f1450f83b31419013e4d6804f132a27840318a0706e6254401480fb15ee274c0078209139601341ba8b4f00ea0fcc4df8165023e07d45cb89eb0a2e08d42958b1d1805018e0fc8c7d009f26b4031806d00ca01c403789bf12a2281c4e989e10052013c10485a314262bf451081110052082415085d9010a2832031c9ad023a272c5a489d306ea281c0e8806314262d3c2038a2113c20e140ff8237046a25444f5802906fe0a840428a0d05b21092042c37f169a25cc080808505b314642be82d914490e1608e89cb03a2284c4f08b4913a6013425384eb144a028c4f5834d12a2081c1bf83390f2d0d6e30289ea83a30dd450389e1023a272c0e889511692274c4d6817300520e1c10480550bd2022a0e8c42b009a08dc05180dd169e066617884e109e104764d6826913a6278408e8a0d169a0af44b98a070332284c0e88951046201041fe41d1849e00d410a810102e6015c5ae80851442145c54681d109ce27aa0ccc035033104764d6826913a6278401a811d142606664cc8951042a26644a884e509d628844f5837f154504764d6826913a604744f0819912a208c45914199885601e410a8107072e05cc39d8717045e066208ec35b1426278408e895104622d8a08ec0f507a200d403c8215072e05cc08e8001011a145c50f8a8d02950d6e07a83d113c226644a8811d042a023457b8a1f140e11fc128835a820b04144f5437f82ee05c45098b05135909a600789e0802b094450f400f802a254400781c986e6281a00ac1c913f200ac0078a07002a07c2100c4c3141907260078a070402072450c82690bfe07c2134c02b0ab22a345a9814b03ef25cc0468a1e839300ac02a820103920dfc4ca82690916145c28a8a8d01e2052c0fb8a1f08b2023459c897286ff003c108c2bd140d07260078a07039207c615e899483930724509839703f107260078a0700562c444df81f5022313ac4f5401584d2080400a814b143e04442608a188223080424c8395042203c41f2410589d6284a00ac54b0aa603c428d85ff091628641c781f8801f0054082800f12a20e0c0fc400f820a005424d8201039227e401c837706f22834509811115ce27ac007855900bf2a345a1805b89ca2882007c05b00be26544df8065001e2b020e4c105002a126c031820103920444506837f14262bcc5828a21135a14dc5e441c9802a121c082804106d20fcc10081c9141a0dfc5098ac115ce2bcc58289bf13d628844d68035023e059c2964105802a07c44a8810503f3131450641f183e2072450641f1805600541008107079a145c54685ec8393131400a40d9898e287a00aca1903f2286424d8201039207c41c4838106f60e144a88a0d13f2284c088801500822f8c5a980650a962654078805a802b28640e481f112e607e41c4837b070a25444fc8a13022200ec1da8be3002a03645aa832d081206aa0fcc49b00c608040fc83e588f22bfa074c0f101d217fc4ca410589360f144ca8105143215441f24105878a265408283e581d225ca142c40d14410416100841b020a093c4fc8615074219ac2a7856d0b720a141f284ff144919ae01885ed8296156e2608a1e8223126c1008111021e25cc4ca824f0062016c2ad85ed0ab20e844fc8a8d0c2a165450c46698832225a331c375140d198658189be8cbb26b401e85f0804f009c16d8973002626b232ac17302da26b400989be8ca30a4c162464f805a0e4c57c464b807e2cf2324c0a704662d422a8c2170aa1191e5d087e08c0318045c643bd95aa0ef2322c33305dd19061898ab082eb1114175842109e105be1898641178a05bc0ba8aa514d11906189858b0b1a29c42818a6902d229f2235c42d08d5027e187809e871b08944be4141871a050231ec055162918e61708b40891308b456641d98546076206ec48901b909b617d826c8c6b0c645fe463383e22c8212bc31f04ad18b60188b6e8c53177c5388bc081a704fc069417982f2114a312c3331109188e60585de8c430334615455f85962fd20eac031157a0752084c3dd0211071e60e80e10abd00660e181c700320bac16146018a06178425945c58866114a2cfc2730675166621d84528b2f16442e180c68b1f0cc4558457787d602ca129c15504a5077618c81dc8adf0ba44c3454d87aa1cca06bc09d0ed9005600a800d01ad141e199827b182630721e7c3db06da0f3a271cc0b0a6913660aa843514b9135e27f8493896a124a25cca97018d)) (q (ReplayFast.packedGroup 6 0xaf4503837d00ae0b6c285804b13d500d6007801712a2278407d899500de2d22013c219166d003e013801712a200044fc8015135a00dc4f08035132a014400785a10a3a2dcc043821f07260412007c9e1001e036400b8951006a26540288027002a26b400089f908fa2cac50984e514422a245ae837d1396281c03b8b48806b009c00b8951000227e400a89ad006e0af4503837d00ae021c28b8519152215f4013801712a201344f582d71449003e5b18a0d002e00ec01a89eb12a2278410f800113f20e3c007403b941a254408389e0806b005c4a882bf137e014c00089f9071e009c00a89ad006e021c28b8a911512012a013c01712a200544d6817102ca00d200bc00113f200544d680371662272c00b897316c6265401389e1132a25cc50680f9000227e41d380a9090a093c5b3811903aa148c109859b13d61824573838b1425009e2638a1f13c2072412a800113f20eac01b8a9316ce0de42928a130aa613940ec8a20802f01a401d8bdb002e04343054017932a00ec0348a0d004e198c4df8059000227e459889cb090a01a400a89ad06d60ddc0228a130772005c05140458832056a00bcb31139600544d689eb0326005c02d4027800227e459889cb00d200544d682bf13d60dcc503837717ba061c4f08a1304262cb200bc00113f20ddc285821313c1005600a8b2f12a100562628a0d000227e403c802d071e00544df8053002e272c5a38b4916ae27ac0378a2102d611bc24080870a2e2a441af83a5074e287c0228972802f00544df84c5141a009c00b89ea804f00044fc838f12aa145c54883470ab50056039866300e62d244e582bf13d6012400089f9098a28341c781c300ae009c00a8994809b00044fc84eb09ce284c5838a208097139c5104017800227e41c78039057e26fc2758a2509ce284c2268a2102da110a00aca0d01fa037c00089f9071e01e4007c11b0e75000600b8951002a286400089d300d208c40fe400193c2000400a8a19002e25440258461137e003c4e58b470c6627aa025c0151432005c4a8802b846e013a00bc017137e01d40008015143200ac4e58b4713d6005c4df8be513a608345828a1302ee07041c3804b132a004c4b985e91555012e01589cb002a28640008017137e2f944e98b0514260e1c5a389eb041a05dc4f0848f01f62db42ae40178002005450c8b05142600ac4e58b4713d605dc03c814f032e005c5038419011e274c115879b0093087c4f040178002005450c8b050056272c5a38079029e065c50989eb02ee121c025837515ee183c2068369002e274c51083f3041a117414a8abb0a760522015c02b140e2bdc021402b809a000400a8a19160a284c1c38057005601244df816d0116145c54685ed13c1012613489d30002005450c8b0514260afc4f580490509013610a89e08093120c0158bcb053e08645ad4041937e004c4ca4035810a27aa018c22313c10056000840d144211d401a8041009200544a88031139600ac5a18a8d0be2013456f8062806300042068041059612745a7840909e500560248001009601a400a89cb092a2d3c11481ed0286028a00ac0f1142601240208035000210345108475021e00042068a21053e2d0c0e9803112e6023400a89e0821f2a342f885d500c503c6000840d1442010401a8475009610241238b4f173a27841d089cb143e094414f81d30a9e2a342fd85f1178612da024c9d3000201242048b4f009f09a44e5404980820b2c24e8001081a13ca020c03500021034510847513d601244e581c1169e01041f984090466089c50989e112a2274c1cd8b610bde17cc2fa80f10b9e146c2ff863d132a25cc15e80130caa1064220404993d600d4000840d144211d40258049009e09a44e9822d13c22544015810f0812091c5ce83a1143e052c128854f151a17ec2f884b708be1282087c049045a254401589e1009e284c15f89bf00a605b45b4829103ed013e0248043045a2544026c38900c5012613489d300922544000840d1442012c175804d08122e7450f84f71449013601a8a13010a0e6c0b6879880930004244804384d2274a01ac00103fe00d44f580411396087410289510912274a020c495009100d60ff80010096089410d820f12a2272c4e9864b092a2d3c0a181ec800300044f0402995ee274a000c043140e000401a89cb009a01044ca804f143226b40148af31442043c50683810221043e1fe810f046608a456089eb13a610a44df4111809e286401a89cb009a0004020899500ca00a40998af3144211d40218a07092e0444250413383fe08841ad4111806a272c24a800100522b1c1f98041132a019402689ad0be217bc295811103da028c05085cb052a058c08689bf12e6047c0178132822303c400080351396010c50381ff04522b744e94029809e000401a89cb092a2d3c32484f4800301044ca821112a200044e98055009e286411189ad00520e240888a0d020e2ab2088c04f143226b401480351396096450f84730202044208ec4c3143d00060278a19135a00a401a89cb0002287c0218a0708e6041c0808a0d02232d944b94043808207c2000c04f1432088c01a89cb0002146c2fa8259053a2832000c04f143200d44e589ad00020964506400184460e640838b97000226fc0b882bf13d500d60208995009e28644d68035042e010c08e8a1f091a) (ReplayFast.packedGroup 6 0x19e434384ff00a90136037804d00c5029e1ea8450809b06741a8835706aa01342c48be70162161402b85a9029e0aec04680a30d6a021437f408d86a20d5435680850da901360ce804d17260222026c707009a1b32037c06300de2dec2b88a7917460234050c6930e0e1b340ce804c811b048c044867f09fe022e1ab868b146e19f2044c19d01460222037c06300de022c5f6808d014218c4051c4ff00d102860ce835506ae16042f08bed00ea11441f186d0811b022c0698bed00de189c33f8679062a023a045c08b0c4e022c046868a811f0d5c1aa84ff05022bd417e8ab0811b01bc29d8a79187e02341a8808f009a13544998a77126d023e1a883570d8a1834091840307ba2c7a046c35706aa13fc03a805f15ea17ac35482fd0b260c72045c06f033a29e41aa83570b02178403a8b5f01131b6402686c480df01bc31d408785020ccc5fd894280df1a4c0ce809d0d9a013400c8706809b0d441ab835509aa0132031c0630c7e196c03784ff152a1932037c65b0c8601a61ab8355033a2bd2031c06f02aa197c031806f02aa2a5433f835106ae0d5427f831515ea021c0348933126a059c2048930810f0d5c1aa817905fa2bd203bc35106aa0f84229827f075901be03b8a9500c601bc1a98357084e14342f180750cfd021625a83b080ef01bc32f407589fe114a037c19d00ad018e349819d00c501a6223893480cf053c31c406382aa015a029c33500a5013e1ab835306aa038c0274061956a2fa202bc35706a6015a02fc35106ae2e8426a8ac880b70c4c1678b1b1719014e073805280af00f42e4842680ab2adc25a86190b5a0ec2029c35306aa2a740da4051833a0d5c1aa844b0a9206ca027cb810b7501365c485d080970d5c1a98155084d01260ef84ab047d01160228a5b06fa298a022c39507122942021c6470fb1010613c8bf6807b0d541ab8580807713fc283403981ae240201bc2a30bfa075a00cc01902e9004e00c8012806b0064061403380321082018c019028900b600c840a805700641ff402580320092014c39d1841009e1ec8ab2803f13fc00f401797222e8200ac3dd141d003e08f80590a0100060078a19000227e400a839512a20dec0e44015801e286400a89510062009c4f085f50a3600a4503800113f200544a8802d002d00a6014800113f200544a8802d001e286449c8057092e0d842ee8a130be217bc2fa8a911586146c08185d317a202241ce83eb0b0a13a42d48a25144213dc5d2810113c100a64f5800113f200544a8800f143224e401385f50052281c28d838d0081009e00089f9001e286423b8adf0946009c503402986c203b2013c00f143212640144015806600544e98069006a2c344d689e10056009c503800f143200044fc85dd0be22a445448a2109d227ac5858a24806b2784015800f1432009c5038497002a274c00089f9045208b44e589eb006a1774557865c806b08a44e589bf00c2003c50c8497000227e41ac803908ee24e42ee85f10bde2a445468ac3168a25045a98be106de0e841ce83eb12e6092456d8c7d030100ce015800f1432009c5038497002a274c00089f9142600cc114822d139627ac59685dd135a17c42f7803d15861982019ca130056003c50c8027140e125c00089f90cd2118413289ac8057003c50c802b1396085c4f0402b83fe009c00a89d300d2003c50c8001007e2784110813313d6284c05381850912106420a8c7f1245009e0148015801e286400a820b13c1005600a8a1f13c20dcc5038201001e286424c800113f211dc59d85ef0bce03a44b94015800227e40078a19093211dc25085f1152200cc4b985ef01d22782007c00f13a6013c0158a1309d600544a8802b14262bb44df8035135a047c00089f9006e009c4f581670b3a016a01ac01512a200ac5098aed001e00d2015c00f13a600544a88373140e126c06e8295004e00044fc802b00ce26fc58185a50a562c044d68035968e0b1a015c01512a203745ba803f004e00ac00789d3000227e405080a304b62e4c09282f113c227ac10387ed111a225419c83f8805700544a8800f0056274a013c01512a2072400089f906ee07e200ac00f13a600d400a89eb000227e400789d3004e00ec4d6817300aa193c025403b802a27ac00789d3168e013a01ac20913c1009e0828015801e274c02a800113f200b449c820d002a272c01a80270ab21574548851b0b4e2f340458a1302c605c40b589ad137e04845888555140e2884303848106be2c241ce83f5056500d600089f9005a003c4e9837d140e2c4415e8035137d009e0138a070076010658889be8077009c503800f13a600044fc802d057a00d64f081f51329009e00789d3041a2b7200ac043001f00044fc800f03fe08c4115822f12a2272c4f089eb005a00541be8393140e284c58882bd137e26540b58b7300be145a00ac015135a00044fc800f0456272c242823112a200b411789eb13c207fc0e18027140e015c3168973006a00044fc802d091625540204027800227e4007823112a200b411789eb13c208ac4e58027006b145c5468c7b0ab5009e00089f9001e08c44a8802d13c207fc00bc48b03e1005600089f9001e08c44a8802d045e27ac4f0822b139607fc0b880270aa6146c5b9899504220df4156400f93c200d44e5800f002e254400089f9002a26b407d8215132a)))) (q (q (q (ReplayFast.packedGroup 6 0x13202ec31518022f12026c077007a013413d88f300ba215a026c077009a00f448e88e110da09e460e889114e2177c25683dd08a210ac55440a38632068a03bc077007a22040f288f280ef01dc01e831509fe01bc2cb8340814311545478ab680ef023403b408f8a062562046cb93009901de01e88e103ca21b2007c4bd0581000e001800e8017000c005407180061422037c3330662215a02ac4c9095e0152035c4d50acd01a655c88e080bf04ac638404d807a2e1402f891d11e61f4404e8909059e0c5444083330099017e5c2808f007a01bc02f860300ca238202fc4ff11c2307453885df00be0c8418d882111f614ec5c5891518be023202fc4ff11c201dc035805f00d214ec48a83e1038e02c4288405f983a150428180711122017c1f1890e80d713fc4708c1d14e2177c2a0850300ee09e4448807100d214ec48a83e100d61142038cb8d0346025c47d80b1185a2452037c03d00de180c03b88e101c20cd4038406f89fe22f4470806f048230740708568811f00f4436885709fe165c5fc408d87c21142044c0e1010b09ec60c40778f861ec401dc315007501c60358bb680df0a04629406b887e243a034c82100762032032c4b91839017e070833500fa09e45874055980a13f201ec775007a13fc3b38055064a1d2a02ac775007a13fc3b38a950e4a1cdc3ab83350e6e0c840cd8ab901ce090402a80ef0a82141439e85030c262b5c1798be906461d7c14b829b133a033c27e4055848209c41f6403d8e6e00f43ab4053956e014654780b6809709cc607403d81ce00260778996800b14d430880cf17a9000e001800900aa0012018c1db174d0016004800506ae0d54025819b15e9000e0258009000601a2003c09b022d000e004804b000a066c1ab835500060c842258583007a14f430d85e103462a7c27d8455016230e40d084af07a20efc37b400380620014190800503360d541ab85830c36012c5cc800500120d541ab819b089614f40d180b1009600f42f0845507a2160c30d83f3077e2f54002800906aa0d5c0cd844b0a7a068c025803d0bc211541d480030daa001c19a86bc800f00141aa83570336112c29e8a7d085601440a781690ca60bd40c94003809600140cd835506ae00242c1861b153e00f42f08455089614f40d183a914fa164c2a4846908ce000c231845b08ca0ccc02f833f000e012c62c4031824600c2003c2a1019e001a025c053000a066c01e85c900ca002417582e50c9a1b7433f843500950196002832106aa0d5c0cd85850a6a068c01e85c90c22177c2de805700c2133c27e806b0056136c032870316521b2a035c4af099e02c4004835106ae12a424884f5078210ac228840107521bda032c35706a6194461b814f167e109c256842b09e9018627784a915a200aa02bc03309de12a4266802a80a713fc004404f888a0662018c00503360d5c1aa806080270d8c0a44009800a066c1ab83550d2616042a08ab90d81001602b800500121c1c385842f0de5002602b8693033a015c339804f0026196c0188baf001218ea009c057002619cc30686e5066601da027c01300ae19cc0278ba30c75013e02b804f00a61b02027c05707b61bca009c0570ce600141a9813f0272196c04280130d260674004863b01c6262c018806f00d61bcc03f893e8063067437f83d7009d002605880570ce60d441ab83550196032400486fe80270694009803100e201944dc816d1291021602b8673010a2a2c372408580ae0214199869280ef1a4c03b870a810b015c38580570ce604fc32d869300ef05540284057800a015c33784330ccd01be06280d10049015e002805700de01dc32b842d0cb101de21d84350e0501be03784ff152a193421f86d080df2a545c5835706aa01dc0ce8585007a162c2a0806f0c9a1964534841d000101de32184350d1d01be21a86dd0c8a1b2a031c4ff062a060c0c5405f862a13fc1998455068203fc0da4057800a015c02f870308661baa02fc439085a1bba02bcbed00ae1b7421986d080af0d0c186813f08560d5c1aa84ff00aa067419980510b0a053c2c58c550325015634784330d0500262c286b50b520212002c009000a015454a86dc80ab1c2c051868e809b09ec15b40098cde0016002865f000a0024332819d00c6015c0a782e3058a0c145be4009800a19cc051865f000b018c037804d00aa2d7c02f80050c6218dc27f83d506a20d542278bad0bc201dc315400582c6001436a83e10012067433f40778b560cb40d383ac801300f45744005801200141ab845b08ca0d4c1aa8315014613fc047807515ea177c2f082fd0b62171c3098ab1084e13ec0ac85310bf212dc1f0807701ee0f2a02fcb5f00aa0d441ab83550c761bfc372805f0d6a12d405d8281076216bc2d6856104ae0c042dd405f865a06aa02acb5f027a04fc050813f027a015409d812306a20d5c1aa808900be1b6427f8af506ca24ca02fc35106ae100c2df85e1011a017c22783e10c5d023627f867e80ab1bfc36a86f701861b22026c06f00c601345f68a99175e02c41a8835706aa015437f86930d6a067425a85850b520ec202ac0b106ae0d5402a819d014616142d4808c811705740af8034809b018c037804d01a61a4c09e8123011613fc5af867e81a71a2c349860d00aa162433f867d018713fc02f4055816203241a883550cfe) (ReplayFast.packedGroup 6 0x2843d4884d0666136446b41ff97822a5c0e841f987ba1d420fbcb93119d07d62da8a5483e30f1c235407b87aa0e7403d41ed8b8a1d8a0f5c42d03cb10cc48641df87b2206a085c3dd01ca042c0e841d983b21faa0ebc5030c26075a0edc1db0c4107661f38b2683af033c5da41d58bc217120e9c27b07ba175a0e8c3dd08a1003e1f3800e83930f9c06684bd077a18820e3c33304c5070e19a8a9a83830ba425684ee834f00cc27741a587ce032c5d941a1800a2a0c126823a833f0f9c57741998ac609b20aec2eb02ba308a0bcc84b02f221920c1c191013607aa0c0c82d07a620a20bec27d04e622220bdc09b05cd05e60e5883c81ab035455c4175888a2ebc09f808b032505ce048802482e30394071878682d70e741e9823882d3053c3284167895212ec264416589aa02ca08fc0e7183d03063e687950f660e7406083d30f8d002e08f800a82c309cc1988492829b164c62e4139895200aa095c00102422e1409c814d025629c42ef843502c211420afcb85000204840af84ff1039058627f813a82bf048400081390142053409585410a062e3427f88f6829b13fc434413989fe2452062c0c5171900de2418036826f0b3c1408c6482430284090412b947e315c4cd412180022e1409084350966177c538812b10be214c434809386360b3c0494121922a21ec481831506660482095ca3f02da2372090c2cf024205e2094c809024a1fea090c43f1241036e167830f0675035653983110662167a000c00109fe0102062c1290df9014645b8bb1103501060288a95008210d4062839d07aa11442ef85b107920db443340c5886a0e741ea812708a2177c2d883c906da236a028c0a100a1029e1ea80d481430a3417080c480a3051c0208435014e177c2f08a710a0604e44cd8335100a2e34467404190da049c470401589aa187a000c041000205ec00a84b30bbe17845388613147e0c540c584cf07aa0284030833118a9005618a806f00a10006000804101b6013421a84530bbe29c451f8121002a1caa090c43508a617ac2c983310241036e0bd80db025610d422985df14e216c451f839d07aa08e4428412b80de215c1778315178a235c1698180824310d422985e10c260c540c5833f099e0b2c03040db86620c54028c33f059601842678051186101ce0998848800301cc020800101b610d422985df0bc229c43098a3f02cd036e02987fe800301cc02080db096617842818c610c2605340cd815f176a18e41d180010b02107c5888a0881b705340df884881732adc3f94073808201cc49d843508a6177c2d8839d07aa2bd40b9800081270cc40bc4073816e17ac2c985e100e604ac0b5809280e7215c0a6880c80db0e7457d404180da010407a81010011010607a804d086a0f8422885df14e20c94039832715ae10d41f084510bca149c05c80a102d201f402040b9886a0f84314845080e703d406d8bc1017101b609b812100da0594195863918da01cc00e816082cb05c421a84530bc2140c3098c5b02da1fdc2818bb1114904de536812182ea01b409b8a95086a0f540b2816d024105d60368137152a014c45e413780da2e140b8843508a617842818613026e1fda0b8c1711041051e172834b060a031602b844702dd024e2ef85e114e2140c55c817480db060c0d0806d018a066404980f385c22d0459f8aa681930e742c040c5807a2384064814710da317c0c2406d8342060c0cf8199086a114c2f185330bc2177c1468329018a15d4165806c818b20140b687da80db066c309850306522f545f784af074602c42c28261048a0004211817d00f2044c0798bd700da03120d0c18306520d220c1c183064a06845c3819883430c940cfc8e1030e21b20c1c183064a10d422985e10a0604e40cb816d171a20120ccc75102da1cba0cbc85b02da233a0c3c623016d06160738c3a830702dc2f08503064a20845c688fa8303024c443416b8c260a34194818103b60b740b582b483030ca43f782e1011d05ee2c885c3016d0286050883e82ef10d40bd41758fc62e344314173883e0f220b8c1bf117905be27a82c5058612b459f416d866a1362002c58b000a250a0b5c4cf03150536189833302de114c0bc814d14b905a6050883282cf2adc3ea4165975a210a038c07105120fc20afcb8d176221020adc439002d05661388c4081770f7c1f08744817325d405d80b8808b08fc2e68044829b059c185414b89fe137a0a4c18f02990516190857882870c4c0bc413b87aa0f644854133866204ca09cc7db171a216a09bcbb1171a22aa099c27309ad04ae13b8bf0824b0cc413989428243229405088dc82370c6c5114119862a05e2088c5e1011f184c047410f852600aa047cb99011d04362a08a710a06184c2ef852e820f062460e41058b3216d45f5410381de2634080c0e301ca213a07fc329026d00561f4801481fb0b2c5e240eb84f603aa021ca8f008503ee1ec873081f310542e6825e81ef21ac42d8b290fb503c6486881b165223d2046c3e1011903b62f085eb0b260172074c54114e2162c02e40dd986a23d206cc0d901ba0dec1a740dd94020e544a440d993da27cc1c4894681af039c4e740d387aa1dba068c76517421d6a062c28d0591006e4b4814100362932022c045033d030e4898ba111ed02660e28454811b144c60e4077895a0bdc04c404d811a)) (q (ReplayFast.packedGroup 6 0x1c06f8027066606d42a08a710c26162c1f38315178a0d04165808301e20624256805481e30064104408382e206ec3fa40278faa0c440134007800e05c404180f1014605343ad8c3500321d92078c723029a1f6a041c00701e2020c08b8603132e039c076845507b21d4a08bc60302e206fc3a0408381e2001c08b80190342020c06341a182e22eec420411782e21cb461a80190e6903c600380f1022e05360718996822f265c073872081e30c54003871f07ba1f541408ab306621f5a067c29b0341028e4218bbb0e5d001e00c8006808705343ea40278faa1f5c3ee833104e6009a003c043000e028c06740dd866a039c1ec8c46819f079448c40a3800e010c21c80a302e20372051c0070872010c40d4007808607640b884530bc2140c30980f111f2207c45d83190146078405883e7000e223c0cf81cb09f6033c51340f1808603c40b884530bc2140c08b8203103903c602184530bc2140c0b881db165222ac63480b102e20f9c003819f008622ac22985e10a0607644bf83d901e1076e22985e10c2605c45d08810822f07840fa40438086045c0ed81f3186a229c074c0e9157107ce0b888b102c607ca0fbc187003d07ce0b8800b087222b20edc117037e30d402580ed08aa0f6447241bf8096007a0ddc125003d045e0b881170fea1ff40f98a7115721fca08bc1bf08aa045c1ec8826822f045c0ed81bb0a81076e55c81bf08a610e440341bf841a045e0b88817037e29c408b41bf82e2177c22984391025045e55c801e8087045c02181db108e06fc43c41db986a05c442081bf10bd010e08b87df02e2010c05b411783b2045c0ed8207010630d40fb8454840f1f8421687e283ef0f6443941db82e2218421c885c822f0f9c08b81f70106114a08bc17110821f6418884530bc2140c3098c690162045c27d809b164a033c62541d982e210ac0ec81db040e114c2f085030401081e0ed81d9103a10ac22985e10407184c3fb420183c222ec0facb29115507865d88c67122604c447b41db83b210ac0f084530bbe17842f58a710c26164c0ed805d157202e20edc42b08a61784309833302c607d4320800b0626114c2f086130a06076a0fac171102a2adc3fa41e183b210ac0f0820703e9020e2f082010a06020a0fac1d9085605c43ef804308ae0f7c3ee41e182e2210442f81bf0fb10766215817103b20f9c22985e10a06184c0f081f51742207a0f0c8111156080c63441d9885607641f381e1041e1784106861317421ff2107c42b08a508362f085eb0c26164c09282099742202a103c207108e2ef459442078856114c100c5e10bd6140c2c98b29024a21520fbc1710086114a0ecc42b07ce078421581f702e21fd418a8ae104fa07620fbc42b02e21f641f381e188a6178428181e083eb080c05141e184063182023c445027e2b9420884dd008d076e06784fa83830c542c741a3838a28ba05cc0b91011005e2168016831309cc13b87e683071fcc0e587e882e304bc14a800502e210cc216820110e505c60b881c108a505c609780a102e204bc14a80a114da210c18a818306620bc40028a2f085a1784558861316d6062c2568c0482e3013c423412f852a060c19a820701410236462808d0e91022e16f808a80170ccc190819d08a6273c52e85e10a06184c0de8a7d0346002c27c84fb025e02a423d83f7000616042fb839f073a12da0a6c0530fbd05160a685ea826713fc3e140d789fe1e2a02cc0590f2501062a0854300821602047c1f508a100fe01f8b5880e705c45bb405988661e32020c50d03c100c655c83d903110016536801f01ae01340208005006213fc0c34031828a0bc403987e309fe04cc42483290062023c02c883a80e72f9c039414580021e4a002c01f01ae0104026887b0df2076c0b182f103ee20ac27f8005118e0ca4018808f113601662c68a3a800b13fc1898331024a00142c6814514e2140c02c8a6883ef076c5f388c709fe012a0edc12b0f95010643689150082013c48c83d5157229c42ef81db121d010602087c283ab04843e5414386520c542f085eb0abe023a088c1430596044206bc01f03aa07dc27f81f7009a080406b83e71572303c2a082770c262ed425782c1113907de0fb8201809e02820fbc919157229c42ef890f07b2076e21c8450821b0c8408641d583aa13fc43641d5803e013443681d506620c5455983d910e9075613b82731076076c42440c99572150428180cf07dd0146028890a803f08040c181f709fe08040c181f70306213410081d5003e234c064801911a903260ce8a2f07d603242f0401f8306082400f820b801e0722104c183109a180c3a741d58306235a00fc183003e233c5c98200803f060c451884d0d7208040b183330622007c401800514e229a40da88d702ae002c28181d511a1007e0c1884d0402058c46b815711aa08240c1884d04022dec3a788d105020f8c00f420980a6234a0f0c3c308d5060e0a4820082230ca4088807482930bc4147828d18da03cc0b78149095a0784202408b851a0cac09e85890116060a0abc333062a06742168a2f15c2046452e85df0bc209f40ab861305aa062c5da857b09a2092c145420785e20a3431c814f02de10ac52e41c18bc2184c63584cf038203ca02cc1b5001701640058a7c840b180c3aa41ff886a07fa100c1470142233c27f80a1119e) (ReplayFast.packedGroup 6 0x8e00580230ef100be00587870662002c3bb80d300b201d2011c00b01a617143d1400f801e002c0a3400f8016010c00787ab0016010c00787bf030e008a007c00b0046010c017800b0086008c19980a1001e1eb43dc830f03461f2402b82cb16f1003e01181f70046002c0c38043061e003c22a81a30bd61ebc2c980fd00ad00be3d8818703a9008e5c2800b00861e1c00580430f261e3c05087890f160c3c19881a30f220f5405b8ab30bd609dc2c98783067e12b416581a6801f0f543d6400b9726000e00380c30006003c022813b08aa177c2f08a710a06002c55c805c80170114001813b08aa17843098503000e11141908a9f09f62fa45f784cf095e048c05880f88007003c031804500160e84003800307a20332001c3330626066c624802308aa177c2f08a710a0629a46308a6b005e02a45b3851f037a000a005c045000e002c00c833301be01540028143145e171406840df81d2007c61a83d901a1002e02284550bd6164c3b582cb0bc2140c53581230bbe29c4534814f00c6058c0c9842b0666034c00540cd819a12f41df405587aa0f6447f400f800e015425e862107ce003c599808d009e2d3a02ac04505d60184267805518e61152069c3190bc20bfc2f540d191ca061c48f40cf86620442022c007170e011205dc7d30fb20c3c13b833c808b001c05d809b055e0bdc256800f15ee011406740bb800e2e4c06180cf0176201406e87da819f201c3ee8187104902ee00380c3019e0f7c05d80d104ee278a068c0dd0fa5033e40480dd0fbd02ee00f87d701761fa2061c4bd019a0f9c1df40bb859a051422a40b9866606741878c4918f2115413385e10bd61414309859318620a645e240af86660cea055c3dd01a5026627f82ec811b07240cf408b97ce022a043c163025501b600f88d880c70924003405382c60282002c2950009010e0b1812080030e84000403782c6057a00bc0f50205001e5c98037002e001c0b88043117222ac029874307c211542f0861306362e8427c88bb099e11145724053806e010c0b888ab000e22f40d180251175010e0298037002e05c447b891503460064489403780c6013401b804300c6005c036808701761152043c171062a010c01b8063002e01b40438333033a001c2ef85e10bd629c4309859314d206d45e28341029e0b2c166808d027e11140ca818b176a133c14c82a1053e12c420a8587157618540558267048626c44d985ef08661292046cba1011a229a043c1710c061d02036c6030e8d018e00380370086018c036808711860f7c0ad80251191021e00380370086018c0368025010e0f7c22a80918bbe16c40b5408783462302036c171116622b40b8819d0866009403688b080c705c401b8017000e22bc46381a3004a2312021c037002e2114021872907c205c4420830f08aa17ac2c980eb107d010e0038037109205c442081a3004a211a01bc01900a600dc199801702e2010c494890309aa052c13988ec8087005c0b18063009623aa01bc01702e2014c43d885f034621e2012c2eb02e9005e012804d002e010c0b888ab0346006445d4017802e010c012804d018e07b200bc025009a177c538803702e2010c2f08613010e307400c81f911be005c00f4037800e1784309804302e2216c18b81a309f613e443584cf09a604fc222841510ce2aec2198a2d136a072c0e68036810f006406840438032021c06380870086177c5388c290bc2184c0b888411742211a043c043004a1d240438a2f0099021e0b881c50e81010e021808700860094026816300c6006404882730ea90246607875480c7068c0ab4043804a010c1ee80250086018c140831115660cc400c885480c70f7404c828106220f745598331003d010e07d84550bd6164c092872a804b001c0b88b7b004a010c42188ab11762e843088a7115722292021c00716f600940d68307061a2e8c09a8123187e032c0b883e7034a009c0cf80df0086018c04880b9111d024626a8ba10c22185c5388573036a0bec31281cb054d018e41b8159109d010e42d88f9003e0cd45db842d11f5009600381ad060e2e8c09a8c3f01962dec0218333004a037c62383d1173d009605780250122044a021c00716f605c40218841108e2e8430d85c3145e2122021c00716f62e8c09180cb02e20f9c0d2819f16d6030c02184d5017220e2021c4df00c60cc402140c3803e04942c68613014502e60e589cc81472ed4041c4af077d010e00f82cd1069009e05781730229001e00c8007004e010c0b882010a0614f42f0861d08aa0f5406140078032028c01380430336001c06f81710236020c61a88bb11be0cd455c824114e2151c60a83028147009c021817110b6210c051831907ce219c1ec84550bc2140c3098c6909f618d405884af08d9020e47c801f021a306a02ec01f1652237a021c0270fb6206c06e8804804f009c003804301be0ccc0da854114e2162c624808300ba05c41ec88ac81070ccc18980df036a29c42c5834103ae150202ac3d907aa21c2021c027008605c44208c350032211a021c043003201542c685e1024a215c517885480ab0c4c0cd8503180229ac5948855066209cc067814a8087007c1398331062605c455983d910b9009e013800701be010c19981b50a8229c4309858b025231241ef87f9024a02e2021c043004f009c0778006804f))) (q (q (ReplayFast.packedGroup 6 0x1c300806f03b9001e0028009000e00041678043052a002c026820b0fc6203406a87fe8017001404f843501261f5a004c005001600040048005009a03bc4cb800d034600640178734802f0f742a6400d800e00140778997009a068c00680ed00c601d2006c0e70032202a003c005000e003c0008295003a082c00682cf00de046421f88e71186035443a400d800a001c005c00f052a082c00e800b00021e4c3d8804b0f49001e0008005001a00c4020804d000e0b3c25985eb0b26313c17c4007800a001c00b8059050207043c3404180620014006800700021c3c38d80930e5500c6002800d000201043018005000e1c4438d809904e61c4a006c03100020c3c002853b0086014c00683dd08aa17ac2c980eb00321e1a029c0050002180c006c005006214ec02180190019010604f804c8063013400080050062001c0d180410e6a1e444238137018d0106002809f0c061c62018c001009a14ec1878005034602ac22a85eb0b2600c439a80eb10a900c600280b904090006018800500162e1400e80010f8500c65c28005005303bc4cb810100a5005e00280070f090026002807300110036002870f0e26037438b400589fe01045c2800d0e5e0f740208b85002e216c00280a1009e21ac216800d0062015443484510bbe16c439781010052219a02ac041170a005c42d80a1027a0cac002804f10d610b400f800d0e5e14ec628805d035d00c60208b85002e216c00280a1009e21ac21682f1001a1cbc3ed8451064200c42f088430a06025c5f48869024612f407f80f2808301041ee8017003e010402a80a100c6041a02ac00d009a010400b801f183a29c42ef84ff170a005c02a88f48083005c00f807b001a01a4050804d009e01ac1f58067033a0cd402081b2810703cc636828f095a3024202407b801a01a4050804d009e01ac1f5842d00ce067422885df14e2171c2c281f1036101ae5c2800d09fe1d92034cb85002e003427f875a80c710ac023405d8162042429481d080ab10cc0e840338ad60f3a018c42d011d00be0728854802f2e1402a800d09fe005c38a872f009a1d4421a8030802f13fc0068055020203bc02683dd002e130c4c884f7005e07fc4c987ab00660d14083402f87ba003406b802f010e219c21f807f039e042c3ed853b18a10156006804d008e10ac27f80550ea21cbc018c0310ec5015608083dd08a2177c2d88055020e0f3c46d4055879e219a029c75101ce1cba023c2eb155205bc254810e805f13fc427402795c62e0c0d4400d970a00340028047004e003409984ff0003000448a802f10422e3429a8a7100d221b2017c3e7019621b403485410c2600bc1df8919095e01aa013c00d000a009c023c4ff11f5009e27f8027001a21b441080690a82140c59480191231009e27f8027001a21b44708127122900de1438a7b038500b62158576804b00b4012400d970a0032012c1390991008e1ce8010801b011c006802509fe028401b83e700aa008c21a805300ba007c01888f480bb055406282cb00ad014e0aa8053003e23e419a805e80a72e340bf853911be170400a40238f6a1eac0298ab90a82140c0118bee80ab1df440284350062206a01bc0370f561efc3de8433014d014e1a280510f81009627f8047004a10cc21a87bc804b003402387db0142009406b81cf07b2219a028c3eb02c9011e27f8047001a014406182eb003207ac03084cf00a611440ef83d90642236c45b8ab9019214fa029c5df0bc229c42818ab900a90146006804707ce219c3ed843307b211442f0850317de02c400c80f7077e0a3c0164047803213fc0288047001a07ac09d84510bbe1784538850305d60184029814f03660cd402ac05d1009014e1638651058a105c182830905560972028c4ff008e00340f5813b08a2177c2f08a710b62140c0288ab902d62372023c01909fe00343ed886910d6066c21683eb00f5009627f885a8023135459a400d808e00941f380cb005e0efc22383bb098200b45ce84f509da132c006801105d207f41644047804a009e1f380cb187e06940d68ba3060a0c1c09a802705d630ca012c4ff004a2a5404387ab01ae2a543df87bd07be0674073839d06da0f2c2d985b70b0215241b881c3170e108c3d08a5f096a0472012c4ff004a2a54434886708660f7c0488450804b2a5409d8a95004a07ac22885df14e216c455c88dd02d6236a022c047175d004e009801d00a6011454a8197001e01140658013086a114c2f0861307ce028a022c013003a014c0058045003e05b40a3885a808b004c00e843508a6178428185df14e2014c00783e7147e1f640828bef10c2008e058802e803b004c21a800f07ce0c6c00e80cb08a61784309808309f5007600581470636004c21a84530bc2184c27c84cf09f612bc2f585930bc614cc3008295001e0f9c160820b141e02344d789cd02460a7c0c181770176077a009cb850016028400987b50f120074073801e803b002c05089cf08661eda009c00b00261e2c3d580dd0f79004e007800b0142082c1f3830f0026032c0d1801d004600bc1fd87ae805f0efc0198ad10059008e007800b0142082c3cf80dd0f45007600587870f0a0cc413980591561004e007800b0142082c19781a3005e0ccc01180450856004c3d780e90efd004e00e8033081e004c2094045813201d413980ed0ef5) (ReplayFast.packedGroup 6 0x2541ba802501ea002400e818f031a269c4f3844514120ce402e80d70262023a003c079095a08fc5a7800713e6013c500400780b2001c4f64099863e072c168812d09aa0aa400a407380c601cc037c06f038e019204bc0f7038e00b2044c0bf096a0eba040c0251315001e1ca800680ff02040034069886e001a033c42f000d01661c48006809f0df4003404186f6001a01ec06900d900ee08180f904ee019a01cc43d000d00d603f800680672b2c082402586da001a011c0e3012e02aa00dc0d9000d005e00d800680130024001c0170006028200bc017009e03c400280af013200cc167830f007a03ec07781c701ce15bc0204017952a013a001c04f000600f2003c007170a028a005c2e909e9001e003800b000a00e418781088017002c19980c4801701640038039066e005c044800b00b5005e06780070072016400c8047002e03aa003c10b02920094085800700760b3417589d504ee008a003c10b174e0bdc256801302ba001c2778035170e0ac40d4410b862a042604483370142033c0628023004a042c0e3810704ee03ac01d805785d2015a074c06b008615dc02540e381c60b4c168808e81c7018c167806a81b70cdc07a800901de038c06d81091309036e19980db01c60cdc07a80ef059e261c174810081b72fec06d409f873a2a1c5d44069813e03cc034801901a501a604f80f305d6000407b833706360a5461a8ba109aa00bc30886170c3a001453885c10b260cfc034809b005a0fac0d9814f02f606442158448813f03dc04f802c809f03ec0278111015e044c04c8ab90a82140c594801901d1044e0a48111809e00cc05780fb157215042818b8d0142026200fc05d017600bc606801e821f0c5418f807a821b0434047831300a90436187831900b9039607180e501ed008618a8273004101a6034806d059a00a2085c089004a0b3c051410980da09ec0474041820203c407d82770081025e04b82cd00e5006e084801b02820ae2084c01b02120e3c1bb89648213257c1c18a4e820f10c4167812d04a5041655c802880bf055402f400180023042081c00102f9030600080c08073000401c41018002078a07fc0010f2903f600087a681f700043ac40f9800222a207bc00110b103ce00087b281e300043b440ed800224ba075c001124903a6000877281bf000443f40dd80021f3a06bc0011235034e00088f081a3000446640cf8002249a066c0011101032e00088308193000449640c780022472062c00110ed02ee00087e48173000443e40b780022192059c00110dd02be0008738815700043e240a980021b82053c001122d028e0008910813b000445a409980021d8204bc0010f75024e000890681230004484408f800223f2046c0010f01022600087c6810f0004425407b800222fa03ac001119501ce000879c80df0004450406b8002222a034c0011111019e000888280cb000441e40638002224a02ec00110450166000882880ab000440c4053800220ba027c0010e4d012e000889e808700043f8404180021cfa01dc001113100ce000871c80630004477402f8002203a016c00111e500a600088e2804b00044804023800223a200fc31504ee0b4c057401d81ea0012009c01d000221940008909003e22d4105806d120a004c480401f87f601b200ec0011886007441887e5003e0064417401f80020fac00f882d073a16042d981811052047c407401f80020ccc18a83e70416203c40080e704e60904175826b004a05a40e1401d8032000400e801f125e21fc00088f10026249200fc00118860004011801f1101008e1f58131008e10ac011401d80020074440892f003f2ca427188f2803b000400e887f1256082c47883fb1195007626a83eb00c602ca00bc4d50059004e55c839d06da0f4c0738a9c8023000445f8c4511f9003e00086e2801b00040bc400b800224443b6827b11d1001602680038002000c002806d0eb20026000809c800b000c53c80010ec221940708c1d0a8a143c1e7890080070064000800510b2000c39c827b18220024425824100020394137803310ed002600080050e72000443f84d507d614ec43e8009008e16cc2df8001085610041ae88768013000442c80e5079e21da002c0190002000c00280091852038c2a2850f079e23a2004c0030112001600080030666067418d87730eb2039c00487710a761d341208273000900261f5819d0bb6152455c400397260004437800100061da2003c09503f630f2001c00111c60cd4070819d0636000c45f8275048200160028505050e0bac0db4005866a159413740038002000c000832d033a0fac29d8917008e10ac0d5839d02460042001ca9912350006000801f00120cc40e98007001600140b88b850142000c29d80090002007c026800d0e3e013c067842d0e690036002812f000d002e000801f00120cc40028007170a0284001800b04f600ec00b85d6801700140038b850142000c026800b0e66005c02780b7073a1cd42ef8bab07d224f2005c001003e00140038b850142000c026804f030a10b40c3876e80132e1400280070142000c0144007800a001c0098001003e218c0048005000e004c00780010416012c4594009800a001c0098001170a23ea003c001003e001c19881d30002007c002872d01ba1d72003c00500022e143ad806510b500060008009000a)) (q (ReplayFast.packedGroup 5 0x28fc0054009800e00cc1b8800901a200944ec81b913ce0ba401d400987ce0dc413989d9004a032425a84c313b9001e5c2800507ce00cc00380f900f6043c043801317160274004800b808a0302004c331059e2de2003cb850066043c00283f307ce0f4400380a7015200a41ce84b5156e0904308861914e216b400e83af171602c405e80b5011e2ebc06080b3033a0cd40e1857f0b0a05540a9815100e1001e00283e707a2001c018839d156e18642d68089003e2e2c01e400782c209cc1f38c0f01710016004800100060014003801b088e00d44a580a5095a002a002c015088e2e4c0008015088e001400940158012000400180ef01ca267a004c001009a10ac0048067008e0372004c03900d203b2000c00114da004c04580a08003010c0008a950066002405980d7018e023c03d819d07d6135404f80a7034a0042004c0010066002404380cd004a0bac1b880f704e60082004c043000200cc54a810f05d6011c1b8806109ca0054004803b004a0082004c09b0011008651a81b914810056199819d01a200b4120827301ce09ac01b8020800300cc0218a95021e006c025800101be01d404980d3059e0352000c001004e021c06680b701ee09cc21882cf025a005426a8099048201bc2de82a505d20662013c027059e041c02480d501a1009e04e806d004e0fba025c0b301ae031c047802902aa135430f80ad0385012601680d3020e03da021c013028e0bac1a6801280670c945c38012804f01b4139809c8023018c03d802904e2004401389c0802f0af400b402f807600a403d827100c5004e00980c7005e007c0238019008210ac06b8051011d004e017804100260dc4001804d01de0394040402f805e0b2c041802f0036038c16584ad034e111c27a402f8036007c020802f000204340198b8d00b614d429c8a710b82010c07b80cd04ee0054032805701bd010e6378ab9005900ce000806d016e02440e3805f04ee024c02b806a805f02ac059808f00662e3200fc04100aa02ec5c2805d005e023400f80430196041c02b8052805f2e1402e80130176000c01780e1170a021402e404185c2020a00ec05d073a022200dc01b01fa051c05580f307f603fa00dc0c1018603cc077832501fe000c07081ef0155003e03180db00c9001e0238b93000d002611e823f15ee2d3c00d4007801e002402782f7187a111402484ad00ee2bdc1b48007128e25340208948801303d4004801d00b2013c2158445009a01e403f804b09aa01aa03fc0f500120a0c06b84d5011d01e607a8009129e01fc0744059885603d42678009003a111402680e90506017406b8577011d013e08080f5009a) (q (ReplayFast.packedGroup 3 0xc003800100121334002400982ce00aa000c04100122e14017800b0006001c00880010046006c0098315012e003455d81e7164a00fc5bf8016801b0c544e0800d038e003a000c00b00060064000401380222e14004800b0006001c014807b011e05640f48b7f099100460048b850016043c0178003000200645c28009004601ca007c0d102b20242005cb85001203d40028019003603bc072800f00fa029449f4009895a001417481a6800f010c5c28033000e00145c580570021001e00383e700660f44004800501f200c407b8371005a0e7425a80250372002c2d483af016206a45d78123018201a4129400b94e2) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18019 : (runProg 6 (evenMask 217) (s18019,get4 s18019 0) p18019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u91 Z1592 91) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u123 := (R u127 (R u124 (R u91 Z3032 91) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u77 := (R u111 (R u109 Z2321 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u55 := (R u119 Z2787 119)
  have u117 := (R u127 (R u120 (R u119 Z2815 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2818 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2822 119) 120) 127)
  have good : Claims4 f s18019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5097 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R (R Z7455 u16 16) u80 80),Z990,Z990⟩,(R Z2157 u46 46),Z3842⟩,⟨⟨Z160,(R (R (R Z5298 u79 79) u107 107) u112 112),Z160,Z160⟩,Z1215,(R u49 Z2530 49),(R Z4212 u79 79)⟩,⟨⟨Z365,(R (R Z5612 u100 100) u112 112),Z365,Z365⟩,(R u29 Z1480 29),Z3317,(R Z4604 u112 112)⟩,⟨⟨Z593,(R (R Z7053 u16 16) u80 80),Z593,Z593⟩,Z1824,Z3591,(R Z4916 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5142 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,(R (R (R Z7486 u16 16) u80 80) u123 123),Z1007,Z1007⟩,Z2204,(R Z3934 u100 100)⟩,⟨⟨(R Z190 u100 100),(R (R Z5403 u107 107) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1323,(R Z2651 u56 56),(R Z4292 u107 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z5755 u100 100) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u62 (R u29 Z1510 29) 62),Z3373,(R Z4754 u87 87)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1924,Z3641,Z4955⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5209 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z7659 u88 88) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2266 u60 60),Z4052⟩,⟨⟨Z270,(R Z5466 u100 100),Z270,Z270⟩,(R (R u91 Z1407 91) u95 95),(R u120 (R u119 Z2867 119) 120),(R (R Z4403 u87 87) u112 112)⟩,⟨⟨Z499,(R Z6736 u88 88),Z499,Z499⟩,(R Z1630 u16 16),Z3462,Z4800⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1975 u101 101) u110 110),Z3710,Z5005⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5240 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R Z7775 u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u49 Z2496 49),(R Z4124 u79 79)⟩,⟨⟨Z308,(R (R Z5536 u87 87) u107 107),Z308,Z308⟩,(R u124 (R u91 Z1443 91) 124),(R u124 Z2988 124),(R Z4533 u112 112)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z6847 u128 128),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1736,Z3534,(R Z4833 u112 112)⟩,⟨⟨Z924,(R (R (R (R Z7432 u16 16) u80 80) u88 88) u123 123),Z924,Z924⟩,Z2045,Z3759,(R Z5066 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5106 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,(R (R (R Z7460 u16 16) u80 80) u128 128),Z995,Z995⟩,Z2177,Z3854⟩,⟨⟨Z164,(R (R Z5335 u87 87) u112 112),Z164,Z164⟩,(R u29 Z1261 29),(R u113 Z2552 113),(R Z4220 u79 79)⟩,⟨⟨(R Z377 u16 16),(R (R Z5638 u107 107) u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1493 93),Z3327,(R Z4656 u112 112)⟩,⟨⟨Z601,(R (R Z7072 u16 16) u80 80),Z601,Z601⟩,Z1828,Z3613,(R Z4924 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5152 u100 100) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z7524,Z1018,Z1018⟩,(R Z2212 u47 47),(R Z3984 u79 79)⟩,⟨⟨(R u1 Z195 1),(R (R Z5426 u87 87) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1333,(R u124 (R u120 Z2665 120) 124),Z4319⟩,⟨⟨Z471,(R Z5796 u107 107),Z471,Z471⟩,(R u93 Z1531 93),Z3399,(R Z4769 u79 79)⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),(R (R Z7197 u16 16) u80 80),(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,Z1940,Z3671,(R Z4966 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5216 u79 79) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z7690,Z1095,Z1095⟩,(R u45 Z2308 45),(R Z4068 u87 87)⟩,⟨⟨Z287,(R Z5488 u107 107),Z287,Z287⟩,(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R u120 (R Z2892 u88 88) 120) u128 128),Z4435⟩,⟨⟨Z506,(R (R Z6784 u16 16) u80 80),Z506,Z506⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3467,Z4806⟩,⟨⟨Z883,(R (R Z7405 u16 16) u80 80),Z883,Z883⟩,(R (R (R u39 Z1998 39) u47 47) u55 55),Z3718,Z5022⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5259 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1154,(R u49 Z2504 49),(R Z4152 u100 100)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R (R Z5546 u87 87) u100 100) u112 112),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u124 (R u91 Z1448 91) 124),(R u124 Z3094 124),(R Z4556 u100 100)⟩,⟨⟨Z569,Z6857,Z569,Z569⟩,(R Z1762 u100 100),Z3542,(R Z4854 u112 112)⟩,⟨⟨Z931,(R (R Z7438 u16 16) u80 80),Z931,Z931⟩,(R (R (R Z2078 u100 100) u103 103) u112 112),Z3763,(R Z5074 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R Z7468 u16 16) u80 80),Z999,Z999⟩,(R (R Z2184 u105 105) u110 110),Z3873⟩,⟨⟨Z172,(R Z5367 u107 107),Z172,Z172⟩,(R u93 (R u91 Z1292 91) 93),(R u113 Z2556 113),(R (R Z4232 u79 79) u107 107)⟩,⟨⟨Z392,(R (R Z5712 u100 100) u112 112),Z392,Z392⟩,(R u29 Z1502 29),Z3337,Z4736⟩,⟨⟨(R Z612 u80 80),(R (R Z7077 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1832,Z3618,(R Z4930 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5178 u107 107) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z7590,Z1025,Z1025⟩,Z2246,Z4007⟩,⟨⟨Z247,Z5436,Z247,Z247⟩,Z1353,(R u62 Z2742 62),Z4336⟩,⟨⟨Z478,(R (R Z6173 u16 16) u80 80),Z478,Z478⟩,(R u29 Z1555 29),Z3424,(R (R Z4774 u79 79) u100 100)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z7208,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R Z1949 u46 46),Z3680,(R (R Z4973 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5225 u79 79) u87 87) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z7740 u128 128),Z1108,Z1108⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z4084 u100 100)⟩,⟨⟨Z291,(R (R Z5511 u87 87) u100 100),Z291,Z291⟩,Z1427,(R u62 Z2952 62),(R Z4515 u100 100)⟩,⟨⟨Z513,(R (R (R Z6791 u16 16) u80 80) u123 123),Z513,Z513⟩,(R u49 (R u1 Z1669 1) 49),Z3493,(R Z4815 u87 87)⟩,⟨⟨Z904,(R (R Z7413 u16 16) u80 80),Z904,Z904⟩,Z2030,Z3733,(R (R Z5042 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5268 u79 79) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z4168 u107 107)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R (R Z5567 u87 87) u112 112),(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u124 Z1455 124),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z4568 u100 100) u107 107)⟩,⟨⟨Z579,(R (R Z6943 u16 16) u80 80),Z579,Z579⟩,(R (R (R (R Z1812 u100 100) u103 103) u107 107) u115 115),Z3563,(R Z4871 u112 112)⟩,⟨⟨Z936,(R (R Z7446 u16 16) u80 80),Z936,Z936⟩,Z2107,Z3794,(R Z5083 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5122 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R (R (R Z7477 u16 16) u80 80) u123 123),Z1003,Z1003⟩,Z2197,Z3877⟩,⟨⟨Z181,(R (R Z5377 u100 100) u112 112),Z181,Z181⟩,Z1311,(R u49 Z2579 49),(R Z4260 u87 87)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5732 u107 107),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u29 Z1506 29),Z3355,Z4744⟩,⟨⟨(R Z617 u80 80),(R Z7083 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1837,Z3633,(R Z4942 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5201 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R Z7645 u88 88),Z1035,Z1035⟩,Z2253,(R Z4028 u107 107)⟩,⟨⟨Z262,Z5455,Z262,Z262⟩,Z1357,(R u120 Z2772 120),(R Z4369 u87 87)⟩,⟨⟨Z492,(R (R (R Z6341 u16 16) u80 80) u123 123),Z492,Z492⟩,Z1624,Z3454,(R (R Z4779 u79 79) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7298 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1971 u101 101) u110 110),Z3691,Z4982⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z7749,Z1140,Z1140⟩,(R u49 Z2490 49),(R Z4099 u107 107)⟩,⟨⟨Z296,(R (R Z5516 u87 87) u112 112),Z296,Z296⟩,(R Z1439 u60 60),(R u124 Z2975 124),Z4527⟩,⟨⟨(R Z533 u27 27),(R Z6823 u88 88),(R Z533 u27 27),(R Z533 u27 27)⟩,(R u113 (R u65 Z1695 65) 113),Z3500,(R (R Z4821 u87 87) u112 112)⟩,⟨⟨Z908,(R (R (R Z7425 u16 16) u80 80) u88 88),Z908,Z908⟩,(R u39 Z2035 39),Z3739,(R Z5060 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z5278 u79 79),Z141,Z141⟩,Z1207,(R u49 Z2526 49),(R Z4195 u79 79)⟩,⟨⟨Z357,Z5601,Z357,Z357⟩,(R u29 Z1468 29),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R Z4597 u107 107)⟩,⟨⟨(R Z586 u16 16),Z6992,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1820,Z3581,Z4906⟩,⟨⟨(R Z960 u27 27),(R (R (R Z7451 u16 16) u80 80) u123 123),(R Z960 u27 27),(R Z960 u27 27)⟩,Z2150,Z3811,(R Z5092 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5102 u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z992,(R (R Z7456 u16 16) u80 80),Z992,Z992⟩,(R Z2158 u46 46),Z3843⟩,⟨⟨Z161,(R Z5322 u112 112),Z161,Z161⟩,Z1218,(R u49 Z2531 49),(R (R Z4215 u79 79) u100 100)⟩,⟨⟨Z366,(R Z5619 u107 107),Z366,Z366⟩,(R (R u29 Z1483 29) u61 61),Z3318,(R Z4651 u107 107)⟩,⟨⟨Z595,Z7057,Z595,Z595⟩,Z1825,Z3594,(R Z4921 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5143 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R (R (R Z7487 u16 16) u80 80) u128 128),Z1008,Z1008⟩,Z2205,(R Z3954 u112 112)⟩,⟨⟨(R Z191 u100 100),(R Z5418 u87 87),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1327,(R Z2652 u60 60),(R Z4294 u112 112)⟩,⟨⟨Z459,(R (R Z5768 u100 100) u107 107),Z459,Z459⟩,(R u93 Z1527 93),Z3375,Z4757⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z7191 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1934,Z3642,(R Z4956 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5211 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,(R Z7660 u88 88),Z1065,Z1065⟩,(R Z2268 u60 60),(R Z4055 u79 79)⟩,⟨⟨Z275,(R (R Z5467 u100 100) u107 107),Z275,Z275⟩,(R (R (R u91 Z1408 91) u95 95) u123 123),(R u120 (R u119 Z2869 119) 120),(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z501,(R (R (R Z6781 u16 16) u80 80) u88 88),Z501,Z501⟩,(R Z1631 u16 16),Z3463,Z4802⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7401 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u39 Z1978 39),Z3713,(R Z5006 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5241 u79 79) u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R Z7786 u128 128),Z1146,Z1146⟩,(R u49 Z2497 49),Z4128⟩,⟨⟨(R u39 Z309 39),(R (R Z5537 u87 87) u112 112),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u91 Z1445 91),(R Z2997 u126 126),(R Z4534 u112 112)⟩,⟨⟨Z565,Z6848,Z565,Z565⟩,Z1756,Z3536,(R Z4849 u100 100)⟩,⟨⟨Z926,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z926,Z926⟩,Z2048,Z3760,(R (R Z5067 u79 79) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5108 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,(R (R Z7461 u16 16) u80 80),Z996,Z996⟩,Z2178,Z3861⟩,⟨⟨Z165,(R Z5347 u112 112),Z165,Z165⟩,(R Z1278 u27 27),(R u113 Z2553 113),(R Z4227 u79 79)⟩,⟨⟨(R Z378 u16 16),(R Z5708 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3328,(R (R Z4675 u107 107) u112 112)⟩,⟨⟨Z605,(R (R Z7073 u16 16) u80 80),Z605,Z605⟩,Z1829,Z3614,(R Z4926 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5159 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z7546,Z1019,Z1019⟩,Z2242,Z3991⟩,⟨⟨(R u1 Z206 1),Z5432,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1342,(R u120 Z2667 120),Z4320⟩,⟨⟨Z472,(R Z5797 u112 112),Z472,Z472⟩,(R u93 Z1532 93),Z3413,(R (R Z4770 u79 79) u87 87)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R (R Z7199 u16 16) u80 80),(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,Z1943,Z3672,(R Z4968 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5217 u79 79) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,Z7705,Z1099,Z1099⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z4072⟩,⟨⟨Z288,(R Z5489 u112 112),Z288,Z288⟩,Z1413,(R u113 Z2928 113),(R Z4447 u107 107)⟩,⟨⟨Z507,(R (R Z6786 u16 16) u80 80),Z507,Z507⟩,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),Z3488,(R Z4807 u107 107)⟩,⟨⟨Z894,(R (R (R Z7409 u16 16) u80 80) u123 123),Z894,Z894⟩,(R (R u39 Z1999 39) u47 47),Z3719,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5261 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1169,(R u49 Z2505 49),Z4156⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z5552 u87 87),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u124 (R u91 Z1449 91) 124),(R u124 Z3098 124),(R Z4563 u100 100)⟩,⟨⟨Z573,(R Z6873 u128 128),Z573,Z573⟩,Z1765,Z3543,(R (R Z4862 u100 100) u107 107)⟩,⟨⟨Z932,(R (R (R Z7442 u16 16) u80 80) u123 123),Z932,Z932⟩,(R u45 Z2084 45),Z3764,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5117 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,(R (R (R Z7472 u16 16) u80 80) u123 123),Z1000,Z1000⟩,(R (R Z2185 u105 105) u110 110),Z3874⟩,⟨⟨Z173,(R Z5368 u112 112),Z173,Z173⟩,(R u93 (R u91 Z1293 91) 93),(R u113 Z2557 113),(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5718,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u29 Z1503 29),Z3339,(R Z4737 u87 87)⟩,⟨⟨(R Z614 u80 80),(R (R Z7079 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1833,Z3619,(R (R Z4931 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5193 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z7605,Z1029,Z1029⟩,Z2247,Z4008⟩,⟨⟨Z256,(R Z5437 u107 107),Z256,Z256⟩,Z1354,(R u62 Z2751 62),(R Z4350 u112 112)⟩,⟨⟨Z483,(R (R Z6309 u16 16) u80 80),Z483,Z483⟩,(R u29 Z1556 29),Z3434,(R Z4775 u79 79)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z7209,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1962,Z3682,(R (R Z4974 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5226 u79 79) u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z7741,Z1111,Z1111⟩,(R (R (R Z2458 u16 16) u46 46) u47 47),Z4087⟩,⟨⟨Z293,(R Z5512 u87 87),Z293,Z293⟩,Z1430,(R u62 Z2953 62),(R Z4516 u100 100)⟩,⟨⟨Z517,Z6808,Z517,Z517⟩,(R u49 (R u1 Z1675 1) 49),Z3495,(R (R Z4816 u87 87) u100 100)⟩,⟨⟨Z905,(R (R (R Z7421 u16 16) u80 80) u123 123),Z905,Z905⟩,(R u39 Z2031 39),Z3735,(R Z5057 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5270 u79 79) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,(R u49 Z2523 49),(R Z4171 u112 112)⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z5572 u87 87) u107 107) u112 112),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,(R u124 Z1457 124),(R u124 (R Z3102 u123 123) 124),(R (R Z4571 u100 100) u112 112)⟩,⟨⟨Z580,(R (R (R Z6944 u16 16) u80 80) u123 123),Z580,Z580⟩,(R (R (R Z1814 u100 100) u103 103) u115 115),Z3566,(R Z4884 u112 112)⟩,⟨⟨Z946,(R (R Z7447 u16 16) u80 80),Z946,Z946⟩,Z2136,Z3797,(R Z5088 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5138 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R (R (R Z7478 u16 16) u80 80) u128 128),Z1004,Z1004⟩,Z2198,Z3878⟩,⟨⟨Z184,(R Z5384 u107 107),Z184,Z184⟩,Z1317,(R u49 Z2591 49),Z4272⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5733 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u62 (R u29 Z1507 29) 62),Z3357,(R Z4745 u107 107)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7095 u88 88),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1838,Z3635,(R Z4946 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5202 u79 79) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R Z7646 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2255,(R Z4031 u112 112)⟩,⟨⟨Z263,Z5457,Z263,Z263⟩,Z1358,(R u120 Z2773 120),(R Z4380 u87 87)⟩,⟨⟨Z496,(R (R (R Z6345 u16 16) u80 80) u128 128),Z496,Z496⟩,(R Z1627 u16 16),Z3456,(R Z4789 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7300 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1972 u101 101) u110 110),Z3706,(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5236 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R Z7758 u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u49 Z2493 49),(R Z4103 u112 112)⟩,⟨⟨Z297,(R (R Z5532 u87 87) u100 100),Z297,Z297⟩,(R u91 Z1440 91),(R u124 Z2976 124),Z4528⟩,⟨⟨(R Z536 u27 27),Z6839,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u113 (R u65 Z1701 65) 113),Z3501,Z4827⟩,⟨⟨Z920,(R (R (R Z7428 u16 16) u80 80) u88 88),Z920,Z920⟩,(R u39 Z2037 39),Z3741,(R Z5062 u79 79)⟩⟩,⟨⟨⟨Z149,(R (R Z5279 u79 79) u107 107),Z149,Z149⟩,Z1209,(R u49 Z2527 49),(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z359,(R Z5602 u107 107),Z359,Z359⟩,(R u29 Z1473 29),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R Z4600 u107 107)⟩,⟨⟨(R Z588 u16 16),Z6994,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1821,Z3582,(R Z4907 u87 87)⟩,⟨⟨(R u91 Z970 91),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2151,Z3813,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5104 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,(R (R Z7458 u16 16) u80 80),Z993,Z993⟩,(R Z2159 u46 46),Z3845⟩,⟨⟨Z162,(R Z5329 u87 87),Z162,Z162⟩,(R Z1227 u56 56),(R u49 Z2532 49),(R (R Z4216 u79 79) u100 100)⟩,⟨⟨Z369,(R Z5620 u112 112),Z369,Z369⟩,(R u93 Z1485 93),Z3323,(R Z4652 u107 107)⟩,⟨⟨Z599,(R (R (R Z7070 u16 16) u80 80) u88 88),Z599,Z599⟩,Z1826,Z3595,(R Z4922 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5148 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R (R (R (R Z7488 u16 16) u80 80) u123 123) u128 128),Z1009,Z1009⟩,Z2209,Z3976⟩,⟨⟨(R Z192 u100 100),(R Z5420 u87 87),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1330,(R (R Z2653 u56 56) u60 60),(R Z4296 u112 112)⟩,⟨⟨Z460,(R (R Z5769 u100 100) u112 112),Z460,Z460⟩,(R u93 Z1528 93),Z3378,(R Z4762 u107 107)⟩,⟨⟨Z714,(R (R Z7192 u16 16) u80 80),Z714,Z714⟩,Z1936,Z3644,(R Z4960 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5213 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R Z7667 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u124 Z2284 124),(R Z4056 u79 79)⟩,⟨⟨Z282,Z5474,Z282,Z282⟩,(R (R (R u91 Z1409 91) u95 95) u123 123),(R u120 (R u119 Z2872 119) 120),Z4427⟩,⟨⟨Z503,(R (R Z6782 u16 16) u80 80),Z503,Z503⟩,(R Z1632 u16 16),Z3464,(R Z4803 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7402 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u39 Z1984 39),Z3715,(R Z5007 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5242 u79 79) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z7797,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u49 Z2500 49),Z4147⟩,⟨⟨(R u39 Z310 39),(R (R Z5544 u87 87) u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u124 (R u91 Z1446 91) 124),(R u124 Z3092 124),(R Z4535 u112 112)⟩,⟨⟨Z567,Z6850,Z567,Z567⟩,(R Z1760 u100 100),Z3538,Z4852⟩,⟨⟨Z927,(R (R Z7434 u16 16) u80 80),Z927,Z927⟩,(R Z2056 u56 56),Z3761,(R (R Z5068 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5109 u87 87) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R (R (R Z7466 u16 16) u80 80) u123 123),Z997,Z997⟩,Z2182,Z3866⟩,⟨⟨Z166,(R Z5363 u100 100),Z166,Z166⟩,(R u93 (R u91 Z1281 91) 93),(R u113 Z2554 113),(R Z4228 u79 79)⟩,⟨⟨Z380,(R Z5710 u100 100),Z380,Z380⟩,Z1500,Z3333,(R (R Z4676 u107 107) u112 112)⟩,⟨⟨Z606,(R (R Z7074 u16 16) u80 80),Z606,Z606⟩,Z1830,Z3615,(R (R Z4927 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5160 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z7549,Z1023,Z1023⟩,Z2243,(R Z3996 u87 87)⟩,⟨⟨(R u65 Z221 65),(R Z5433 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1347,(R u124 (R u120 Z2672 120) 124),Z4327⟩,⟨⟨Z475,(R (R Z5802 u107 107) u112 112),Z475,Z475⟩,(R u93 Z1534 93),Z3417,(R Z4771 u79 79)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z7200 u16 16) u80 80) u123 123),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R Z1946 u46 46),Z3675,(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5222 u79 79) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z7733,Z1105,Z1105⟩,Z2452,Z4079⟩,⟨⟨Z289,(R (R Z5494 u107 107) u112 112),Z289,Z289⟩,Z1424,(R (R (R Z2942 u105 105) u123 123) u125 125),(R Z4451 u112 112)⟩,⟨⟨Z509,(R (R Z6787 u16 16) u80 80),Z509,Z509⟩,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z3489,(R Z4808 u112 112)⟩,⟨⟨Z900,(R (R (R Z7410 u16 16) u80 80) u128 128),Z900,Z900⟩,(R (R (R u39 Z2001 39) u47 47) u55 55),Z3726,(R Z5024 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5262 u79 79) u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1170 u55 55),(R u113 Z2509 113),Z4164⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z5553 u87 87) u107 107),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u124 Z1452 124),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z4564 u100 100)⟩,⟨⟨Z574,(R Z6889 u88 88),Z574,Z574⟩,(R u39 Z1770 39),Z3547,(R (R Z4863 u100 100) u112 112)⟩,⟨⟨Z933,(R (R Z7444 u16 16) u80 80),Z933,Z933⟩,(R u45 Z2095 45),Z3765,(R Z5078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5118,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R (R (R Z7473 u16 16) u80 80) u128 128),Z1001,Z1001⟩,(R Z2186 u105 105),Z3875⟩,⟨⟨Z175,(R Z5375 u100 100),Z175,Z175⟩,Z1307,(R u113 Z2558 113),(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R Z401 u80 80),(R Z5719 u107 107),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u62 (R u29 Z1504 29) 62),Z3351,Z4740⟩,⟨⟨Z615,(R (R (R Z7080 u16 16) u80 80) u123 123),Z615,Z615⟩,Z1834,Z3620,(R (R Z4932 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5194 u79 79) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R Z7634 u88 88),Z1030,Z1030⟩,Z2249,(R Z4012 u100 100)⟩,⟨⟨Z257,(R Z5438 u112 112),Z257,Z257⟩,Z1355,(R u62 Z2754 62),(R Z4351 u112 112)⟩,⟨⟨Z486,(R (R Z6321 u16 16) u80 80),Z486,Z486⟩,(R u29 Z1567 29),Z3451,(R Z4777 u79 79)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z7277 u128 128),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1963,Z3684,Z4980⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5228 u79 79) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z7742,Z1114,Z1114⟩,(R (R (R Z2459 u16 16) u46 46) u47 47),Z4088⟩,⟨⟨Z294,(R Z5514 u87 87),Z294,Z294⟩,(R (R Z1437 u27 27) u60 60),(R u62 Z2965 62),Z4519⟩,⟨⟨Z519,(R Z6819 u88 88),Z519,Z519⟩,(R u49 (R u1 Z1678 1) 49),Z3496,(R Z4819 u87 87)⟩,⟨⟨Z906,(R (R (R Z7423 u16 16) u80 80) u88 88),Z906,Z906⟩,(R u39 Z2032 39),Z3737,(R Z5058 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5271 u79 79) u100 100) u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1204,(R u49 Z2524 49),(R Z4172 u112 112)⟩,⟨⟨Z353,(R Z5598 u100 100),Z353,Z353⟩,(R u124 Z1458 124),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨Z581,(R (R (R Z6945 u16 16) u80 80) u128 128),Z581,Z581⟩,(R (R (R Z1817 u103 103) u107 107) u115 115),Z3569,(R (R Z4889 u107 107) u112 112)⟩,⟨⟨(R Z957 u27 27),(R (R Z7448 u16 16) u80 80),(R Z957 u27 27),(R Z957 u27 27)⟩,Z2144,Z3799,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5139,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z7480 u16 16) u80 80),Z1005,Z1005⟩,Z2199,Z3879⟩,⟨⟨Z188,(R Z5397 u107 107),Z188,Z188⟩,Z1321,Z2628,(R Z4276 u100 100)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5738 u107 107) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u29 Z1508 29),Z3359,(R Z4746 u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7107 u88 88),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u45 (R u39 Z1873 39) 45),Z3637,(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5203 u79 79) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),(R Z7653 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2257,(R Z4032 u112 112)⟩,⟨⟨Z266,(R Z5458 u107 107),Z266,Z266⟩,Z1359,(R u120 Z2776 120),(R Z4387 u87 87)⟩,⟨⟨Z497,(R Z6625 u128 128),Z497,Z497⟩,Z1628,Z3458,(R Z4793 u107 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7304 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1973 u101 101),Z3707,(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5237 u79 79) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z7770,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u49 Z2494 49),(R Z4104 u112 112)⟩,⟨⟨Z299,(R Z5533 u87 87),Z299,Z299⟩,(R u91 Z1441 91),(R u124 Z2986 124),(R Z4531 u107 107)⟩,⟨⟨(R u91 Z541 91),Z6840,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1723,Z3505,(R Z4828 u100 100)⟩,⟨⟨Z921,(R (R (R Z7429 u16 16) u80 80) u88 88),Z921,Z921⟩,(R u39 Z2039 39),Z3756,(R (R Z5063 u79 79) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5280 u79 79) u112 112),Z158,Z158⟩,Z1212,(R u49 Z2528 49),(R Z4203 u79 79)⟩,⟨⟨Z360,(R Z5603 u112 112),Z360,Z360⟩,(R u29 Z1475 29),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z4602 u112 112)⟩,⟨⟨(R Z590 u16 16),Z7002,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1822,Z3585,Z4910⟩,⟨⟨(R (R Z985 u87 87) u115 115),(R (R Z7453 u16 16) u80 80),(R (R Z985 u87 87) u115 115),(R (R Z985 u87 87) u115 115)⟩,Z2152,Z3823,Z5095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5105 u87 87) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z994,(R (R (R Z7459 u16 16) u80 80) u123 123),Z994,Z994⟩,Z2176,Z3847⟩,⟨⟨Z163,(R (R Z5334 u87 87) u107 107),Z163,Z163⟩,Z1254,(R u113 Z2551 113),(R Z4219 u79 79)⟩,⟨⟨Z372,(R Z5633 u112 112),Z372,Z372⟩,(R u93 Z1486 93),Z3325,(R Z4655 u112 112)⟩,⟨⟨Z600,(R (R Z7071 u16 16) u80 80),Z600,Z600⟩,Z1827,Z3596,(R (R Z4923 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5150 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,(R Z7505 u88 88),Z1017,Z1017⟩,(R Z2211 u47 47),(R Z3983 u79 79)⟩,⟨⟨(R Z193 u100 100),(R Z5424 u87 87),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1332,(R (R Z2654 u56 56) u60 60),(R Z4316 u87 87)⟩,⟨⟨Z465,(R (R (R Z5774 u100 100) u107 107) u112 112),Z465,Z465⟩,(R u93 Z1529 93),Z3395,(R Z4763 u112 112)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7193 u16 16) u80 80),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1937,Z3649,(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5215 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1091 u87 87) u117 117),(R Z7668 u88 88),(R (R Z1091 u87 87) u117 117),(R (R Z1091 u87 87) u117 117)⟩,(R (R (R Z2290 u100 100) u107 107) u112 112),Z4064⟩,⟨⟨Z284,(R Z5475 u107 107),Z284,Z284⟩,(R (R (R u91 Z1411 91) u95 95) u123 123),(R u120 Z2878 120),(R Z4432 u100 100)⟩,⟨⟨Z504,(R (R Z6783 u16 16) u80 80),Z504,Z504⟩,(R (R (R Z1653 u80 80) u88 88) u95 95),Z3465,Z4804⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7403 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u39 Z1990 39),Z3716,(R (R Z5016 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5258 u79 79) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1151,Z7818,Z1151,Z1151⟩,(R u49 Z2502 49),(R Z4151 u100 100)⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5545 u87 87) u100 100) u107 107),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u91 Z1447 91),(R u124 Z3093 124),(R Z4536 u112 112)⟩,⟨⟨Z568,(R Z6855 u128 128),Z568,Z568⟩,(R Z1761 u100 100),Z3540,(R Z4853 u107 107)⟩,⟨⟨Z930,(R (R Z7435 u16 16) u80 80),Z930,Z930⟩,(R u120 Z2072 120),Z3762,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5110 u87 87) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R (R Z7467 u16 16) u80 80) u128 128),Z998,Z998⟩,(R (R Z2183 u105 105) u110 110),Z3868⟩,⟨⟨Z167,Z5366,Z167,Z167⟩,(R u93 Z1287 93),(R u113 Z2555 113),(R (R Z4231 u79 79) u107 107)⟩,⟨⟨Z386,(R (R Z5711 u100 100) u107 107),Z386,Z386⟩,(R u29 Z1501 29),Z3335,(R Z4734 u79 79)⟩,⟨⟨Z611,(R (R Z7075 u16 16) u80 80),Z611,Z611⟩,Z1831,Z3616,(R Z4928 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5173 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R Z7551 u128 128),Z1024,Z1024⟩,Z2244,Z3999⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z5434,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,Z1348,Z2734,(R Z4332 u100 100)⟩,⟨⟨Z477,(R (R Z5838 u107 107) u112 112),Z477,Z477⟩,(R Z1552 u126 126),Z3422,(R Z4773 u79 79)⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R (R (R Z7201 u16 16) u80 80) u128 128),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,(R Z1948 u46 46),Z3679,(R Z4972 u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5224 u79 79) u87 87),Z88,Z88⟩,⟨Z1107,Z7735,Z1107,Z1107⟩,(R (R Z2456 u46 46) u47 47),Z4080⟩,⟨⟨Z290,(R Z5510 u87 87),Z290,Z290⟩,Z1425,Z2946,(R Z4452 u112 112)⟩,⟨⟨Z512,(R (R Z6790 u16 16) u80 80),Z512,Z512⟩,Z1659,Z3491,(R Z4813 u87 87)⟩,⟨⟨Z901,(R (R (R Z7411 u16 16) u80 80) u88 88),Z901,Z901⟩,(R (R (R u39 Z2002 39) u47 47) u55 55),Z3729,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5263 u79 79) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1172 u55 55),(R u113 Z2518 113),(R Z4167 u107 107)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R (R Z5554 u87 87) u112 112),(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R u124 Z1454 124),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z4567 u100 100) u107 107)⟩,⟨⟨Z575,(R (R Z6936 u16 16) u80 80),Z575,Z575⟩,Z1789,Z3555,Z4869⟩,⟨⟨Z934,(R (R Z7445 u16 16) u80 80),Z934,Z934⟩,(R u45 Z2096 45),Z3793,(R Z5082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5120,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R (R Z7474 u16 16) u80 80),Z1002,Z1002⟩,(R (R Z2187 u105 105) u110 110),Z3876⟩,⟨⟨Z179,(R (R Z5376 u100 100) u107 107),Z179,Z179⟩,Z1310,(R u49 Z2578 49),Z4256⟩,⟨⟨(R Z402 u88 88),(R Z5720 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u29 Z1505 29),Z3352,(R Z4741 u100 100)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1836,Z3632,Z4941⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5197 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R Z7643 u88 88),Z1031,Z1031⟩,Z2251,Z4015⟩,⟨⟨Z261,(R Z5454 u100 100),Z261,Z261⟩,Z1356,(R Z2757 u56 56),(R Z4352 u112 112)⟩,⟨⟨Z491,(R (R Z6337 u16 16) u80 80),Z491,Z491⟩,Z1606,Z3452,(R (R Z4778 u79 79) u107 107)⟩,⟨⟨(R Z750 u47 47),(R (R Z7297 u16 16) u80 80),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1969,Z3688,(R Z4981 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5229 u79 79) u87 87) u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z7748,Z1119,Z1119⟩,(R (R Z2461 u16 16) u46 46),Z4095⟩,⟨⟨Z295,(R (R Z5515 u87 87) u107 107),Z295,Z295⟩,(R (R Z1438 u27 27) u60 60),(R Z2970 u60 60),Z4520⟩,⟨⟨Z525,(R Z6820 u88 88),Z525,Z525⟩,(R u49 (R u1 Z1679 1) 49),Z3498,(R (R Z4820 u87 87) u107 107)⟩,⟨⟨Z907,(R (R (R Z7424 u16 16) u80 80) u88 88),Z907,Z907⟩,(R u39 Z2034 39),Z3738,(R (R Z5059 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5272 u79 79) u100 100) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1206,(R u49 Z2525 49),(R Z4192 u79 79)⟩,⟨⟨Z356,Z5599,Z356,Z356⟩,(R u124 Z1459 124),(R u62 Z3169 62),Z4595⟩,⟨⟨Z585,(R Z6975 u88 88),Z585,Z585⟩,Z1819,Z3570,(R Z4904 u79 79)⟩,⟨⟨Z959,(R (R Z7450 u16 16) u80 80),Z959,Z959⟩,Z2146,Z3810,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5141,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R (R (R Z7481 u16 16) u80 80) u123 123),Z1006,Z1006⟩,Z2203,Z3881⟩,⟨⟨(R Z189 u100 100),(R Z5398 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1322,(R (R Z2650 u56 56) u60 60),Z4280⟩,⟨⟨(R u1 Z408 1),(R Z5754 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u62 (R u29 Z1509 29) 62),Z3372,(R Z4751 u79 79)⟩,⟨⟨Z671,(R Z7111 u88 88),Z671,Z671⟩,(R u45 (R u39 Z1885 39) 45),Z3639,(R Z4952 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5208 u79 79) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),(R Z7654 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2260,Z4051⟩,⟨⟨Z267,(R Z5459 u112 112),Z267,Z267⟩,(R u91 Z1394 91),(R (R Z2785 u117 117) u126 126),(R (R Z4400 u87 87) u107 107)⟩,⟨⟨Z498,(R (R Z6733 u16 16) u80 80),Z498,Z498⟩,(R Z1629 u16 16),Z3460,(R Z4794 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7305 u16 16) u80 80) u123 123),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1974 u101 101) u110 110),Z3708,Z5003⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5238 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R Z7774 u123 123),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u49 Z2495 49),(R Z4123 u79 79)⟩,⟨⟨Z300,(R Z5535 u87 87),Z300,Z300⟩,(R u91 Z1442 91),(R u124 Z2987 124),(R Z4532 u107 107)⟩,⟨⟨(R u91 Z546 91),Z6842,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1735,Z3517,(R Z4832 u107 107)⟩,⟨⟨Z922,(R (R (R Z7431 u16 16) u80 80) u88 88),Z922,Z922⟩,Z2041,Z3758,(R Z5064 u79 79)⟩⟩,⟨⟨⟨Z159,(R (R Z5293 u79 79) u112 112),Z159,Z159⟩,Z1213,(R u49 Z2529 49),(R Z4211 u79 79)⟩,⟨⟨Z363,(R Z5608 u100 100),Z363,Z363⟩,(R u29 Z1477 29),(R u62 Z3280 62),(R Z4603 u112 112)⟩,⟨⟨(R Z591 u16 16),Z7009,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1823,Z3589,Z4914⟩,⟨⟨Z989,(R (R Z7454 u16 16) u80 80),Z989,Z989⟩,Z2156,Z3830,(R Z5096 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18019 ok18019)
