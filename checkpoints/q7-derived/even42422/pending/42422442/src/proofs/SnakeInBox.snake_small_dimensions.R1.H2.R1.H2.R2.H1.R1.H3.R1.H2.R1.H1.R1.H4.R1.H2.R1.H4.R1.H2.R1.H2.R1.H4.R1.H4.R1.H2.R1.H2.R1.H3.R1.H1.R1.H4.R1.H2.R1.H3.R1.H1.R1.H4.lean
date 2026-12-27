import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s31758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900809546275553310) (lf 91264834207782) (lf 57349)) (node (lf 26941189349415) (lf 1008892084881047580) (lf 26941189349415) (lf 26941189349415)) (node (lf 1531287650685304900) (lf 9371909855430677545006) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114783975) (lf 137999850586150) (lf 17114783975) (lf 17114783975))) (node (node (lf 42333143932939) (lf 963877534318641198) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421737) (lf 7379562407478526738462) (lf 3691421737) (lf 3691421737)) (node (lf 6510338135) (lf 7822338321638029361206) (lf 6510338135) (lf 6510338135)) (node (lf 17249050817) (lf 138001863278660) (lf 17249050817) (lf 17249050817))) (node (node (lf 118209782145159) (lf 954873077803057219) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 8264961092519480180776) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 954875276826361932) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 9127460912) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 7895963154052764991516) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 918828887218683948) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484269) (lf 137998642544652) (lf 16980484269) (lf 16980484269)) (node (lf 3473789) (lf 140748629639206) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597579) (lf 878297596123529256) (lf 130849266335792) (lf 1597579)) (node (lf 1071961176664260750) (lf 7084306415907579953182) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 7822284277342989189172) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001705) (lf 882795697320525860) (lf 17249001705) (lf 17249001705))) (node (node (lf 112711552835717) (lf 1008905283517022260) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548459) (lf 7822338308443889827870) (lf 1548459) (lf 1548459)) (node (lf 1144037465621446814) (lf 9298167919530025418806) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326223) (lf 1130534361642156102) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514252) (lf 1135019264605519939) (lf 156132597514252) (lf 156132597514252)) (node (lf 1614019) (lf 9371864816135868874792) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1135030259721961550) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 6125057699778824273932) (lf 3424597) (lf 3424597))) (node (node (lf 6715398561535624495238) (lf 6641611578635998052380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162629) (lf 9298167914032467279916) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 1062934733606715404) (lf 17114718383) (lf 17114718383)) (node (lf 878297595318222876) (lf 90170020462628) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 13221666949) (lf 1008913530189774888) (lf 1098987168514834502) (lf 13221666949)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 794709) (lf 9298077846437966217268) (lf 794709) (lf 794709)) (node (lf 1711436586065756268) (lf 891803996086911014) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 96217938911367) (lf 1008906378532118582) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389140541) (lf 9371909846634584522782) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 954868679756595264) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1130533264412213352) (lf 3309861) (lf 3309861))) (node (node (lf 12953313437) (lf 1008922871206674499) (lf 12953313437) (lf 12953313437)) (node (lf 117111747289221) (lf 783720898397323308) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257833) (lf 137998105640972) (lf 15638257833) (lf 15638257833)) (node (lf 3195235) (lf 6125057700878335901710) (lf 3195235) (lf 3195235))) (node (node (lf 92919941079177) (lf 7822230220953321111580) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097464460) (lf 8264961095818015064110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 1130511268139532302) (lf 16443662547) (lf 16443662547)) (node (lf 85767142006812) (lf 8560036937906308562980) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 7305658333200028598407) (lf 1008913530458210348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258023) (lf 7527082316872943042590) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728667) (lf 7379562420672666271798) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 138001997414448) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516339626117) (lf 963875884313002048) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 8264925063722461151272) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 7822338331533634011208) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 107762072748100) (lf 3326257) (lf 3326257))) (node (node (lf 88255274378863047984037892) (lf 6641539521041959993372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 7896026213243641315372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 10402988112) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309935) (lf 1071934784022380558) (lf 3309935) (lf 3309935))) (node (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 1513254010252525640) (lf 9298059828740921819182) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980549813) (lf 137999850569766) (lf 16980549813) (lf 16980549813)) (node (lf 756691601501478942) (lf 891802891542118436) (lf 756691601501478942) (lf 756691601501478942))))) (node (node (node (node (lf 548871) (lf 107212987547678) (lf 882796791798988838) (lf 548871)) (node (lf 61026184060943) (lf 8265096193911231774748) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206549) (lf 7084369478396991160372) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 138001998069830) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 1144009971319988270) (lf 10537246859) (lf 10537246859)) (node (lf 450601) (lf 7896071241543333707806) (lf 450601) (lf 450601)) (node (lf 6376054863) (lf 9371864823832450269238) (lf 6376054863) (lf 6376054863)) (node (lf 2105537) (lf 1130533261996294212) (lf 2105537) (lf 2105537))) (node (node (lf 963870385950048390) (lf 1008916280780783688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 8265006128515753967656) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 7896161338824648720460) (lf 7986864231) (lf 7986864231)) (node (lf 3342663) (lf 107761266982980) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952419553314) (lf 6420241642551826022428) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 110514207752328) (lf 9371864818334892130348) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127393965) (lf 747682759690207244) (lf 139104127393965) (lf 139104127393965)) (node (lf 3383707) (lf 107762072289348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 878301994170105896) (lf 8560181070686570725444) (lf 1089541)) (node (lf 35737416622121) (lf 7895963155152276619294) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951430) (lf 9371810779537410097204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17181884660) (lf 90170356006948) (lf 17181884660) (lf 17181884660))) (node (node (lf 43433863667727) (lf 1135006070465912884) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564843) (lf 9371864810638310735902) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 900825483825446976) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 127553751547984) (lf 3473693) (lf 3473693))) (node (node (lf 14832345237) (lf 117658683621454) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 1144006672785195048) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9298122900026426048596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 738667310071709708) (lf 3391835) (lf 3391835))) (node (node (lf 8486322024707295297670) (lf 7527055294175667142684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386436) (lf 7379508373079091216430) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248936173) (lf 1130537656284774412) (lf 17248936173) (lf 17248936173)) (node (lf 819744752848519196) (lf 891820488425783364) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 4764852231) (lf 783720904101576748) (lf 140753058463824) (lf 4764852231)) (node (lf 103915996881045) (lf 7084333437505344225310) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844098957338) (lf 1008905279020580916) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 139104664527037) (lf 1044926383417786406) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1171593) (lf 1144014371850010678) (lf 1171593) (lf 1171593)) (node (lf 4094009373) (lf 6420241649148895789096) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 1144019866924728384) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 1130538761970434152) (lf 3227943) (lf 3227943))) (node (node (lf 1843357) (lf 1135024762163740739) (lf 1843357) (lf 1843357)) (node (lf 8412634141899923931268) (lf 6715425585324827770924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 10403102856) (lf 15638241449) (lf 15638241449)) (node (lf 3178857) (lf 738668409583337486) (lf 3178857) (lf 3178857))) (node (node (lf 92919873962120) (lf 7084369465202851627036) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523106831) (lf 7527136368864564609070) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415253) (lf 137998239399950) (lf 68727329415253) (lf 68727329415253)) (node (lf 954870333855924252) (lf 882795691481890852) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 13490004101) (lf 1144021519279570988) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305045) (lf 7896071254737473241142) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 138004279394352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810733704834072708) (lf 1008911876090257472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592303) (lf 7379508369780556333096) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 963880277192065096) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 107762206965828) (lf 3375425) (lf 3375425))) (node (node (lf 125905692598437) (lf 711654508266242076) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 68726792429645) (lf 129752775065708) (lf 68726792429645) (lf 68726792429645)) (node (lf 3228021) (lf 10067542064) (lf 3228021) (lf 3228021))) (node (node (lf 59926672416781) (lf 900805692616146972) (lf 59926672416781) (lf 59926672416781)) (node (lf 7718232147) (lf 8265060175009817395246) (lf 7718232147) (lf 7718232147)) (node (lf 139104664461525) (lf 138001998053446) (lf 139104664461525) (lf 139104664461525)) (node (lf 774706001822973982) (lf 9076689887159191650340) (lf 774706001822973982) (lf 774706001822973982))))) (node (node (node (node (lf 1204357) (lf 1008893184392585246) (lf 1153052357631524902) (lf 1204357)) (node (lf 91277957943849737030778894) (lf 9371909845535072895004) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653364884) (lf 7822239241346715402292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805995245751) (lf 138004548206700) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537246853) (lf 900818886352863267) (lf 10537246853) (lf 10537246853)) (node (lf 532521) (lf 7527172388865490616350) (lf 532521) (lf 532521)) (node (lf 6375989279) (lf 1135007169977630774) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 140754334285892) (lf 3482023) (lf 3482023))) (node (node (lf 237595) (lf 1144024264971190339) (lf 237595) (lf 237595)) (node (lf 1441187619047702576) (lf 7896107275837910876200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 9371954907919625748556) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 140750777024582) (lf 3457357) (lf 3457357))) (node (node (lf 100617059377319) (lf 7379472334386467536924) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556839309448) (lf 1135001672419491884) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826438324271) (lf 882790748511567884) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506559) (lf 1044943975134068806) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 918826693899681832) (lf 1044942872669454404) (lf 9463472261)) (node (lf 1369129474381430824) (lf 6420241643651337650206) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108007568553853078) (lf 7896107282434980642868) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 1130533259848810532) (lf 2056315) (lf 2056315))) (node (node (lf 9961593105864873598986) (lf 864791188308672547) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2056371) (lf 1134993975838097438) (lf 2056371) (lf 2056371)) (node (lf 876647) (lf 9298059838636526469184) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 130852286480464) (lf 3408159) (lf 3408159))) (node (node (lf 1288081174635470874) (lf 138549404860494) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 9372081013107238862932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539291) (lf 140746883989516) (lf 3539291) (lf 3539291))) (node (node (lf 57727112241189) (lf 8264925057125391384604) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 8264952088618760306734) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973843176) (lf 137998776778766) (lf 15973843176) (lf 15973843176)) (node (lf 864776894858919964) (lf 1044943975268286534) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 11208302727) (lf 864785697394393132) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574692) (lf 7822203200455068467230) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 8265096207105371308084) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 1071947981182058534) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013707411) (lf 918839882200670272) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 774711500119310376) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 9371900858127027437632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 1130537662727225452) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 1135030259721961539) (lf 303139) (lf 303139)) (node (lf 56630687948871) (lf 7896017206044386557996) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638012073) (lf 91269868093478) (lf 15638012073) (lf 15638012073)) (node (lf 3342697) (lf 9076536752677232869390) (lf 3342697) (lf 3342697))) (node (node (lf 127554691580040) (lf 8264961085922410414108) (lf 127554691580040) (lf 127554691580040)) (node (lf 100948774286038799349235726) (lf 8265006131814288850990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724904574675183108148) (lf 1071941932995690510) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 1008892084880957468) (lf 1071946878650023972) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 1138699) (lf 864786796906020910) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 7527172402059630149686) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002305) (lf 138004682096688) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7822230220957683957892) (lf 1135014321366990912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 8264952085320225423400) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 7896161336625625464904) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 90169080676388) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 9297870667660967264284) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 7896071249239915102252) (lf 5436416071) (lf 5436416071)) (node (lf 16980484331) (lf 134150821576820) (lf 16980484331) (lf 16980484331)) (node (lf 3277175) (lf 17181098132) (lf 3277175) (lf 3277175))) (node (node (lf 130304812884133) (lf 9298059818845317169180) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 963865983540903982) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 138004548190316) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 810737553727979550) (lf 1071946878650286116) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1204359) (lf 1144001175226966046) (lf 140750642249776) (lf 1204359)) (node (lf 131403384938639) (lf 6346436652957855711262) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 9371765743541136310324) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 17181925526) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13758603405) (lf 107214463942708) (lf 13758603405) (lf 13758603405)) (node (lf 516123) (lf 8265042151815214858270) (lf 516123) (lf 516123)) (node (lf 15101321375) (lf 9371900852629469298742) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 1130531063107223622) (lf 3244301) (lf 3244301))) (node (node (lf 1269907) (lf 954875276826345539) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 918826688195428392) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1144030862041055310) (lf 15638257863) (lf 15638257863)) (node (lf 3178833) (lf 82473305341964) (lf 3178833) (lf 3178833))) (node (node (lf 127005875314855) (lf 7895981168451274506268) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 9371900847131911159852) (lf 15772246155) (lf 15772246155)) (node (lf 17114718443) (lf 85221547048972) (lf 17114718443) (lf 17114718443)) (node (lf 756694358065217564) (lf 747687708163620900) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 10000375941) (lf 954855490918711336) (lf 1107993268392165444) (lf 10000375941)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 6510272585) (lf 918833285265195060) (lf 6510272585) (lf 6510272585)) (node (lf 2089211) (lf 91269867372582) (lf 2089211) (lf 2089211))) (node (node (lf 10671480967) (lf 900827140072210486) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150015983770) (lf 9298113863140357341214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 7896125303430559924288) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 17180524571) (lf 3178789) (lf 3178789))) (node (node (lf 12819095703) (lf 139651063988302) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 9371954888128416448552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908967) (lf 9372081019704308629600) (lf 1908967) (lf 1908967)) (node (lf 3490145) (lf 1153030365653811212) (lf 3490145) (lf 3490145))) (node (node (lf 3288670245) (lf 7084360458003596869660) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 7527091332868290822190) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 1130494775464869902) (lf 1990771) (lf 1990771)) (node (lf 900827138327379996) (lf 747687701318516772) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 13355835527) (lf 918841537910636588) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 9371909858729212428340) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 140754334040102) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7748434236364146507923) (lf 105558351306816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 9298167925027583557696) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 140754334695542) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 1144052852273938499) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 7084369473998944649260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 107762542510148) (lf 15906726091) (lf 15906726091)) (node (lf 3342701) (lf 78070694674446) (lf 3342701) (lf 3342701))) (node (node (lf 11611234443) (lf 7527136358968959959068) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412365) (lf 900815588220796974) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576213) (lf 10403102868) (lf 139104664576213) (lf 139104664576213)) (node (lf 1135014318951071772) (lf 7305793448880598712356) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 11476787339) (lf 918841538044854318) (lf 11476787339) (lf 11476787339)) (node (lf 1107986125593821334) (lf 7896026205547059920926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 8265042165009354391606) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 17181925424) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782145171) (lf 918844280247222339) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 7379517376979811090472) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 9371909869724328706120) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 1044926382142717990) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113757855906) (lf 7084306414808068325404) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484325) (lf 17181925512) (lf 16980484325) (lf 16980484325)) (node (lf 3219847) (lf 90169886244900) (lf 3219847) (lf 3219847))) (node (node (lf 1062944631225090188) (lf 9298077833243826683932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929188018558074372242) (lf 7896161322331974303790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 138005219278966) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 878301993499017246) (lf 8781695104366632828964) (lf 878301993499017246) (lf 878301993499017246)))))) (node (node (node (node (node (lf 90117) (lf 900806791725080606) (lf 1044926379994775590) (lf 90117)) (node (lf 34637904994343) (lf 1134992876326469660) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704470319301) (lf 9298167915131978907694) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 10403102768) (lf 17114783959) (lf 17114783959))) (node (node (lf 42333143932933) (lf 1008901980485607470) (lf 42333143932933) (lf 42333143932933)) (node (lf 450613) (lf 7527136360068471586846) (lf 450613) (lf 450613)) (node (lf 6510338127) (lf 7896125297933001785398) (lf 6510338127) (lf 6510338127)) (node (lf 17249050849) (lf 1044942876092203076) (lf 17249050849) (lf 17249050849))) (node (node (lf 819742003734659206) (lf 954873085252239432) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 7379562412976084877352) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 1008918473160114252) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 127552476479536) (lf 3227975) (lf 3227975))) (node (node (lf 30239724216359) (lf 8264898035527627112476) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 7822338316140471222316) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 137998776762380) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 127553281785904) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 810740302842593320) (lf 17180524592) (lf 1335443)) (node (lf 1071961176664227982) (lf 7379454321087469649950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 7896071253637961613364) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985321) (lf 1130511269615927332) (lf 17248985321) (lf 17248985321))) (node (node (lf 112711552966797) (lf 1008905279020490804) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548443) (lf 7896125284738862252062) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 9371954895824997842998) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 1130537660177088582) (lf 3375389) (lf 3375389))) (node (node (lf 156134677913626) (lf 1144026466477916236) (lf 156134677913626) (lf 156134677913626)) (node (lf 1630403) (lf 963862685006020648) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1144037459110920270) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 738667307924226060) (lf 3424599) (lf 3424599))) (node (node (lf 8486322024707362447522) (lf 6715398554930970476572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388872717) (lf 9371954890327439704108) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1130533258238197772) (lf 140203773452463) (lf 140203773452463)) (node (lf 810737553593761820) (lf 1044925283570614308) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 13221798021) (lf 1134999476013858856) (lf 1107994367903793222) (lf 13221798021)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 696393) (lf 9371864822732938641460) (lf 696393) (lf 696393)) (node (lf 14020088513050675347516) (lf 1130512369261789222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 783713206178758790) (lf 1008913531129298998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074925) (lf 9298167906335885885470) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 963875879145553984) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1071984265065775208) (lf 3326245) (lf 3326245))) (node (node (lf 1581215) (lf 1135023662652096579) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 7895990184446622285868) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908965) (lf 85221681725454) (lf 1908965) (lf 1908965)) (node (lf 3260771) (lf 738668407435853838) (lf 3260771) (lf 3260771))) (node (node (lf 128104447402149) (lf 7896017197248293535772) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 9297978763947629002798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 891797947900542990) (lf 16577880275) (lf 16577880275)) (node (lf 107212853329948) (lf 8707610890496253411364) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 11342520455) (lf 1135001675037114412) (lf 11342520455) (lf 11342520455)) (node (lf 11437512784544503578662) (lf 810734799580200990) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056395) (lf 7527136373262611120182) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 10402529328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117108525670533) (lf 963875879145463872) (lf 117108525670533) (lf 117108525670533)) (node (lf 9298023808193998979228) (lf 9297942731852075089960) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564549) (lf 7896125307828606435400) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 108861584375878) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414891845003001860) (lf 7084261378811794538524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 8264961094718503436332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 16845439056) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 140747018469390) (lf 3342703) (lf 3342703))) (node (node (lf 59926672416811) (lf 9298023790048298139676) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513262256791076936) (lf 9371846805035894243374) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547861) (lf 10403086384) (lf 16443547861) (lf 16443547861)) (node (lf 756694358199435294) (lf 8560181053094384680996) (lf 756694358199435294) (lf 756694358199435294))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849988058832926) (lf 1071947978161913894) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 9298113862040845713436) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 7379517383576880857140) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 10403102800) (lf 16577650871) (lf 16577650871))) (node (node (lf 11610988683) (lf 819754099167117364) (lf 11610988683) (lf 11610988683)) (node (lf 4362510377) (lf 8265006123018195828766) (lf 4362510377) (lf 4362510377)) (node (lf 8523604055) (lf 954863182198456374) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1071964473856475204) (lf 3187075) (lf 3187075))) (node (node (lf 963870386419851398) (lf 1135017065582231619) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325167) (lf 7527172394363048755240) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 9371900864724097204300) (lf 7449927751) (lf 7449927751)) (node (lf 3375433) (lf 1044942874817134660) (lf 3375433) (lf 3375433))) (node (node (lf 88859811084653856798556166) (lf 6641602571436743295004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 954857684640317484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 1130494775330652172) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408255) (lf 1044942875622441028) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 864783498371137576) (lf 8707755023276515573828) (lf 2483134469)) (node (lf 35737416605737) (lf 8264898036627138740254) (lf 35737416605737) (lf 35737416605737)) (node (lf 999917328870719638) (lf 7527172400960118521908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16510779624) (lf 137999715794980) (lf 16510779624) (lf 16510779624))) (node (node (lf 9961448981879698046982) (lf 1135014320561684532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564827) (lf 954849988058923038) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 7822320312737077985344) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 138004279394384) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 117653516173379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 7896161319033439420456) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 9371909876321398472788) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 8560027917512914272268) (lf 3440987) (lf 3440987))) (node (node (lf 1384489) (lf 783712102304301084) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 7527082325669036064814) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248936169) (lf 140754333827084) (lf 17248936169) (lf 17248936169)) (node (lf 819740898585133084) (lf 107762206507076) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 4765048839) (lf 878297596391964716) (lf 140753326932048) (lf 4765048839)) (node (lf 134702859460757) (lf 7379481342685233922078) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 1135006070466002996) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 1130531060959739942) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1155209) (lf 900825483422752832) (lf 1155209) (lf 1155209)) (node (lf 8389107757) (lf 6641602578033813061672) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 7896161332227578953792) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 140754334580840) (lf 3260711) (lf 3260711))) (node (node (lf 15101075613) (lf 1144031964036055126) (lf 15101075613) (lf 15101075613)) (node (lf 8412670170696942895236) (lf 7379508371979579588652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908937) (lf 16845553800) (lf 1908937) (lf 1908937)) (node (lf 3211625) (lf 8560027918612425900046) (lf 3211625) (lf 3211625))) (node (node (lf 127554691580068) (lf 7379517370382741323804) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028331806735) (lf 864786791201767470) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415221) (lf 1044920335231418382) (lf 68727329415221) (lf 68727329415221)) (node (lf 963859940924637212) (lf 891802890870849572) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 110512261111941) (lf 810743601377476654) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015642742935) (lf 9297969747952281223198) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 8265006136212335362102) (lf 15101305037) (lf 15101305037)) (node (lf 17249067261) (lf 129752774836272) (lf 17249067261) (lf 17249067261))) (node (node (lf 954848892909928580) (lf 1008913531800387648) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592287) (lf 7527082322370501181480) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 1008916274136858696) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 108861718593606) (lf 3408193) (lf 3408193))) (node (node (lf 99517145063557) (lf 7822131141761518780444) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 7527136367765052981292) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 138004548092012) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277173) (lf 107762207064132) (lf 3277173) (lf 3277173))) (node (node (lf 59926403915789) (lf 7822320292945868685340) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151123) (lf 9298077843139431333934) (lf 5839151123) (lf 5839151123)) (node (lf 139104664461493) (lf 16845537360) (lf 139104664461493) (lf 139104664461493)) (node (lf 878296495940796446) (lf 1153030367264423972) (lf 878296495940796446) (lf 878296495940796446))))) (node (node (node (node (lf 1335429) (lf 1134996726899245086) (lf 891820483057057840) (lf 1335429)) (node (lf 96218744414351) (lf 9298167905236374257692) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 7896026217641687826484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323415) (lf 138004682424430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11610988677) (lf 900827139937992756) (lf 11610988677) (lf 11610988677)) (node (lf 516157) (lf 900806792127774750) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 1144014369366589494) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 108862053679174) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 1144024269602144328) (lf 253979) (lf 253979)) (node (lf 17248559295) (lf 8265042157312772997160) (lf 17248559295) (lf 17248559295)) (node (lf 6912794663) (lf 9372081008709192351820) (lf 6912794663) (lf 6912794663)) (node (lf 3359055) (lf 127552476479568) (lf 3359055) (lf 3359055))) (node (node (lf 96218610196615) (lf 7527046286976412385308) (lf 96218610196615) (lf 96218610196615)) (node (lf 5302231115) (lf 1144008871808450604) (lf 5302231115) (lf 5302231115)) (node (lf 69826438291503) (lf 1130511268005314572) (lf 69826438291503) (lf 69826438291503)) (node (lf 734173611149213724) (lf 127553281785936) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 10000343173) (lf 918841537642201128) (lf 1062957271447371844) (lf 10000343173)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 8265042163909842763828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 1071946881670430756) (lf 1024123) (lf 1024123))) (node (node (lf 9961593105864873598982) (lf 864791194952532022) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1400987) (lf 1144001175227056158) (lf 1400987) (lf 1400987)) (node (lf 942187) (lf 9371846814931498893376) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 138004682096720) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613777399822) (lf 138546787237955) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 9298122875837170237480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 9298167937122211463254) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 3288670247) (lf 9297942725255005323292) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 9297969756748374245422) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819116) (lf 738675560569667598) (lf 17181819116) (lf 17181819116)) (node (lf 878307490923020316) (lf 140750777139270) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13355786375) (lf 900814494413422636) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319574676) (lf 7895990176750040891422) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 9371900851529957670964) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 1130534359494672422) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161191059) (lf 918841539252813888) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 7822194198753371848744) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 8265105220901695832128) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 140754334613612) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 8264952087519248678956) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 137999850471462) (lf 1925227) (lf 1925227)) (node (lf 3195245) (lf 1153011674090078222) (lf 3195245) (lf 3195245))) (node (node (lf 127554691563656) (lf 9297978754052024352796) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465358) (lf 9298023799943902789678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549875) (lf 1130534357884059662) (lf 16980549875) (lf 16980549875)) (node (lf 1008913529384468508) (lf 1098968476816900132) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 1006739467) (lf 878307492130979886) (lf 1006739467) (lf 1006739467)) (node (lf 855784546461073558) (lf 7527091324072197799966) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353237) (lf 900819986267308086) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 138005084799024) (lf 2105599) (lf 2105599))) (node (node (lf 954862087519248516) (lf 1144019869408149568) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523341879) (lf 9297969753449839362088) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 8265096218100487585864) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 90169080938532) (lf 3178821) (lf 3178821))) (node (node (lf 125906229502117) (lf 9371657643955939688476) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 8265006130714777223212) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726093) (lf 138005084962932) (lf 15906726093) (lf 15906726093)) (node (lf 3342711) (lf 747687708029403172) (lf 3342711) (lf 3342711))) (node (node (lf 130303739076749) (lf 9371846795140289593372) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1008901980485697582) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 130852286791790) (lf 2023543) (lf 2023543)) (node (lf 810734798842003486) (lf 1098968476817162276) (lf 810734798842003486) (lf 810734798842003486))))) (node (node (node (node (lf 1335431) (lf 774711505823563816) (lf 108857020432432) (lf 1335431)) (node (lf 855780147877691534) (lf 6420223629252828135454) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7986667591) (lf 7379562419573154644020) (lf 7986667591) (lf 7986667591)) (node (lf 9372058511608756486326) (lf 747687708499165220) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13758734477) (lf 954862087988478004) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558540946620442) (lf 9298059819944828796958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 8265105215404137693238) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 1062958374113345606) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 963882483530252364) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 7822338313941447966760) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1008923970718318670) (lf 15638257831) (lf 15638257831)) (node (lf 3211601) (lf 738671712144752652) (lf 3211601) (lf 3211601))) (node (node (lf 100617059360903) (lf 8264916049926136627228) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053954476615417994) (lf 8265105209906579554348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943791) (lf 137998105182220) (lf 16040943791) (lf 16040943791)) (node (lf 878294296783290396) (lf 90170020200484) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 11074117765) (lf 954870334661230632) (lf 140750642348100) (lf 11074117765)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 794711) (lf 7822338320538517733428) (lf 794711) (lf 794711)) (node (lf 2056435) (lf 137999849750566) (lf 2056435) (lf 2056435))) (node (node (lf 11745222791) (lf 100060793167926) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 9371900839435329765406) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 8265060184905422045248) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 17181139024) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 963886874261880899) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 9372080988917983051816) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 129752774959212) (lf 15638257865) (lf 15638257865)) (node (lf 3514795) (lf 140746884251660) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 7379508363183486566428) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464516) (lf 819750794927980590) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 85221681004558) (lf 7986913395) (lf 7986913395)) (node (lf 918823944650850332) (lf 7231871364596804927524) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 11208417415) (lf 107213927071788) (lf 11208417415) (lf 11208417415)) (node (lf 3691405351) (lf 6715425577628246376478) (lf 3691405351) (lf 3691405351)) (node (lf 1826971) (lf 9298167918430513791028) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 107762541953072) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99516339626131) (lf 107215269249088) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 7527055300772736909352) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 9371954901322555981888) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 10067542152) (lf 3211569) (lf 3211569))) (node (node (lf 1466531) (lf 1144052856904466556) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 7379517379178834346028) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 138001863737412) (lf 15906726059) (lf 15906726059)) (node (lf 3162479) (lf 140747018207246) (lf 3162479) (lf 3162479))) (node (node (lf 15772000427) (lf 864776895597117468) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 7822320302841473335342) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 16845553812) (lf 139104664576181) (lf 139104664576181)) (node (lf 1144003926019784732) (lf 882795692287361060) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 13624270987) (lf 95668451000366) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220062870) (lf 8264961087021922041886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 9298059833138968330294) (lf 16980353181) (lf 16980353181)) (node (lf 17249067201) (lf 891820488761327684) (lf 17249067201) (lf 17249067201))) (node (node (lf 100615985488007) (lf 918844288233209928) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 7527091329569755938856) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 9298167929425630068808) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 1098969577671262246) (lf 3293509) (lf 3293509))) (node (node (lf 8412490009117514285188) (lf 7379454319987958022172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 900814488709169196) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 698136016963354636) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 1044925283436396580) (lf 3375485) (lf 3375485))) (node (node (lf 1062952877763674252) (lf 9371864809538799108124) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 9298113871936450363438) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 17181925524) (lf 17114783987) (lf 17114783987)) (node (lf 864780749256523806) (lf 9076843009546522525732) (lf 864780749256523806) (lf 864780749256523806)))))) (node (node (node (node (node (lf 286725) (lf 900827138461597726) (lf 140748628820006) (lf 286725)) (node (lf 26941189316623) (lf 1144000075715428380) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319253) (lf 9371954891426951331886) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783927) (lf 16845553712) (lf 17114783927) (lf 17114783927))) (node (node (lf 42334217805837) (lf 1135002774548742190) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362526761) (lf 864777995108745246) (lf 4362526761) (lf 4362526761)) (node (lf 8523620447) (lf 8265060179407863906358) (lf 8523620447) (lf 8523620447)) (node (lf 17249050817) (lf 1130531062973005892) (lf 17249050817) (lf 17249050817))) (node (node (lf 963857191810515078) (lf 963880277192015939) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 7527136365566029725736) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 1135019264605536332) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 134149546344496) (lf 3260743) (lf 3260743))) (node (node (lf 30239724199943) (lf 9297915703657241051164) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595131529) (lf 7896125292435443646508) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 738675560435449868) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539325) (lf 17181081648) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 878300894658461736) (lf 140753461166128) (lf 1597587)) (node (lf 26941189365801) (lf 7527028273677414498334) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653068439) (lf 8265006135112823734324) (lf 135804653068439) (lf 135804653068439)) (node (lf 140753999134952) (lf 891802896575283236) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7527046286980775231620) (lf 1008913530995081268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056381) (lf 8265060166213724373022) (lf 2056381) (lf 2056381)) (node (lf 193520556818512) (lf 9372080996614564446262) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 1130538759688732742) (lf 3391773) (lf 3391773))) (node (node (lf 10537312397) (lf 1144026463994478659) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 1008898681950814248) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1144052852273938510) (lf 16577781927) (lf 16577781927)) (node (lf 3277145) (lf 7231862344203410636812) (lf 3277145) (lf 3277145))) (node (node (lf 8486285992611741450374) (lf 7084333436405832597532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 9372080991117006307372) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 1071941932861472780) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 810733699330375708) (lf 127553416003632) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 1105927) (lf 1144006675268616232) (lf 140750776565830) (lf 1105927)) (node (lf 7852171301) (lf 6641611579735509680158) (lf 7852171301) (lf 7852171301)) (node (lf 794697) (lf 954862082686828596) (lf 794697) (lf 794697)) (node (lf 1711436586065756220) (lf 91269867634726) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 9597722761) (lf 1135007172595253302) (lf 9597722761) (lf 9597722761)) (node (lf 4094074909) (lf 9371954882630858309662) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 1008911876090347584) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1130534363923857512) (lf 3162407) (lf 3162407))) (node (node (lf 1843359) (lf 1144030862041055299) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 8264925065921484406828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241481) (lf 137998239858702) (lf 15638241481) (lf 15638241481)) (node (lf 3309923) (lf 7231862345302922264590) (lf 3309923) (lf 3309923))) (node (node (lf 128104447402121) (lf 8264952078723155656732) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097415308) (lf 9371765740242601426990) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056519836713138) (lf 1130512367651176462) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 954852741669879836) (lf 8781397866791225835556) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 13490004103) (lf 1144008874291871788) (lf 13490004103) (lf 13490004103)) (node (lf 100617327796375) (lf 7822230222052832739358) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 864791189248278582) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 16844980272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136348821) (lf 963877535526600768) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 9371729708147047514152) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 9371864833728054919240) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 9933226064) (lf 3391803) (lf 3391803))) (node (node (lf 99517413531813) (lf 7379409283991684235292) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9297978762848117375020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 127553751810152) (lf 68726792478797) (lf 68726792478797)) (node (lf 3482023) (lf 1153052356020912142) (lf 3482023) (lf 3482023))) (node (node (lf 26941055082509) (lf 9371810766343270563868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060552) (lf 918829986730311726) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443547829) (lf 16845537328) (lf 16443547829) (lf 16443547829)) (node (lf 878294296917508126) (lf 8707755005684329529380) (lf 878294296917508126) (lf 878294296917508126))))) (node (node (node (node (lf 1106053) (lf 963857187447791646) (lf 140748629082150) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 9371900838335818137628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269653364932) (lf 7527091336166825705524) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421719) (lf 16845553744) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13758472331) (lf 864790095440904244) (lf 13758472331) (lf 13758472331)) (node (lf 532533) (lf 9298023791147809767454) (lf 532533) (lf 532533)) (node (lf 6376054815) (lf 963870381587415094) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 1135017070347386952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 900812289685913640) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 9298122895628379537484) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 108860778610758) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120682653817520134) (lf 6715389547731715719196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 963864884029276204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 85221546786828) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 140750642905156) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 900812295390167080) (lf 8781541999571487998020) (lf 4630618117)) (node (lf 1369121227842879528) (lf 9297915704756752678942) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951382) (lf 900818886755680308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181884648) (lf 1044925283906158628) (lf 17181884648) (lf 17181884648))) (node (node (lf 9961593097067773902854) (lf 1144013272338382900) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2056383) (lf 963857187447881758) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 7896107289032050409536) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 129752774836304) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 117660831105102) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904130) (lf 8265096200508301541416) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1621353597059760200) (lf 9298167936022699835476) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473755) (lf 9076536751577721241612) (lf 3473755) (lf 3473755))) (node (node (lf 26940786663461) (lf 7822203199355556839452) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386380) (lf 7822230230848925761582) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248919785) (lf 137998642561038) (lf 17248919785) (lf 17248919785)) (node (lf 878301993364799516) (lf 1044942875756658756) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 140753461166160) (lf 9597689991)) (node (lf 134702322458773) (lf 7527055295275178770462) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 1144013269854961716) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 1062940781927301158) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9530605704) (lf 900827140743299136) (lf 9530605704) (lf 9530605704)) (node (lf 8389107741) (lf 7379472340983537303592) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 8265096213702441074752) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 1071986464089030764) (lf 3309863) (lf 3309863))) (node (node (lf 1843393) (lf 1144031961552699459) (lf 1843393) (lf 1843393)) (node (lf 8412670172895966150788) (lf 810742496161595436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908905) (lf 90170356465700) (lf 1908905) (lf 1908905)) (node (lf 3228009) (lf 8781388847497343172622) (lf 3228009) (lf 3228009))) (node (node (lf 1044928033423917192) (lf 819740899323330588) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329300565) (lf 1130531059349127182) (lf 68727329300565) (lf 68727329300565)) (node (lf 963856087936163868) (lf 90165322580004) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 13490266249) (lf 819750800632234030) (lf 13490266249) (lf 13490266249)) (node (lf 135802505322663) (lf 9371756724247253647390) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980386013) (lf 9298023804341949300790) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 138004547862576) (lf 17249067261) (lf 17249067261))) (node (node (lf 954862087519248530) (lf 1135012670153392192) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523358271) (lf 7822230227550390878248) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 1135017065582280776) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 10067443792) (lf 3506497) (lf 3506497))) (node (node (lf 125906229469349) (lf 7895918118056491204636) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 864785691690139692) (lf 4899528773) (lf 4899528773)) (node (lf 13429788191944845590572) (lf 130852286693486) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162487) (lf 10067542096) (lf 3162487) (lf 3162487))) (node (node (lf 90673421238059478307651596) (lf 7896107269240841109532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 9371864819434403758126) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 127553751908456) (lf 139104664330421) (lf 139104664330421)) (node (lf 783713201077731358) (lf 1044925280483409956) (lf 783713201077731358) (lf 783713201077731358))))) (node (node (node (node (lf 1597573) (lf 1134993975838007326) (lf 107757508788272) (lf 1597573)) (node (lf 131403384971431) (lf 9371954881531346681884) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323383) (lf 138005085077620) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13758472325) (lf 918841538447507508) (lf 13758472325) (lf 13758472325)) (node (lf 499739) (lf 7822320294045380313118) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 7896161326730020814902) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 138001997496390) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 112161125417036) (lf 1286299) (lf 1286299)) (node (lf 17248559293) (lf 9298059825442386935848) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 963886874261880910) (lf 16040927463) (lf 16040927463)) (node (lf 3408207) (lf 17180983376) (lf 3408207) (lf 3408207))) (node (node (lf 127005338443943) (lf 774704903049543708) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 7896161321232462676012) (lf 15772262603) (lf 15772262603)) (node (lf 69826438094895) (lf 891797947766325260) (lf 69826438094895) (lf 69826438094895)) (node (lf 711654507528044572) (lf 140753058824296) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 11074084997) (lf 92369916117032) (lf 1071964470836330564) (lf 11074084997)) (node (lf 7717969971) (lf 6715389548831227346974) (lf 7717969971) (lf 7717969971)) (node (lf 6510272597) (lf 9298059832039456702516) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 1130538757407031332) (lf 1040507) (lf 1040507))) (node (node (lf 10671480971) (lf 864791188510081078) (lf 10671480971) (lf 10671480971)) (node (lf 2056363) (lf 7896161313535881281566) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 918839882334961728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 138005084799056) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613777399822) (lf 138551552344142) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747322053) (lf 9371909852132142661672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059530792) (lf 9371954913417183887446) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3375457) (lf 882782498147827724) (lf 3375457) (lf 3375457))) (node (node (lf 57727649128487) (lf 9371729701549977747484) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629957) (lf 7084369475098456277038) (lf 130306960629957) (lf 130306960629957)) (node (lf 17181819112) (lf 1130493675953225742) (lf 17181819112) (lf 17181819112)) (node (lf 900809546141335580) (lf 127553416003664) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 10134610055) (lf 900827139401121836) (lf 10134610055) (lf 10134610055)) (node (lf 1098977826827436180) (lf 8264925058224903012382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 1130537658029604902) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 105558351282211) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 8264916056523206393896) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 9298122889031309770816) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1130538762373087342) (lf 3457327) (lf 3457327))) (node (node (lf 1351843) (lf 1144037459110920259) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 9297969755648862617644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 10402988080) (lf 7449976939) (lf 7449976939)) (node (lf 3244397) (lf 747675608838094862) (lf 3244397) (lf 3244397))) (node (node (lf 3154485291) (lf 9371765730346996776988) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 9371810776238875213870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662549) (lf 1130538755930636302) (lf 16443662549) (lf 16443662549)) (node (lf 1134996726765027356) (lf 1107975676205858852) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 9597722763) (lf 900815593925050414) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161190) (lf 819741998834958366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 7822320307239519846454) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 138005219033136) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615985488019) (lf 1144019866924638272) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 9371756729744811786280) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 9371900862525073948744) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 1098968478159634468) (lf 3195205) (lf 3195205))) (node (node (lf 125906229436549) (lf 6641584557038233780252) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047028807) (lf 9298023798844391161900) (lf 7047028807) (lf 7047028807)) (node (lf 15906726061) (lf 138005219180662) (lf 15906726061) (lf 15906726061)) (node (lf 3449251) (lf 90169885982756) (lf 3449251) (lf 3449251))) (node (node (lf 846771849111306380) (lf 918820091125661724) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1135002771931119662) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 138004682408046) (lf 65428660084791) (lf 65428660084791)) (node (lf 819744752982736926) (lf 1107975676206120996) (lf 819744752982736926) (lf 819744752982736926))))) (node (node (node (node (lf 1597575) (lf 878296496611885096) (lf 140750776483888) (lf 1597575)) (node (lf 1071961176664260774) (lf 6641584558137745408030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 7527136372163099492404) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249001717) (lf 90170355744804) (lf 17249001717) (lf 17249001717))) (node (node (lf 95118293049477) (lf 963869282075574307) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564861) (lf 9371846796239801221150) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 9298122883533751631926) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 1130533262130511942) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1008918473160097859) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 7896125290236420390952) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 1135024762163740750) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 738672811656380428) (lf 3244369) (lf 3244369))) (node (node (lf 127005875364007) (lf 9297933718055750565916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 9298122878036193493036) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1044920335097200652) (lf 17114718439) (lf 17114718439)) (node (lf 774708756574732316) (lf 882795696984981540) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 13221601413) (lf 963877533915988008) (lf 1044943972181082182) (lf 13221601413)) (node (lf 12282388627) (lf 7822194193255813709854) (lf 12282388627) (lf 12282388627)) (node (lf 712777) (lf 7896125296833490157620) (lf 712777) (lf 712777)) (node (lf 2056427) (lf 882796796832153638) (lf 2056427) (lf 2056427))) (node (node (lf 11745353871) (lf 107214598160438) (lf 11745353871) (lf 11745353871)) (node (lf 4362575917) (lf 8265105202209998159902) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 9298077853035035983936) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 17181925456) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140077751713934) (lf 963886881576763476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 6641611587432091074604) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257833) (lf 138004682096667) (lf 15638257833) (lf 15638257833)) (node (lf 3539297) (lf 738671712278970382) (lf 3539297) (lf 3539297))) (node (node (lf 7046766629) (lf 7527082315773431414812) (lf 7046766629) (lf 7046766629)) (node (lf 990904631520952460) (lf 7822239238048180518958) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986896947) (lf 137998239137806) (lf 7986896947) (lf 7986896947)) (node (lf 918820090991370268) (lf 7305658340891777351716) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 13355901063) (lf 1008900880973791267) (lf 13355901063) (lf 13355901063)) (node (lf 7986405427) (lf 7084360459103108497438) (lf 7986405427) (lf 7986405427)) (node (lf 1728715) (lf 9371954894725486215220) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 138001863180336) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117108525670547) (lf 954868685058244672) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 783718699374067752) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 9372081002112122585152) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 90169886703652) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 7527091331768779194412) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 108862054137926) (lf 16040943819) (lf 16040943819)) (node (lf 3244399) (lf 7305793436785970806798) (lf 3244399) (lf 3244399))) (node (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395977) (lf 7896107279136445759534) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 137999716352036) (lf 16980549861) (lf 16980549861)) (node (lf 1144000075715338268) (lf 8560172045895129923620) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 7453250302387237781643) (lf 107214061289518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976408625308) (lf 9371846809433940754486) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2105597) (lf 1130512371275055172) (lf 2105597) (lf 2105597))) (node (node (lf 118208171532423) (lf 109962102161480) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 819747496393097256) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 9371954905720602493000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 107761266884656) (lf 3342661) (lf 3342661))) (node (node (lf 8412526037914533249156) (lf 7527028272577902870556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 8265042159511796252716) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 1130481581190922252) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 1107975678219698212) (lf 3391869) (lf 3391869))) (node (node (lf 1062952877763625100) (lf 954848888547295260) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158341) (lf 9371900848231422787630) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 137999716368420) (lf 16577880279) (lf 16577880279)) (node (lf 864777994370547742) (lf 1153049058962374692) (lf 864777994370547742) (lf 864777994370547742)))))) (node (node (node (node (node (lf 90119) (lf 86866653634590) (lf 7305793449980110340134) (lf 90119)) (node (lf 61026184060967) (lf 7896161312436369653788) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206597) (lf 9372080992216517935150) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 138001863852100) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797121270128132100) (lf 1135002771931029550) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532535) (lf 7822284265248361283614) (lf 532535) (lf 532535)) (node (lf 6510338079) (lf 9298077847537477845046) (lf 6510338079) (lf 6510338079)) (node (lf 2105569) (lf 1062957274601717828) (lf 2105569) (lf 2105569))) (node (node (lf 963870386419851410) (lf 963880284506996808) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325175) (lf 7896071247040891846696) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 1144026463994495052) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 891820487486259268) (lf 3293511) (lf 3293511))) (node (node (lf 88858040197222780681601030) (lf 9371702679952213475356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325892) (lf 8265060173910305767468) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127590573) (lf 1130493675819008012) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359103) (lf 891820488291565636) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 819747502097350696) (lf 891820483728162884) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 7822176178857304195102) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116066455) (lf 9298023803242437673012) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134952) (lf 1130512369127571492) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 9298077834343338311710) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 7527172407557188288576) (lf 17248821471) (lf 17248821471)) (node (lf 3440925) (lf 140754334302278) (lf 3440925) (lf 3440925))) (node (node (lf 12684861589) (lf 1144026468625399884) (lf 12684861589) (lf 12684861589)) (node (lf 1728707) (lf 1134999473396236328) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 8265105231896812109908) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 7305649320498383061004) (lf 3359067) (lf 3359067))) (node (node (lf 8486322021408760414342) (lf 7379481341585722294300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 7084360467899201519662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 1130534357749841932) (lf 16040960233) (lf 16040960233)) (node (lf 878300893853155356) (lf 17181098032) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 2617368583) (lf 1144021519011135528) (lf 1153055658313941062) (lf 2617368583)) (node (lf 99517816152213) (lf 6715398556030482104350) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054145634376) (lf 963869282075787316) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1711436586065690684) (lf 137999850012710) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1171597) (lf 1135007169977540662) (lf 1171597) (lf 1171597)) (node (lf 8389107765) (lf 9372080983420424912926) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1135012667535769664) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 1130537662458789992) (lf 3211559) (lf 3211559))) (node (node (lf 1581213) (lf 1008923970718318659) (lf 1581213) (lf 1581213)) (node (lf 7822338331541218279556) (lf 9371729710346070769708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241449) (lf 10403086472) (lf 15638241449) (lf 15638241449)) (node (lf 3342691) (lf 7305649321597894688782) (lf 3342691) (lf 3342691))) (node (node (lf 128104447385737) (lf 9371756723147742019612) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806791) (lf 7379562416274619760686) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 85221681266702) (lf 2007157) (lf 2007157)) (node (lf 954848888547205148) (lf 1153012775078117412) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 11342520453) (lf 1144008871808360492) (lf 11342520453) (lf 11342520453)) (node (lf 135801968418983) (lf 7896017198347805163550) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 7822284278442500816950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 127553751547952) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117110136283269) (lf 1008911880586788928) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 7084360464600666636328) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 954873077803106376) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 17181081736) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 7526983236581629083676) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 9371765739143089799212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 138004279656552) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195253) (lf 91269532647462) (lf 3195253) (lf 3195253))) (node (node (lf 59926672416805) (lf 7527172387765978988572) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 7822338317239982850094) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 138001863835716) (lf 16443416757) (lf 16443416757)) (node (lf 774708756708950046) (lf 8781541981979301953572) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 1138821) (lf 963877533244899358) (lf 1153049059096592422) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 9298122869240100470812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990909030104334484) (lf 819754093462863924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421687) (lf 138004279771240) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95118293049483) (lf 864790088998453300) (lf 95118293049483) (lf 95118293049483)) (node (lf 434217) (lf 9371810767442782191646) (lf 434217) (lf 434217)) (node (lf 8523604047) (lf 1008906378532208694) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 1130537660042870852) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1144024267454660680) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7822320299542938452008) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 9371909871923351961676) (lf 7986798663) (lf 7986798663)) (node (lf 3391821) (lf 1044943974328762438) (lf 3391821) (lf 3391821))) (node (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839325832) (lf 1008900880974069804) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826438324303) (lf 137998104920076) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473791) (lf 108861583917126) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630814725) (lf 900827139132686376) (lf 1153030369411907652) (lf 4630814725)) (node (lf 1369129474381430828) (lf 9371702681051725103134) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108003719927611542) (lf 7822320306140008218676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17181868264) (lf 1062939682415673380) (lf 17181868264) (lf 17181868264))) (node (node (lf 9961593105863866925062) (lf 1144013269854871604) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466539) (lf 1008893184392675358) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 8265042170506912530496) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 138004547862608) (lf 3359007) (lf 3359007))) (node (node (lf 1288081172555055118) (lf 123151745400899) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 97926681079912863791333380) (lf 9298113868637915480104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760168) (lf 9371954912317672259668) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490139) (lf 1153011673955860492) (lf 3490139) (lf 3490139))) (node (node (lf 2751782949) (lf 7895990175650529263644) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 7896017207143898185774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140753462198504) (lf 85222218645518) (lf 140753462198504) (lf 140753462198504)) (node (lf 864780749122306076) (lf 108861718134854) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 10134560903) (lf 819749701120606252) (lf 10134560903) (lf 10134560903)) (node (lf 846776247694688404) (lf 783713201815928862) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 7896161325630509187124) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 1130533259983028262) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10134659219) (lf 918839888039215168) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 7527046293573482151976) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 9298113881832055013440) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1130534364192292972) (lf 3326247) (lf 3326247))) (node (node (lf 123158188507292) (lf 1135030262339436640) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 137999716253732) (lf 15638012073) (lf 15638012073)) (node (lf 3309929) (lf 9002749776382260445198) (lf 3309929) (lf 3309929))) (node (node (lf 1044928033423917192) (lf 7896026204447548293148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 7896071250339426730030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329169461) (lf 1062934733740933134) (lf 68727329169461) (lf 68727329169461)) (node (lf 1008895937198424092) (lf 1044925280483147812) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 900812293645844612) (lf 878301994572759086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322647) (lf 7084369466302363254814) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 9371810780636921724982) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002337) (lf 130852286480432) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 954862087049461892) (lf 1135012667535679552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309039) (lf 7896017203845363302440) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 1144024264971239496) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 17181098120) (lf 3522881) (lf 3522881))) (node (node (lf 125905424130181) (lf 8264852999531353325596) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 7822284272944942678060) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429720636300764741676) (lf 138004682309742) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3252619) (lf 129752439619692) (lf 3252619) (lf 3252619))) (node (node (lf 130303739125925) (lf 8265042150715703230492) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 954858784151945262) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 138004279754856) (lf 134705544077493) (lf 134705544077493)) (node (lf 878297595452440606) (lf 1062939679261327396) (lf 878297595452440606) (lf 878297595452440606))))) (node (node (node (node (lf 1138823) (lf 1135014319085289502) (lf 1044942872669356080) (lf 1138823)) (node (lf 131404458746023) (lf 9372080982320913285148) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269653250196) (lf 9297978767246163886132) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 138005219295350) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11611119757) (lf 98966985883700) (lf 11611119757) (lf 11611119757)) (node (lf 1007677) (lf 7896107270340352737310) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 8265096208204882935862) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 1044943975603830854) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 112163272900684) (lf 1302683) (lf 1302683)) (node (lf 140750441922748) (lf 9371846801737359360040) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 1135023662652096590) (lf 16577798375) (lf 16577798375)) (node (lf 3457359) (lf 6051171644292049518604) (lf 3457359) (lf 3457359))) (node (node (lf 100616656707719) (lf 7822194192156302082076) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 8265096202707324796972) (lf 13758980235) (lf 13758980235)) (node (lf 13503516619794991923246) (lf 1130512367516958732) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 878288799225069596) (lf 140753864130676) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 13221568645) (lf 107213658636328) (lf 1098986069003206724) (lf 13221568645)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 712789) (lf 9371846808334429126708) (lf 712789) (lf 712789)) (node (lf 2072827) (lf 140754334023716) (lf 2072827) (lf 2072827))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 2056347) (lf 8265096195010743402526) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 7822338327135587500096) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 138005219033168) (lf 3522847) (lf 3522847))) (node (node (lf 10671546511) (lf 139646433083459) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 9298167911833444024360) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621353596925313064) (lf 9372081014206750490710) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3408225) (lf 891789697402585100) (lf 3408225) (lf 3408225))) (node (node (lf 7046766631) (lf 6715425576528734748700) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 7379517380278345973806) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181802728) (lf 747682759824424974) (lf 17181802728) (lf 17181802728)) (node (lf 900805692213452828) (lf 17181098064) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 11208351879) (lf 918828892922937388) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319459988) (lf 9297942726354516951070) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827019) (lf 9298122882434240004148) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 1130538757541249062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 105564055650368) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 6715398561528040243240) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 9371909865326282195008) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 140754334629998) (lf 3506479) (lf 3506479))) (node (node (lf 1368227) (lf 1144052854756982908) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 9371756731943835041836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 16845439024) (lf 16040960235) (lf 16040960235)) (node (lf 3309933) (lf 1153012773601722382) (lf 3309933) (lf 3309933))) (node (node (lf 11745468587) (lf 7379562406379015110684) (lf 11745468587) (lf 11745468587)) (node (lf 44535523156041) (lf 7527172397661583638574) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662517) (lf 140754333843470) (lf 16443662517) (lf 16443662517)) (node (lf 1134992876326379548) (lf 140748494602276) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 13624254603) (lf 918829992434565166) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220161174) (lf 7822239229252087496734) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 7896107283534492270646) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 17181138992) (lf 17249067201) (lf 17249067201))) (node (node (lf 118208171532435) (lf 1144021520621748288) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 7084369471799921393704) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 9298122893429356281928) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 91268592304166) (lf 3227973) (lf 3227973))) (node (node (lf 6641602578041397330052) (lf 6715371533333206204444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 9371810775139363586092) (lf 5436416069) (lf 5436416069)) (node (lf 130307900154029) (lf 17181139080) (lf 130307900154029) (lf 130307900154029)) (node (lf 3187075) (lf 891802896105521188) (lf 3187075) (lf 3187075))) (node (node (lf 1062952877763674276) (lf 7896125283639350624284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 1144009971320078382) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 138005085061236) (lf 69826975031351) (lf 69826975031351)) (node (lf 819741998096760862) (lf 140748494864420) (lf 819741998096760862) (lf 819741998096760862))))) (node (node (node (node (lf 1204363) (lf 783718705078321192) (lf 127550328799280) (lf 1204363)) (node (lf 1071952929991475342) (lf 6715371534432717832222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672326) (lf 864790089736650804) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896681) (lf 137999715532836) (lf 16577896681) (lf 16577896681))) (node (node (lf 112710479093893) (lf 963869287243235380) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548467) (lf 918821190637289502) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 9371909859828724056118) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 1071965573368102982) (lf 3244303) (lf 3244303))) (node (node (lf 1279055281468424204) (lf 1135019267223158860) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 680003) (lf 8265060171711282511912) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1144031961552699470) (lf 16040911047) (lf 16040911047)) (node (lf 3293521) (lf 82472767717388) (lf 3293521) (lf 3293521))) (node (node (lf 127005875298439) (lf 9371720694350722990108) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 9371909854331165917228) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1130531059214909452) (lf 16040911023) (lf 16040911023)) (node (lf 783715955829489692) (lf 891802896239738916) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 11074183301) (lf 1008898686447255592) (lf 1062958370958999622) (lf 11074183301)) (node (lf 16308953267) (lf 7895981169550786134046) (lf 16308953267) (lf 16308953267)) (node (lf 6510256201) (lf 8265060178308352278580) (lf 6510256201) (lf 6510256201)) (node (lf 2072701) (lf 1130511269750145062) (lf 2072701) (lf 2072701))) (node (node (lf 96217938911371) (lf 963870386754863158) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575901) (lf 9298122870339612098590) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 9371864829330008408128) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 1062977065811017832) (lf 3260709) (lf 3260709))) (node (node (lf 1302685) (lf 1008922875703066708) (lf 1302685) (lf 1302685)) (node (lf 125908377247941) (lf 7527055302971760164908) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 85221547507724) (lf 15638257865) (lf 15638257865)) (node (lf 3162467) (lf 738672811790598158) (lf 3162467) (lf 3162467))) (node (node (lf 7046832169) (lf 810733700068573212) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 7896026214343152943150) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 882790748645785614) (lf 16577896691) (lf 16577896691)) (node (lf 89620667285532) (lf 747687703466000420) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 13356032135) (lf 1008900880973979692) (lf 13356032135) (lf 13356032135)) (node (lf 7986405415) (lf 7379508364282998194206) (lf 7986405415) (lf 7986405415)) (node (lf 2056403) (lf 9372080995515052818484) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 108862053597232) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136283283) (lf 954868679756505152) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 7895990182247599030312) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 918844280381472840) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 9933226032) (lf 3309873) (lf 3309873))) (node (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 819749695416352812) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943787) (lf 138001997955142) (lf 16040943787) (lf 16040943787)) (node (lf 3285391) (lf 882783597659455502) (lf 3285391) (lf 3285391))) (node (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 12396644407632502292552) (lf 8265042160611307880494) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549845) (lf 91269868191782) (lf 16980549845) (lf 16980549845)) (node (lf 1144021518205829148) (lf 9076680879959936892964) (lf 1144021518205829148) (lf 1144021518205829148)))) (node (node (node (lf 1155085) (lf 963865988708352046) (lf 1155085) (lf 1155085)) (node (lf 4362526773) (lf 9371765731446508404766) (lf 4362526773) (lf 4362526773)) (node (lf 1826911) (lf 918834384776822838) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 107762542051396) (lf 17249050849) (lf 17249050849))) (node (node (lf 118209782210711) (lf 109964249645128) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 7896026211044618059816) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 9372081006510169096264) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 108860778528816) (lf 3162439) (lf 3162439))) (node (node (lf 8412526040113556504708) (lf 756690504540028956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077023300) (lf 9371846803936382615596) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16980484301) (lf 85222084411404) (lf 16980484301) (lf 16980484301)) (node (lf 3416479) (lf 140748495421476) (lf 3416479) (lf 3416479))) (node (node (lf 1433647) (lf 963856087936253980) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 9298122879135705120814) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 91269868208166) (lf 16577880247) (lf 16577880247)) (node (lf 878307491057238046) (lf 882796790993518630) (lf 878307491057238046) (lf 878307491057238046)))))))
set_option maxRecDepth 524288 in
private def p31758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458e28c832322c53fb6191805d084e0d923b9c4710821069e3b98fed0a32069c1b4917386463bcc0298362a2c70da41b150d9890a43623b9cef322e61dca7fbd18b1e511d4e3bc87528ee73f847e681a706da3f6c7f683691de6466c7df804b0a2606cc8b18ff50836097c89186cf0dce1dcc2fc85bb1fed458e8b18feca33700dc8ccc1c500dd1a6e3bb869a8ebb1dbc3ae518183d2137c1d39180a21b44341165197803e030a8cac03300dd464e36786e70ec5464609b8104a2ef152426841a7834e3bcc8b9c04f1f41450e28583cd06ad069e7798fed034e1c06191851907060d8a085c1570215105e3058278834f3bcc7f68fe11f4245cc2a8853f070a3f6c0d38fbf01961c0479444138826113420b470181923f348a18f48834f055c0d382711fea032c794802d01923d24024916522ee1c028b9cfe123263efc8c881ab22e6460e0259182a32707148c8c06f00663de28c7c2d103e94636305842ea31707a47f7434b86420d2a8a1c1b3228546261ab9187815e1a7c38151438a26012c0a9831b040a01cc0c591430d9e04b4373870906b210648978f78a30b03247a4510da21a1b128bec321007a45f28c1d16522be448e0a99122865f0cbc1d38feea30315542b7517f898a131c013515fa2be1c1a8bec3b906910ede1db83b308cd09b62fd84d084cf099c13682b88e831de43a084b4a2f7055c0d351798eee1db28bbc7790dea45347fbcff30c463fda3b0c7070b2e1ccc3b051238a22448a8bac41904b204228b9d1631fe945c635286b0a2df077c15c516d82a6144c0c6516b83fe030a8b4c70722be062a8b3c125007243c28b2c31b0a1e106c1ac51638c423fda8b0d0910e01457e39986cca2bb115c1dd515b89aa14ca8acc51d0c36455e26485a4a2ab454429951538a660d5c8a8d0fd0e91453e103818aa29b0c6427183ff06614416093913688630c8c1c09104885f10bc22a8430a297017c855514987da10b28a3c5bf09ee134239fc3210e7d451609d912e84f7013c037427984f20a9c13d514382a608140c580ab22831b2434fc76f0d3d44fe008800d020544f6006810486bf0c8c1af425782d6039c12ac257053e0952847c1130c6a121417c865920b604c2085c05f211d041e0858019020d44ee3028406a273055401d8176a26f033c07446d18eca1b4289ac5050a6544ce27d817ea2630c0c139512f819e04120b0c151005607ac0b0512d819e03ba895c0e504a51e360ab81a98a4a06a2371c78d0eea1b8a894c3ef0b89449e38087678ef21d9a892c15903b2009a891c25f0319448600d84d0a23f144c1abc31b06ad447618d804b06b1446e35f876b8ebe1daa88cc04101d5445e0ab852109a144563a686dd8ede1b72889c5312223062c887c6ef0e911c7e399871ea21b1ddc36c510ba1fa1c62884c3731abd441e0eb821a8e431dd43905105806e0d2a2e1c4d10c76170c23351038582190a880c319065d43fe18d8354a1fb1ddc37f50fb88a611941de50f982a20582321c6330c8543d631d90f4a1ef0c6426c8379065d43d62e08466a1e713641bd85328bdb17b432750f1819e03aa877c393075543b624f830d0ccd43ae2388335077943a631c849b0c2e1992873c11305e204c2099c11305ea02a409950e58a9616da861c2e92185438e165856b0c8d438625283110e721cec37650df8602199a328c4770ca103ce31b864f0ca216fc27884d081db03b400880f2a1bb01041a350d580ba435286dc6390bf6199422a85c4a1b3129432d90d78f0e1cd286ac323084e148c1b350d3861619a2868c4ed0689433e2808534a117136c0b04407860e198a201c403080e119a004c0090002422a866c23f0571432e23883c0a193179c31550c7846e09d2862c04101dd430e1608310a183007c08250bf819e0422334c6390cd142f619081550086009a85dc3ed08cd1d6e3bb875a9ba3374c6e88466a1731aec3a550b789f6010c1a446fb8e661bea35dc7790d751b0e28c90b28d1f1a3c361407d823601f2845c4d90a66420c19847258ebe1c92357d08b0d5d42d61918360a1670c8c1b150ab864642aa858c48709222e3a851d0a30d5d42be2c6822087a30f44856c6910d6519063198640a157149c1b150a98a4a069a853c157035142960678102a1471e2439a50a181c60374013509f83ae088284ec471081d426e1918366a1330c8c2938366a12f055c29381a8a12b1bdc34cc76f0d311c4e3c487128eab1dbc3aa50938c6e1942848c7790de9423e29381a68e2f1a9439b46918d221c5a846c77d0e6d422e3c4877aa1131bec39986c0a10f0b4483b50858aa20e42331c6390cc5420e37a87790e9542060eb821c880b1014233507f8d261e0a83ec07f0ac641da83dc7870ef541e60ac815b057141de0eb81faa0eb0e5c23346458c661912839c6eb0d4b1dfc352507182ca0b5c0fa506f864a0c9c233506d8646147c02e8362a0d708dc833506985820afc4f8506783ae0b5c15c41238222048a832c77d0dd51cfe27b834a8ddf1ddc36246958d2a1bba345c68b0e7e12d236ac7650da91b4e3c486d2a0c7033c013506187da10423bec77f0ef9417e374905d8f121aba82dc7910d6b1cec35a47878f121e1a82cc29f04e9415e16b81f6a0ab0c44355c7870f121ba2349c6930d55414e08882bf02454146089848705d604c2827c3950775) (ReplayFast.packedGroup 6 0x437e12c910f1e8e3c9c7e590df1f7944a602790b70eca1dc401b877900ed443e7de81b31f95437e0398047040a437a85bc771006200dc0148011009e01dc88990b7221e042412c912922661b648a08f4b1e8e3c5c7a285051ef642447a1874b037e438a8a0c3c91fc63c9c7ec8fe91ef6140c8488ff30e9614d2899c033006200dc014807722663d2c7a38f171e8a3d047bd86f30dde3ca40da8f42a2670f247bb5129a226013c3b88011020a01dc01b90b7161a050c1488ca8a23f01247d087030d3e02b40598073040a3c8a85bc04f216d444e0338770a2233c841d18fbaa21f013c85a5083a106438a882d10f21c542de85a90b71fc60de47ec50ef86fa0ddc7ee50ed8a0a0d5a874c047040a141c0c550e389b214c282cce2922be3ca27f6d059062d1dc603b8771009e42d403780cb0356071487490e31fda0f247a091831ea218847a94fed99d210ec6758fed028a44ba871d0b521c543a603b837121c73d1c7de8fcb1e4e011c10280731eee033c8978109025a096486fc0ab2282061a3b8c04f0ee201ba7bdc3a321ed1dc63b881ab009e42d40e58f7b21be44bc39c813f21e2432489b50df9eee0f2479e50dd8c5e16fc3164f7ba16a33a486e82711ef644bc0a2843b19d53dee7bd8f76a1bb041c6398143050e32a2868cc25050e305285bc37306d63f723b8c04f216a1dc2854c513040a3f367e68e28a12f13cc1a44f7b9ef6422e28285350e9243f41ab90ff0092106c7a84ff7860609d27fac1cb0ede1dc27f9cfcb037e3f8a7f8c089004d3fb61aa8f751e7a3dcc7f0cfa10a2608147e64f4d87920f1c7a64fdb815e45040c54fcd8e12433c0c54fbf8f123f3c0d98fc08f1306dc0df8fb88eff14840d2477986ee0dc47ec477584b2041a3b8c37d06e23f8a3b7c52706c91d9628c836487f341bc1fc475f809a42ca3a2c50722251bfe26a86fe8e87141c888473b8a161dd239cc05b22e91cce190914682a3054484547318c66438a2f6c6370bd91bc61ec90ee82c705440b1411f8222047a090c11102410cb618c832c86670c641994135822604d2098c113026104be089812e831f054c0c7418782a6061a1acc31b06b1062e0a9818a8313054c0c4465d8c6a197232cc6350cb1195e31a86568c8f18cc323465b8c6a196a35bc6f10d6d1ab637886ac8dcb1cec37246e78e761ce2370c6e70dc11a8637386a080171ccc00547078e661c1a388c7650e211a363bf868c85371dfc14d470f8efe1c3a393c7890e4d1cbe3af87708e3b1dbc38e46978ef21a5a25ac74509691cb63a184b488931cc422447298e5a1122393c72708911b9639784488d1b1ca4224429b8dca0a6a005c68d00153e86289804b07920d5a7bcc51f06bd3d2602491429e53012c8b64ef382aa44ca715c63b2251058627081609c53012c88f46518c6e1942099c49102651dde19090dc8edb18e486f47518642434206cc11901b1171631d85c48cc318e433046658c721992333c6390ccd06960ab81a48347055c0d1439b864a0e6a095c115025505fe0aa817e82fb05540be417982aa05e20bdc15502f506860ab81a0868f0c841a3434d86420d322b0c63d0ac1193e31b864e8c9b18dc326464b8c6e192a1b2c32306c905de0aa8176827b045c09e46538c6e194a37ac2cd0c890d261908348868b0c841a246d980b642a2367c5231fd91b1618390e8881318e4876436780be425a1b0c321216d0d56024804b1e81063615782a904e901de03b8fe1031a0124367432f8a0a0c6c8aa8354834f0fb42144077834e3f340df8ef31f42013c1b09173034e43547fa85030a4e0c8c1b3841907023f6c26c83690a661d2c3a487790eee1bd43b680770bf20964036810a80ef3e841b0852706463bcc02783670846108486a8ff522e63de406781570066009c0d383811fb6136418c83691c5238ac2dc85bb1fe60d8c233839900ee134479484f1005a0cba125c24b22090d8e094840921e10d861b08fbf034e3bcc1c08fdb09b20da42838fa121aa3fd48b4804723090d867df83231de63e8402781a706c20d8c2108423096e147c7f891a30d8a1b3e8cf8f488d8b3bcc0d3850702a60c8c7148e2b008e082c0c586cf0d8a1b9c3bb87510db243cc7ed803708620d2423884671f9a0ecc1d88ff7045907f62df861a83f307e415081fca34b182c315519b870242ca8b9c52722e5458602990b2a22706d48894fef8a3e42ca137d16106ad04e61378139020506367bc8ef31fde069c7e681b51f42013c7f0850506ea033c0c687770e9214d28bec4f322f941ae181906a8a5f1d2c2974fef9f7e3de47f78fa0a2eb033c8d2515b848603ba867c6e70d9d1bfe0df8530831b054c18d86c50dfe06348ba8358a18b04fc8524fef9fc2033c8d387070e661d3c7e681a706ea14140df90f3226a466c8ad90cf1fb6134c7f98fef1fe20c842058557218a175c88b51a79de601440d383750a0a0c6c1ac916508323fd48d2c2710211468e0da8fcca3430e5c1e05111836a054c86782072221467e0648ef2a227054c1039112a1a7126c8695169836e448c87ad10f0a6542a60ab827121510fe687a846701ae0fe2198c3190661453e0a9818c8eeb054c8a1820b22d106a602d815704e206a2395c153229d1c8e22487230eea1caa8cec4d90a0214c28cdc4d72269462e02f90988e8f1b3c25a86e70e8d)) (q (ReplayFast.packedGroup 6 0x5f27a6c02f06de058c85c91349e9708dc7a3c30304ed3d16116911509553d06225842c9e7f00d40374f3d85ae41da796c05100dd3c9e2f38e2a9e4b13bc0bd4f1b8d761d2c2984f178dfa1a3c0b1475ba2f606940be906b02f51c0627d817c8df313ec0bd469f80a61c0234ec03502ed12b602986c2880b00bc198816307f6456a1e2c50721510efe1df844f07890f8e289804b040e0f1c7e6426f8b0616c2125c521214d085e10c877e842b420c7bd418f860a09da058c12d029d02b605880ad1e7d02ce3a584aa815b02c40c78f471b6a36cc056805104de0da48d686d901963d4478b850f0836085428d8385034a45ec7a28259060609940168069042e3d3c79e80b30496101210bc5bb229a17e439786f8842b02c405691ad0db2063c7a3807704de01441b48f4b070e00dc7a182151e9a06fc84542158db236d46d98521034a45ec10b821504ca0ae4315824b1e7902c605683e304de0e141c1836900ee02c402881c50a3606940ff80cb1f3a3c740169140816312b403b80ad07c6071402880cb0a3606940ff826f070a0da436c804907921d6c78d912f025a02c434e869f005a1c0c8b28f2c9e373c6c02483c900e602bc34f870322ca3df23adc0491e4a3f7c039918722c902ce02881570066033c8a2912f022e04fc110913705420ad40ee8251004e0c9405944ad815a0f8c02880cb04de0e141c1836900ee3f6479383a3095a1d6c7a044ad870a0e0c7ec80cb1e4e01dc1d18369095a1d6e7e587710b4e3f92256c0771fce3e7c0e280cb1e4e00b41d186d91fd214247e583e10e361c64848875b095a44027dec2fb062d3e8e01683a31e570f8438d8719212243f489944ad895a197a1f1c3e3009201dc1e480ad00a209bc1b48fbd1f9e01b40658f2b00e63f047fc8521034a45ec0ff80af0d3e1c0c8b28ffb04e23e8a7e0c0491e9208248c34fbd87c60d3c137838700ee0f24024826f06d214141ab87030e3a00dc1f0839d009214141ab90fd0e9212ac29684d309ae0d340df8fd3081606fc7ba4fbb846e093a7d0c52503493e66143823087c702b4028826f06d201dc1f18f410a42426c7f18fcb1fe612ac3a686dd00da032c0d28f2703fe08b40f48fe50b523faa7b9c23f1c550f8e137836900ee063c7f18ff309561d3438e83e300da46ba7a9c78b0cb5101610a82b886c7077c26840b386c610141fc40b18166001c0584f41a132457a790d0fd2209197e10485968a6f102c1a645358a0a13648a9418f815a014484c40ad815a3d0403b826f0a6e3d1c1aa8f4306d214d47a583851e8a063c7a685ab1ea5063e71487030e3a0f841d1818e8a6b0da40da8f211e9a06d428985350e923d4c28986ef21fa453c0c5916504b207fc7a8865f22b13c868a88e288ef306cc8c145379e860da41c183811e963d1428381b521c61d2c8488f7b031f032c78b40ad80ee063c7dc853704de02b47cc47098bce1032056c369009e032c7908073015a0e143848fc0815b3c847dd802d015a04b48978f728e1301241e4850506ae1c0c87e869f0e9202bc8da82091f863f142d48fc6831f14dc024826f06d201dc7d08709219e144c3bc820507921c0c34f80af00e6063c8cf47798a6e01dc13783691f360f2402780cb223e04b48978f74831f063c059453784de0da403b85371f7a0e0c02983810ef23f040658fbb22223c841f08f77a1de3dea3b8c4df00e600b40f48087212a440229bc07704de019429b80cb1f3e3ddc89780cf025a437c084453786d20e0c1c080cb00a646f429b8205008e1dc47ee8f2b00e60e8c057869b0e320f828decfcf1f923c8c2838fcf23773dec848874b09b214b28dcc4a3029d1dd620680ee831f04b43ba818e8a6f06d429b50f7874243da8dbc46d0c9546d626a852ca367013c89751b18a3e426a8d7c43b164546b6036826ea35711a42074fe1808e3f82882c74921c542a688290e88a6f14dc87447798796426c28f8fc48ee30f2c84d851f1ff109be3b88f3f215201443b787790ee201dc13781c50a3601bc0d28029006e00c40ff91419f3e3e7478e83c9009201cc1d19141015d09be85487790ee209bc03b51a9a2160f828d3c0df01b145ce26b85329ef700b47bd426f80a21dbc8b9806f006e00c4137517380a21dbc7cf8049079206ac8b950a98ee242a479f51a3862e0a7c13950a98ee23e6403b87710ef242a47d087030d3e01241e48f9b040a02bc039919f81963c72854c771215244a47cf50a98ee242a479f45378dde14da854c7790ee201dc8a38f9f079242a28c2c205031545d601b910f89da0d227fac2051fb51de603b8771221e1de401b80530eca3fd403751739f4614141ab9151a2a212aa854cf99008e3e7c7d18f9b036a42a28b6c47122d3103c22e83bc84df3c747d18f9f1f3a14141e48049005a09bc7bd50ef8e3a1bda3bcc77900a61d9487745378e9212ae29b84ab0a69457e1e583c91fcd4556205873ea28f014c85a512980a61d92889c49f0279443e1b88f9ea16f0e5c03e4e279c4a389c233477180ee013c3b88011005200dc0188033216e44a4082812d2226443c79e869d8792012488f80ad0db2146c0d281ff01661a7434f90910e060d5c255850f1fbe3cb48a1c3a3220102b602483c91e423eec8888073015a450634e869f21221c0c899d10109560d5a887c771009e42dc3b280331eed) (ReplayFast.packedGroup 6 0x494c0d28ebf035649521cfd2490236045c0618119023639440ab802706420e7a923d2490236045c6d28209018635ea737d25f248e368242ccdbb021e0a8c15981fb08ca0464155845302360f0c190802702ae08747378e512492497c42c8da0a4bf07940f48e2e9ca3497c10482051ca1497e232845b08a611846db82071ba139be08d8117018536ee08782a3056607ec23281190556114c08d81171cd636347378e1d24be07ac1e18321004e055c10e8e392492082c0618dba821f0a8c15981fb08ca114c0878e6b1b1a49741e0925f9c3a07ac42b83a51cc549766c68e6b05460acc0fd84650232114c08d8155217a073401383c31cb60c8c1d38e5f24ba23ec0368d54a4bb0dbc73381c71aa9493e71e82051b7d21666c48d7b1b0a08140f39248839b046408d8858821f043c15182b303f6119408c8453023607340f381e91b0a055485e80270786364419184bd1b2a05ec3f58d9906d623ec8b5c06d0a9e0e2a42cc17b02aa12f401341cd85460acc0fd810f039a114c23283c30fd6215e08c811b10ae216401347eb8fd60e941d08d908fd736641d38e7e873f045c42d88590fd602a46df83a71af5073615182b303f6493c08c811b064242f4013839f1a76206c036881b099a131c26781190236073269dc6b9070a212e6a681ad1aa11ae635c81bb036a386a35cce2d035a39221cfc11b02320c8401384bf08ca114c425410f85460acc0fd924f08ca0464229811b1b423934087802702aa12fc71781e5035a206c1cf8e870d72212e1e083488d73133426384cf0232046c03681cc873f0a8c15981fb02aa38bc6d081e508ca114c19483c324ae215a087c2a3056607ec9278e4d1b42163408d811706420c8c7438e9b005a144c025810f1c5e079427381ad21f20e7c35c410f897a05ec0878ebf038e35a21cfc6ef230a062c8b58dce821f06ac72683231d36012c28983211d0e00b469d82b3021e0454155836f09b2497437d8707066244047bd835706b20e7c1f384890d1a1c541e980a7040a086c3d0808510954976289874f1efa3ab292cc52b03a1493e232811908a6046c0ab8027064212f41e1924f1b424964717817b24b707046b4525986423a1c0f2885924af0e8c756525583ca20740e28d68a4a70c8c74d83211d0e0dbc0dd8855103a01b46b4524f88a6119419083c3249e4932928c1bb1e360542927c45308ca0c841e181e710b2493c6c883a11b31493e190924ea49b12f4190924d03d22164927c3a7074a39fa926cd8502f6070469f524b9b4a368426a82a3056607ec6c681190556046c6c4821d040e49240f38d8502aa42f40138d9106463654025836f0e89492608c811b10962124013524783ce3612922c19703a117b623982db0bd9490e0c98195213507362a781cd02aa009c0b784d0a48315cc2bd84d0a2a30f64042811f22a20eb291fc4f309e210328f8c67d23e148f624e860b01fe10b291dc67d05c211ec90b90930ba648a291cc54b0c0e0d6c2cf81950a5148de31e92358aba119a919c15902ae086a19cc339072148c607b80fd004d48be242863502221a32916c24d242548ae0ee8220a45315e42b884d08bb7176c2f584d0a44f12042428cd6a44b0e441c485192135488e38b84a4a44314ec90fc35b070d027e04f812aa43b12142438a8ea43711d433f85df242d48660c8821ea42f0b84327521588f647c2908c2bd044e4842909c4f902fd088e301849b0cc9087e11182a9043d48460ea81eca41f15fc1dd520d832209e2905c679240b1684902520986060644903c18d043948161858666834714940d1520387ea0362900c2d5212547fe226842ca3fb015c0d0476f8d9e1dbc13a51fb85f2124c32d476d89361db28fcc4f502f542be05390ae841f1b5c10751f789ea05e28fac6050cc91b5e35a86d6a3e7064410e51f185c2424a8f7c6730b4244ea1d6c393075947b633f85e10c9d47ae2c6865aa3d3066c89851e78afa15d426851e585da19628f1c2c70b9e19128e3c2df238d477e04991dea3c3059412751df8116009a8eec1650391476e11b8252a3b3115c1e051d789e60d2a8eac19704e5474e8328646a3a311741e046e38dc619628e7c3930751471e23691c6a39b13dc1a451cb8a42068a8e4c7870cb5471e34191bca38b13d40be51c3859a158c32351c182ca09428dfc3ed085546f62c09092a35f160c04d81faa35b42b41e9519fa0b604d28cbc5950cb5464615781f6a30f0fb4206515f86c210328adc5f70cb14556042811ea2a702f411051518e221aa28a2c52322c1450e2f98658a28313e40bc51338082425a0bbc03f02ed44a60c8821aa23f13bc0bc511580ba42d27a8c4e71ea144462779105806a05ea879c1b91ea1438e1c19128a1bf00bc7e690892299418e02a9062a19f144c0c550b9883204dc02a9197021942a602a9190a13301647f7421780ae085a84ac50721e5422e01d817a9fcb13ec7f2440589ce1012841c03b01993fee01f84f9049a05f27fcc03d068d3fce26d8f509fd313ec021834c9fcf1b741164fe580860d2a78bc039024a459c89b83fb04863c5c1984fe38a020f1c8a94fdf80824552395c50d0e553f7620c909a9f9b09147e64fd980ba1b0a7e9c4e722013f3627281629f8b139c8a14fc3872a15827cfc23704ed3e7629381a49efb0dcc2984f518056079487c4f4f89f2))) (q (q (ReplayFast.packedGroup 6 0xacc08c82ab023621e4722821b06aa36246bd8d85035a0f241028add10f6214e033802686ab0aac1598e450436119443c82a31b6e07d46bb808702ba043c229837110a60ef46df83a311fa0d540f2806916f10d5670d83551b66144c1e48073040a462247ec1190236009c42b8e3d1229214e15582b304360dc408c811b006e009c69d8e510b4e1ae4733806d10a638f447e4e67903620d471ec1e5079236ca69dc87500da34ec40f4dbf9c4236fc71e81e5079208145a048799c8a21e243ec1e51c4121e61598db7021e11942298321077a35dc0ae82ab0436399c43c8e510b4e1ae443e8e491c7a39de2828373042936de6bb808702ba043c23282b302320aac229811b02aa42f401a83bd004e371c722821b1cce21e472885a710fa39246db8e3d06e60f240248fa290fb144c1028dbf06d6372c0da821490f321e443e83a3079236fa733cd891af60f24102887c9c8b03240434dc78646021c0ae8d951cf60e8c06483231c820acc155821b1b86081443c4d77810e046408d8d771d260c8c6e38155006a009a6e3ce451b32021c0ae82b305460aac0fa807703ca06b4064821b1b8e08145648067249135de722808702ba35dc0d98e669cdf03246e34e679b320574733810e903b046408d881b103a009a733c5130096046c08b80c31b8e01cc7fa83cd1d62398e2d48eba9aef0acc1558acb8192086a34bc245159502ce7318d94810f02cc6b28d77021d001e1b5802d07c23e8c38d80070d2e021a731c3c71b49397e7458dbf042e38f272dc3c707c138e62e985c49aef16b46bb4e2f9c8a38f470d83a303ca2de26f1c317029d377e01f922c816702cc1be8d608a5f1aec2974d8d8992162a6b8c1bf042934fe025874490b301cc1e68fc0905b06ec7f940b382ba046408d80b31a7e356485e8d4d03763fcc35d874b0236046485e8d4d037612aa3afc041226d02ce0ae84d9023204540df80b30a661d2c84886bb1a7e351c0168f51066245346a683fb1ae200fc12680f0816706fc05985070a0a06fc08c811b0d7634fc6ae8d511a8e3d440ab8d4d007e0c8c01341b18aae445a0aecd5502ba399c6c682b30546377c3af815502ae07d470e8e39039600ac26d81bd0a0e06c4416853310361d2c3a48085212221648808e5f0702396a3afc15d0ebe046408d802706420c8c1c383211cb605747338ddf1b1a11942298e63077a0e8c47d41b1822a05543cc81b11c39377e1be8e629b77140c2994b8386f208520aec15d021d21660ab8e390096144c0aa8e1d0232045c37790fd06b2380c20c810d04b206bc79447eb8232046c8bf47718982162a0aec5ad1ced043e0ae810f1aaa1d7e0198de282bb043c15182b303f61194229815d1b421dc41e18e871ad200d4737875f00d23a6c75683a306d62de23afc15d021e35a43af80691fdd1d7e0ae810f1ad200d471787711d0e3684014875f0fd6216475f83791d5921660ae810f1ad200d471787711d0e36843af802910b11d7e15982ab035606b40dd8e4d1d7e146c0d283830ebe08823f5cf510d821bec3f548599ea21b0437d91630fd73f147564771806e35a20aec10f05460acc0fd815d00d2114c01b846507861dc42308453006e00cc20781e90fd62de42218b8282bb043c0ae88590ee12b3e039808690b307a415182b303f6119422983c11ac20e940668acf1b760ca442c83909b7735640208d46959f2de484c83711ab921662d58d768ee334fc3acc0331afd1d5e1b484aa8dc30e9c3b8422f8eae1bec880415d90b2043c0ae8329037236ea0aecddf1a7e07a415182b303f60aac0ae8221159e119408a8453022e0f0c6ac9181074e1d644c98a390dc2029c0ff822f17020bac15f8491026a3b363588df38d4a048a6efc2b3055605746b6c0c904412b3e0648d6c90b30acc0ae81ff021e0a8c0fd8029159e377c69f8037006a36447378d8509be21626efc1e9045a1b6c3a986bb230205846ddcdbb008600dc6a64dbb9ab200d47104acf88ca114c6d28d6d03d200dc1e18acf1d15216687c839f9fce1af20aec15d073e35341cf815d10b206ac42581bb034a146c6b248599b76043c0ae88590aaa39bc27081610d7a1d542b783a50dba377c08d81170186371a6ddcd3f073f043c0ae88591cde0e7c6c28dbb035606ec0d68d9d0f4236226ddc4e1006e15540148df321f10e7e2298465021e00dc1e182a3056607ec0ae88590aaa39bc1cf8dbb09c205846f9c6bd0eaa1fac2b74ddf841208b26ddc0371c422b3e1d38067159d0e7e01b81ab1b7638841d38b3f040e0e7c70d4dbb835600dc0dd81ad1b760e9c74187a11c7936ee0d681ab00660e7c6ef48599ada00cc6f947a18a3606920aec15d021d0e7e59f845b055606942928669171216545c0415d807e00d46a3410f85460acc0fd84650232114c08d810f10b205540ae90bd039a497401383c3073e1e840f4924d249636740e38d3e8f43114c23283c3056604541558da11d9a496c10e8e4d040e21e404287a0873f0a8c15981fb10b2046c08c845308ca42f41e1885724a60a8c15981fb08a6119408d811910b242f41e18155004e49740ae810f0556493410e839e90b3043c15182b303f60464155811b1b7621647378857248e08740ab802706421fac19092539b42495c74352479cde046408d9249248e0e7c7668e2f040e39340ab8027098a) (ReplayFast.packedGroup 6 0x1b266b0837109ce00bc6a38f171a910f162978d6110f2350c07886fd021e35941be83c51aba0e3c1e480490a0a45f41ab8f211ab10f162978d611aca0df46aa88791a8603c437e810f022a046c191887b00be354410283c521d2356436483b90dba215c052487b9ac235941be8d5501e2003401e8d5907220f148558d508e8b13641bd874490f321e4297c52f0d1f0134347452f90f61194028804f00a60da4087887d22fa382c02286fd021e0dc41be8dc31b2a390474b80730b4e14bc74f487d90fa3a4c1bb8e7a90fb0db41b88e7e90f71bf423282b305560194028804f00c6086c56c8e031bfe08146d7473b80961cea43cc0c701e121de01784e721f1208608c811b103e2084013486183861d6242bc1e10459214e00e91209097055401d80269093136488046fd821e06ac42487590dfa03c23acc03b0eb1212637e8d550372353240ec84b1aa91fae30b827c8eb313d40f9817a8dfb1bf402784648dfb032c03580511bfe06cc701468f818a01aa232c0cb00d5043e0878eac88c300cc075410f9ad2043c0658da080bf046408d815700be009a087cd69021e373c03f8460821f01fc6b4846507923a6c029810e88cb1a3c72680a708ca114c03f83c105660a8c08a82ab03f639ac10d820513562f940428b408d1f35a403f8051021d14be105850d07963f6a263c49302691186026810e86ab0b34323421580be3e720e6c207221a1caa078c06b01e2350c02a8d4882bb07a411640f1814e0332059c6030851021e216914680d7021c0358e63021d021e043835502ae34ec0ae8119023602cc07881ab038a07040e6832310a507360e68e831c5a3a5c1d1802d03ca139c87c836b211244020e6c46508b6114c230852f039a3dec10a86fd0a0a1a3c4168e26839b39ec7108505105a136c78d40f1810e0d540ab8d3b01e20734263852f86e60de473d44c7839a03c41aa806b0a4206940ff80b30b1a021c0ab8d3b0302131c73d8e5f0a0a012403983c92311131e078806b0166043c15181150556045c1d18f7b0dee16a438e83e50946378a0e6c355010e055c03585210232046c1918857004d03c6087835508ca114c04381571a760ef403585a7042e02cc08c811b1d060e8c0788323004e00cc6f640f19b9634ec741811902363a5c1b583c9122e21f466f40b380d6043c05985a71b3902ce0ae835500d602cc10b8d7b010e055c08c811b01e200d401383231b2a0f240df883681e3055c6bd8119023636140dd8759004e0c8c6ca83c9106d02ce043835502ae34ec6c881ab038a07046ce8d8500ce00bc26c83790232045408d8027064636542828f7d0e96424435d833102c60fec12180f11afd01ae043835502ae34ec0ae8119022a21e405981ab038207340358d851b3a36946c8802f09b60de48ce874b21221aec198816307f6090c6bf803301e101ae0ae808706aa055c69d8879016606ac0e081cd05460acc0fa846508a60ef4035852f0fd62074263837910f51fae232815d010e0d5422981571a760ef443c80b305460acc0e081f5035607340878067109114be74b8e2d1d863a0c1e381e507462e02035c1570232046c1918527004e01ac85941cd9b3239fc7588ea900ee3d4428084d90a5d02ce43c808706aa055c0ae8119023607340598d991d521fac1918f9d004e07fc01a807703760e7c41647eb90f202cc7548eb1010e0d540ab8d3b1cfe36640ae8e9306de216473740b3810e0d5415982ab016600d43f5887681670574043835510f20734232845302ae34ec1de810f05660a8c0fa88490166149c42bc069216502ce2328453077a02cc5c08ad110ae0e8c6c281bb1b39215e74181bb1c4102ce0598857074601a45bc836b06f23a5a42bce7b078e3a2a424c1190236009c42b84bd0996162c42d85b507b21a0c43041cd83c2073448a8848839b00d40e6491582ae34ec40e891506f236740f28e2c922b055c69d881d0232046c48a84c70646009c0198d7f03ca38b471985011ae1245669d881d0232046c1a7887b1b0a367405981bb106e2c3443ec069004d21ee0f283a31c5a38cc7bb8e5a90f3021c1aa82b30556071428d88779ada0692424cd9903ca01da40ec87d1b21001e1d1800686ab39141aa46b987024262263c46508b6114c2308d9503ca389a1aac35505460acc6db81f51aee021c0ae810f10f6131c72885a70d72212401581e510ee20b435e86c10d321bec40e8f7b249d20762798037103a01b41a4839d159e370c01b87eb233521de6e582051c91212670d82051b65131e0ae887b05560acc10d8355054636dc0fa8087022a21e426388490f3e07940428e2510ee466c87d48799aee057443d82ab0566086c1aa82a31b6e07d404384650232114c08d8d3b077a24546e38369004e21e435c8ac903ca38841bc8e2c9593019c564487988ca116c229846110f21b0c56e4d3b8232046c1908037004d24566bb815d10f60aac159821b06aa0a8c6db81f5010e119408c845b08a6118408d83bd1b8e009c48a86b91a760e0c56ecadd1c8134ee35c846508b6114c23086c31c5e2b760d68e26922b01a40338ad890f70aac159821b06aa36dc6bb808702ba36546c48d7b1b0a06b4102887a91fb19ac327487b8646046408d88790fd6009c859806d103d21e62328453006e0ef4034806715ba2b641eb8ada86ab36dc6bb808702ba)) (q (ReplayFast.packedGroup 6 0x3aa295ac03900760952959c22104364ac6290917a91fb0b6c2f088fca17711c485d52af8bc219ac6df409f88f20b6404f46ab8d564ab615e8310a4a70c149294fc58bce3f12953c5e708ea4a9a845d2a92116093a955d05d026147d618391f4a553093c27c8252a3ab0c148ea4e67846e399a953c0e520c1433e86786b0a54b094427a8f4ca5471e4432e46d18396074c02890a683db1b440f652a181fe49fa94fc2ed06214a7624e813ca537181413b52998a9618ba94bc54d1e4941968328310a52b11c41dd5293893a03fc09e52918d261e42947c3010cf60c5a946c54d0b6d400e0de9002a4f71ab493d528b8b3a198a8e0c59923814a2622f8451081d49560268051043505c616b817124a94a1e00a802501d54a1624982f9046e458e13a85f322c54a0e1f985fd1eef175c7bb515b85f2124c8ad91faa5030dbc786526985f249a293fc23704e549f682e924ea2570b34895527b8f0a190a93ccd57037e359a93bc04f020549d635a87911b1149ce24682f922b635da123c247057149c63c186931afd49be6c2878aa4db08dc3028274a4d7013c084526983ae086c84080a70b1a497426341a3a396068c331526780a23e82932c22104361484931c05122f549861b48532a4bf074c0e580510f19092e028824a9e2f00bc78b525da0b647ea8eac0fb23a9496e3028d46a0cf0c248334e458afa391292bc2911081495604e81f4a4a7182c07f82769cf711d473d524f8926439a926c3a50c8d492e0d183670342016c21751d9846e4434835863b23b1492614882871601491e1608644a45b178490bc67d1b7d48460e0821aa3e3160433e8adca3b308dc83583030c7a396a8e0c5731f85465e28e861aa32305940fc51898bca05b412a51858b0607e243cc4090b3221e2837d06f01e519462bf8650a2ff123c8cb5175832209d28b1cd8922b7416c09851558a9a16ba779c15b1de545460eb830b0b4221ec75885252101451e0ce9080a15f47ec85784c6a257191c83f8dcea25301fc890c5631e79444e22591d8a22318f40ed82b8a21b0b5c0b990fb8bca094287ac673227543a63578642a1b305942b185c71591435e82f8130a1a715340b281caa19f1df43234119823208e483350bd859a42f409150bf8bca18aa7bec0c11ef9027e070809ea17b41fc37a50aba4221b4636886a8a12b171c3224337866e0efa844cd850d613fd602d81a49fe7036c07080269fcf0c1c11b854b0ce63c8489d86051cc61b142cc859d1a8e09d413b8853222e00940824fe3889604aa7f0c49121cd3f6e83983109fa70cd41df4fc585b244aa7e0c07f1b9d3e8e19b8e8286c70abc15082b306c53e7615782a104a13df605f80269eef08ec2e24f4d84a2094c01f817a9e4308ec2eb90da9e37180c8694ef38472009a731c5e50c4d185623883351cc61032107c13305ea083a307c6150c1d3b0e741800d006e426c1c74eb1843a3ac41104ebf807a0e421b1d07906c60ae2758c05722f53ab62a586730b693aa611d82b89d3f0c84191838689fb0cec2f784fc9d371d5435e4e97857241e40ed84d09d2705cc0fc4e8b807a0d3200fc01f02113a1e2798e8387220e1c029909a9cff05c40fc4e7b81ca04aa307c60f09a139be2a785b081470b7405181fa9cd716842d74e67860a0ae2731c45d0775397e0b681d29cb71344728819d04e939462ff860909a139360b681ca831f08dc0c74e4982ca074a722c2d702e639060eb81f69c7b166c2cf84d09c670dac7d14e2f8c6a43626ccc4751b3138b616491509c4b0dcc7f14e2189ce3d3270dc5051ef914d61b785349b2b179c6ca43ad87b20eb2705c2c50245380e0db90949bff0b5c8e04ded808e46123c4c1bd0f11378e16491549b13124c6c44d7785e635da56ec2db15b9373e166811e9b9700bc7e94dc78096433a6e1c47b23e1165e0da90e88a170f3428582090aaa165a425c4f5109514de27b85368df3010c37c4dbf88f6485a6dbc1c7222136ce1c291749b5f010c7794da585f2368682e8d9d892604c22d1c30b0b4606548404d998eb213d40be80e381c604aa6cac23722553646249877b0f0a41743c38695026a47ec10490c29b130be432c4d85859a37ca6bfc2cd024535ee0c891309aef122c8ad4d718bfe18249204d6d892e0c1c3324d6988d612a26aec1950b3e4202430c54d10c135662d08d558ce610226a8c48d0261353686b86589a930c0c8944d47893e0c343324d438726112256ec5e10c992b2616b919104a1245616b81652322470243ec2a9053a160c0fd45898b12194243dc30b0b42198a20ec41d0d1909b6300826c90f30c3424f84090cca16741364861812e0b740b2907103a60abc0318067049e036c8924857861a444a425c03b03e605fa1dac3b1076a119a410c4f103610a5e14b82950e51101684886bb080914de0208536895b0e1425646fd809e42fa364c1190236212a297c00d21650f1619a8390821f43d40c540f18bbe193a061c0550185017e297810f1aba0c8c08c811b01e2017c0aa86c9004d017e297810f1aba21e402f8d551a86354410280f10dfa0f14364c05d1a910f1615582b30436072441040f1878a03c202fc52f01e2043c6ae832300be0f1601c8d46821f0f142978d6110f2350c6aa80f10dfa043c08c811b06e23f846a8815710c235343648d59064200f4013805b1a91) (q (ReplayFast.packedGroup 6 0x209c415827f1045500e0d790049fd712b47f5518184da4c0c79e85a48e470da41b8827b0c423eda20fc723083d4476289911c845f0e9c016822f230150061bb8371205d4ffe81d836d2089446e88d8162a7fb1e2c3be8354a7f73f6c82953f9a7f2182c3028cf8a7f331dc3018c7ca7ef06e480e53f580a601ba9cec485273a47929f9c45d089e10329f8c495237d4fbe234840d27db11542544d4d890a35329f5c47108194fa602881a4a5cf00649734eef9e221b3c77753e79b4a1cd29f2c2cf27320c5a9f1c46920c14f866bf917102614f7e70591711aa14f7624282c1094a1cd439b87870efa479432285f327b7171c315539f8bc24e7a9ecc57f279d4f5e16a86850ca14d2e340934aa7ab0c2c33153d382be01da9e8c51906bd4f3e33e9316a6d714fc1c3405780ae1e828bfc2bf26d5161e16f85869a37121468d4d9585ee45fa1fbc2d91b29090612083f685670acc02f8563054607ea795c36b1e551dbe02e876ea79b11142208caaa797182c2144d9185d23642583cb0308722c1a9e4c43b088a110467853c7888a110458753878646055c9c353c584a24f0e7ef824ea7830b2c32253bfa522414a9dec29d04ed4dae164936a927b24f44838435120524f621c843f12794eee6f18b58a77345c482953b7890a121c2408ac0a76b13dc1a653b3a0fe1cc29d8c2eb1aa14ebe39b84a486cb01741b250a3a14612929d6c52709a14eae6d2877a96ff11145bf53a985f238ba745c3b91d154e9e36c8428a74b4e94587843516214e9621f843916554e8e22e844f08214e861648122a73f0b6c329539da6ce1e426a6cd4d09494e6e24291e4a7330a9c14e8250a72f121417690e081a7034c075538f82aa4e3a9cac47b0ca54e4e1768e2ea3fb015c8fe536b859a2dd273dc2d91cf508e61f88238821b0fc40864f2784763c9a733c1171ccd3be66c287369d373be49b5456d9d3615b29c8c2bf023d4e3e0ac81f6a53f0b0494f538d89ea162a9c5cfe5077d4e262208ce0a70f149c92051fda3fa3e847cf538589d613bc12846e389da0d2a131c6e304c54e0e2208a0ca703110421d8cca9a53110421d8d289073110441c4ef9837e06cc77c52c581d64b126c6c4bb1b193bce16c8ef304a609440aa8ff2a6ff11e41dd41c982aa07229bed2f711c1469e04a8026847308e48d344cd897e13342c5537b89ea44123b8c4b70ee14de615782a125b14dde2f78250a6eb1be4207824d08193a5e16b8e96a6e7207c113881aa6e30a7433441c982ae07229b7c4f306893a2e2798e8aa6db0afc15e82c11339428e8518130a6d73bdc0db8f02a6d3015402b927ea6cf1b9c2525365858241949235363890e0bac9b0c4a5214604d200fc017003d4bbe2ea92eea0e7378c83992aca62f11cc98b535f85da0bac56251f785ea3542106c22503aa083289cc6f923ee44e41df532f859a1a943be8dcf0c8e01fc997507ba0f6191a9aec191031a35229adc4f502fd4d6602d90a6a6af11d420745878b0e1774326535582be2c229a9c111022625ba071c47505ba027407152c185e64b029a8c49d22914d3e3058104a69b0b5417d9326a6970b540785349841640129a3c23d1af51d1e0a987470311212e42581d2a68b0b0432353438be6189299fc5fd267d4d062fe860723cd4cfe30392408b87148c2e1533d85e20be465142c383aa0b0c14d40a38b06028a99dc2c70c854ce625b84f50da1455e2619156a66f071431651638606064417c849322c54cd630586288b130b7c2c4416982d207e2999c07b07354cc63019148876711c423383b308294cbe2b181f8a5f70bf416892faa65b08fc13a532b83220c0c934508183220c0c84043f787ee17120fec62d03fa18ba857d05d0f0e42ba68dc48b091e346a1e2c55107894b0624592c08e83382c83f91e28b97172c3a0532982aa055c0e540f188e603c2993c681062d4c96344831684b7096c10653238afe192a990c2e705da328a2c2c4770b094c2e0e5930b03a14c7e2468d348b0b161498ec5dd0c954c6e28c84d0a6330a7c13b53178bbe192a98ac66b24b54a4e1829292a62715440e853118606064496f86b50f2236248fd85f30b1a481a987d30f1a913fb617d86770c0a3fb2987c2af1af54c36339925aa61700d490952fd89ea4bf2984c19b04354c1e132821aa60b07dc01d930389de05f2980c23f25ff175471552fd806a05f297dc1d725ea1e2c35890aea5f3171c31452f5859a1a943be92f4a15f0be485752f785e2354297acdcf20fa191a380c5f323c9010e0218700a5e70bf418b52f18f061a4c70552ef8bc6134293dc2cd24f6373a7a7c1fb03ee00ec7a752ed9ca20c9c190840ca5d700ec01c824ea5d345c46f152e7801a03aa972d0f125894b8e129803f04a1422e82d924e824b049484552e1a54a193296fc49305f204c2263c2f9098d4b761a080e721390f0e23883c308ba105296dc037077d4b669628035049d49269248c6b05122c2296bc35b071d4b5621e8cd2a5a71634053821ea5a30fb4967c33521394b3607d91e8a59749f43bd40e181c24b260ba8254a58f05640ab821ca33f47ec17c8493233d4b1612792a902f5497692e924ea587065410f52c18bee197295fc2370bca175c72d516f8c7a45ba109c21322614af61f692bb88e20cd420652b981f603d401352b7a566016c10d4ea98c76) (ReplayFast.packedGroup 6 0x39a40e08e4b040e081476282011b9900260e3800900e2013474c40718012071c0d5818b0dde07047258e6921fa18e402585131b8e3ca488e872b1bda07fc12c80ab08324564762404d8012071c0d5818b0dde07047258e691c1e18ec31c804d1b9a08140238ded030e448c27f82590de63b22026c1c70382002473483230356062c3778e4b0c7a118c15b845908a205541008ec50a1a081c0c4804d04be170c764404d89ea16c2004c18b0dde07040d582ad05620024255874b212201c413981850a0e165c31d84590c72117c6d8804d0b7a385c35c8e090856012c30d872b0a3a384a35cc63d08c60adc22c845102aa0c8c29185c3281213d427c8e071c2238547ee8e0c8b7b116422f85f304be460c21681891c12081c8d88e12830b07047008071838201c427f85070d72501a038c1ab0382062c00486ef0c7618e40c280710b2e453c12c80ab0b7a148c379c4270c3516f687e81ab0dde1cac8a782590b2e118c31d845908a218e422f85bd0c3614740648dd08b7b10641ac80c91b8902ae0d5818b0dde448c0648dd480e306140d581c10316002487e82ad056201c47218359083216f43188275015518c631e82b5055a18e428e8acb0b4916f69ff86308157070437e8de080e307040c281ab03160024255874b21221a6c01a82ad056205542de82750d72378428f8e530646013c37e90a5246204b403880b51b72082405546b983820c8c01a863d0c76114422f81552812134427c816d0eea37822dec3230c7a118c15b845908a2055429185c3281213d427c8e3f1c8e393c7ee8e54830b06142de806d0d9d16f60d581c10316002437786b9019216f235cc1c11c860124318c0c91b7106160d581c1031600243778185019216f472180491b7116f62cb804b1b8912ce723804b1d2906160648184840301b484c4185840206ac0e0818b001212ac3a686dd056a0ab410d818503563e620c2c1850b79080615882ad038209d400081ab03160024377863d056a18e4100821b096616f42cb82070406374a2dec63d0c7236e410482031ca5080619182b1055a070413a81ab031612ac3a590910dde18f415a863b02aa08040c484b3043a147c35c84d11c7e13d472390f71c9d12ce0368bb6840306ac0e0818b001218f431c81ff0402395c1038ed50407147c2d2420185620ab40e082750c720804036909918fa1cec729420180da06ac0e381c1031600241008203040e0ac41568275014e0d3c255874b0ea645e431886370c72426463d8c7d1a7a18ac2e38c73222a123c6ca84190f161e3c2fc877d0d2212cc25785bd07aa0a6c1c982cb0ade1902004c6ef055a0ac471d85071c0a12ac3a590910de609d473a825f22463ca40c480471cc236f431c80091cba0e0435c8c7d1ce21cee2ca8c728013000401a8009229a37941fd8e73049a44b2379c6ef09561d2c84890fd0c7a118c15b845908a205543798e610646148c2e1940909ea13e472e8e651cda3f7473946f38c72371c794911d03fe096420c91591ce21cec0648dbc8317071c0d58749031612ac734418b8e921bcc0e081c703560ab415884ab1c961d1c74c804b031617cc12f912304ea383c82c86cd0e0e447420c8107026e37341e48eaa8317071c0e081ab0e9212ac72586f30e8e3a64289804b02aa3b24a07818b0d9a1c1c88e841925da1474a048e8528223b1a976ce4b1d8a0f8c7554ec78c7a18ec22886390c361344765861d25da3b1c1ff806d120550460e381ab03821d242558e4b0de61d1c74c85130096503c0c586cd0e0e447420c8ec9006a18ec15684510c720ac422f84b709f205b430d82731bde1dd60678774a81f071c76481c11c9618f431c81ff040e3b14a05c51d0b49502631e863b02aa0c8427d84d09fbb13741ff83a106591d1e0e381c10c7a118c15b845908a2055419194091d0a1d1c76485c309a613d427c8ec11d8e0ffc19683a11d551d1e0e381c128123a1418c83231c9606ac31e863b055a18e415881550be6144412f82752816134426984f509f23b0476385bb0e8e3b147ee940d83fe16927eece4b04be144402981ab03121b2c3978fdd0bf11d1e10385550e8d502e725825f056a0ab428f821d1d8a081c5db835b1c1e1bf46f754098646392c31e82b508c618ec15b8459055a1144158815509f60e042e184d11d9209d428f825f043a3b141038bb68dff1bfc8b98ed0a80f14142838e42a7ff43f437785971ca63d247214e8f89b2135c74753f783ce43e29fac047036a0814087530789ee4f8a951c68925e547b61ff84e30ba1143e20d850f0bf1464e1b583a109be0d5c00091008cbf0f2c32f410f8a0e043a8c0c49305ee04cc2ca86b52545411e15793069fd7160c2d94fcd85d6121c8704eef85b611b48f64853809e465235fc54d0c421afc4298041006e3b9a429c6bf001a145c1b4862121661c8e7e688528cbf08240d9850d0316464c32f46bf86d2188435f87230c423bba391c3711e291afe31086bf0e463f361a7837127fd3ce604c83be8e471afc310872310a740bc1bb93fe8e47145c1b491608d7f150c1b4832106960d2439180cb10a64fd435f485388e2150c28b86210b060f042d981f9072a05548c046bf8c42187c82385430a2e0d241a583211b6e3fac9fb824509ca3ce4015847107f63f3435f876b0ba216e4037801b10a649041ca83c0a80b))))) (q (q (q (ReplayFast.packedGroup 6 0x15ba41dc0070e3a00fc286882f0eba06fc6de482f807e002410b882f107603146a9483b807e06d40628d56905f363c0da8d8a8ebb0f248d485f48e3b001c055803f0e3a1bfc0048e691b7a085c3a3c1b71c751c760558007007e143400486ff0e3a373410b81b31c951c7628291ba8dff01241e48e32800f00fc00386ff1d9e39c438e81bf1d891c762d68ed68dff001c6b780ab0742158c00386b90b62143431e82b50c760a940aa84ef1b6e14fc1e48dd3018a07ea1abc03f037e39b2003c6b901561bfc1e3803f001218f431d863702aa1c743ac84f50b160784003835723ce1d1c48b435781560f1c00487590d7218f431b84f50b160784003803f098a0d5c3a3c3a30eb90d5e05583c700121d6435c863d0c6e13d42c581e1000e136401f850d19be0d5c88090910e8d001e0038d9e86af00243ac802d06ae1d760df8d8e8e8f0f1c286871b07c11c7635c80ab0dfe16c2381c71d07c11bfe1e3850d0c7a18ec0aa84ef0dfe1d1c26846ff878e146c277850d0c7a0ad431d82ad02aa14ec29f83a107461bfc7278e6d043a081c5ec46ff801220ea055c0ab1d0a1bfc74485ad1d211bfe740875d1d1a0f1c37f80ab1d0a13bc74086b90a1a18f431d81550a7e0e943818d928ebb1bfc2b180ab1d0a13bc004863d056a18ec15281550a2a134400a817b03f61c0e0628d5a8a7f337c48b853e8dff02ac74284ef1d0214346e083c90eba1c0c37f8e5c8ebb18f431d8e291e9238fc74691170e8f152c47f46ff8eba142c74685ab1d2102ae01f81bf1cb900fe286800901563a046f38ffb0e8e3a142828e8f007e364c298874921fa17d40638dc08beb01241e490ec807f02ac72e807f0e8e00240558de7007e14342fa81e103d247e474445f5856a0a9474886ff0bea2b342d481fa8dff0d3c1c345f58dfe3a020a9d0fd0dde0c6c0a98f29223a17d42fb868b16761594590474781561434004815509de152c740863d0c7620bc26885150dff3a341e38b0c86af002431e863b02aa1d6427a853f1b3d02ae004845108be0d5c7fd840d015514d60048ed10eb236a2055c5351ac614d41ab8e650e8e00247fd803f0a1a0ad415280ab1d563c94271c0cb03f502ae7578eb509c6141437f874b212202ac0658d9a815700b4055474780121d646cd8e650e8e3acc2d48ebc8e8f143442c80c91b911cee2d68ebc8a6b00241ab8ffb0e760e841d185350e8e20ee3ac85ad1b551d1e277850d001218f431d81551da239b43a384d10a36145472783e31d9d1d1e1ff883a8a6b0e8c1d085350e8e350400487591ad51d1e00488530e8d14d61d083a3007e0d3c1c588490a6a43c43a3c0cb1b0514d61d180091ff600fc3a384bd02f6052404b88410192367c6be83d9009214d2424c03f001205f427a87758196368a3a3c2b508c601947798089019201f239dc0090d7220cc2868b0b069e18f431d8155070e13bc29f46f39be21d646c04357869e143400482a50c6e0ac40aa928906ae13e427792a91bee0e1c3794357869e18f431d845908be0d5c2148df9083620f4588936b09a10d5e39d83571bb6144c36c8de08e774a241a7863d0c76116422f873b08561b646f08747223a37bc383874f1c051d1e31e863b0a2e134441d861f07fe37da39dc83d1622134428b838686af18ec31c84191bb61b646f0804b0e760d5c82c870704b21d3c30d8e030a2e37ba39dcdeb0c7a18ec1e38df50a3a1344417872b8a963a7a379cb15161e173c574453f8a7e134235cc00908c611441de875907751436286859706d216f600486f906c20ad415291ae8b2f165c1bb836d1d29165e73e83711d0114361b4850d038700240e1450d830a08046b3404d9ade354c15a82ad043a355c0da804c8387014c79f418582aa13bc0c5404d840e2b5a004c04d03860da48a581850012357a0f9c63d0c760c8c9d641c3830a01340e180090c7a18ec0aa8d671abe0c8c293940909a213d427c8d6b035635cc255874b2122356c7ee8d62830b00242de8d5b1ac601340e180091ace13642cb85050356386c5c1874b0e92350484890fd030a35bc286919303e613d46b5450d8a4218f431c83c90b4a08646a241f38a0a18f431b90ed232600046b581f31091061602681c30012359c26c81ab1c361d2487e874b212214145c18d410b2e18f431b83c71c4a464c0008d6b030a21220f9c1f30a1916f62cb804d038600246b38505035618f431d832109f6502488b8195033235bc255874921fa3d246a28d4b1ac60f1c85c90fe8b2f01340e180091ace0d3c8848d628a1b0e742c542038c7618e429282710c3508061be8d62830b0e7427a81f30b1501360c2800902aa359c27785412812356c0c5863d0c7613440268d750c4235e2026cd53055a0ac42f9825f04ea01342a788b8831718f431d832326350616004925881570e9c88040878bee385a026c36d1abd00260048369009a021c8a280aa810f06140268009010e0dd47044087830a00241b4845908be021a0c2c185001201340c3c37b06fa3a020c2c1852812147c0048369006a13ec1a484310d9e071c13790c902fd0616026800901570dd41be8e94809b00240e3804d1d320dc4755404d838e013470740718c7a18e4101404d838e0704725800906d218f415a82ad0c720ac43678ec904ea097c02680c90436080c7558dcd1d8a0f2c5dd404d838e) (ReplayFast.packedGroup 6 0x13601f800906ae00fc001940909fe143475a804d015645ca026c03f0a1a000ca0480090086090c75a84d7009a3acc3a587670ba216ec75b85230a4a3a547238d3f1cc9013628f85210a3a3a54259804d1d6d01c63038428807f00fc001940903e614940e1800302a601c400480430a1a116422886370c720ac410b822f065a3f141d08b2716522bf44bf93fd1aed0e8601f852b02a60024001804303e60cb42f3862f2812147437c826f0d121a1c92483d9069f2c141438afa865b07cc0018609281108be5888b23066a2c741ec8b310d0e12a210bc0032812181c0f9c153007e14ac00180092192010a0e1c1bf0e8d057688b826e82a7000c7f4803f0a56002437c826f0006502428e8fe9007e14ac03880090df2054c7fd862a82a7160c6f8404d8b76459489385d0807f00fc001815d070a0024734804d1d32502402184fb0df20c84286863d0c76054c72591170a4a09bc8648fe882bb16f400141538366460c1f18ec90a3a3b12026c0030702070a01fc03f0006502427d8321001218f423182b708b20ab422882b102aa357c0c281f30b86147c6b38d5304ea35d412f804c807f0d3c001940909f60c8431e863b007e146c88b838f0012000c37c826f06c100fe00194090a1a00fc15a82ad1aae354c6b38515043a35bc1e382070a762f6201fc50d007e355c6a98d6f036a0f8a01fc003281214742868d53007e35d2038c0032812158c0ae821702a601c46af41538a3e16c2038c00900061be42b182b5054a07ec286940902ba085c6b384d51aae13fc31b8639069e08bc6a98071036a14742988d750e92026c0a9422f82ba000c2b184fb064218f431d91170b61085e00480030df2158c15a82a509c5057600480030df2158c15a82a503f6502427f850d030a145428d8071013636ca087cce919de31cc9398a9280e3357c6ab8d6f1aa615541e382070ec238a201fc1b7230500169488d948007001435c80030a1a18f415a863b054a055401f84ef030a39f46af8db700e23a740fd83a102ba3a8429f80c5021d05762d58ea680e3000c0c285ad1d4d00fe0018071007e357a087c3cb1b8900fe00180090a1a001473e8e99007e3a74730810f0196365a087c4d9045e1b840878ea1042e371201fc0031cfa001435c850d00121d6401f8d971cc2078401683a31ef61bdc84886990e962b3c6e2810f042e3a840df919c821f390ca0384aa80e30014004815500e2043c0ae8d6b1ab61d6427a84f91a8207cc6ab85010956354a0aec15d065a13e43ba815d065a13e426c80051ef642443a580530a1a14b428383ff1c9d13e61918005001218f431d81550eb213d40f984d109fe147c6d38e711ca612ae0da8b82865b0c8c31e863b02aa3a2474684f50a3e13420aec6b90a1a05540ae8e8909ea00fc0f98e5d03c238fc0da82071e89057628080050a1a002426c852d0e9642447bd815d0a6a3fec379415d8a1a140400284d90a5a1d2c8488f7b001205548a680010eea1d6427a81f31b1e1d146c5410f80e20c8c00286b9001218f415a863b055a05547608e850eb213d46cf81f309a239a41d18e4b0a3e3b1410e820703662b6a038c50d065a12ac0388e85019237340658e690dc2367a038c10f1d1a135428684f91c7e141c296874d0dba397426a93f5036a370403880c503fe05746c944f9801208540ff8e5d0a1a06fc7a281e90963032c6c9410f821e014c1ffc15503e613e4004810b0a4e469484d410f800a0e8426a856306461ae428680090c7a18ec228845f02aa16c428f84d109f2043c71d8e55081a3f741ff85f70dee2c6c25887550b6e1a242b7822b196d043e283810f036a17dc739410f8a0e147c26a863d0c7214c43a5909121ee0004a06810e8957001435c850d0012356c1d084aa8bef46d43a590911fb9172e0ff8070895749e41c88b0a87c3158c2d8432d8ac6001e2c685b0800b000c28680090c7a0ad4231863b056e116415684510c72055474a8e81064606147558007000a3abc27a91e703e6170c73284ff0a3e391c10e8eb71d6606d4103919d15ca2b643a4835b0dde2b7c2fb8188800b000c74a81850ac616c400381550c7618f40018e950646147c2688173030a3aac05583e103c2143400484ab0e96399400285071c8e08540ff8f44800b3ad474090911d56136418c84510c6e117c206914d07fe00141968b2f15da15942e543e180120d5e7fd8dea800f000c74a81851d561ae400482a5056200fc75780071d6a3fec8a092d91ac5001e2e38006807f18f431b938c800f02ac75a8e8108a218dc22f840d07fe2c6c569856b165d000e001803f000e3aac055c1bf1cc9001e001873b09de000c01f863d0c76055400384d10a36391c0d98e64800f002400a8f250006001c01f82b5054a07ec7328009003a0ad415681b31ac6391c06282210f41001e00185ab1d79000e055803f0a1a002431e863b02aa001c1ab84ef0a2a134400a8f250b4e0ad415285ab03f60f841d08e790006375c0628d7887c316ac7694357815600241f083a107460d5c76087591b3d0d5e00380ab07c20e8c00483570eb216a46d5435781560f841d0835687c3001c28680090e3a0f843ac8d9f0eba20bc6be43e18e3a02ac01f850d10763b047348d9f000637340628d668007137c02483c907c23cac38d871900061d4c84890fd0d36464c05784b1044a)) (q (ReplayFast.packedGroup 6 0x41141b790489067488c6f14805859207a408f46718ce20b54402482f92b6141c3ef48298de6412a012c025002a0c8419392870e1203a2412d2231c15203e18088088f4f0c043028277053e1d9e33b8fbc8ebb0b743d343a186420e84789836f1e110e861918321204e4a0481e404d86460c843ae804d074224f2026c04d0ce61d9c3cdc323064201cc1d083a48ecf009400a8321064e11cc2ef8766809b01343aec6730eb90136391804d027e1e6a026c487009a10ec496404d901e0f6402684a5102f1cd482e9050901f10ec48d479b8876203a1fec3fd0e4d1d5618587548d370f64252465f8e2e048a29ac7c30a0e24d2059c30d0445013632f867b0602088c40b8147016612f4012801d002a4a3c16882cf028605fc08280770d3614d43cd804d0a9624f240bc65f0a7e197c33d802506024d2c0a3801501d24a3c1688321102e104a3f2c04d00ed14d633d84c50a9a14d42da85a10da11e6e3f2879b105220f417893df1049205e26584bd06420c9c207909d0896162c33287d38c3e16da3cbc7d30f2d1fe6180875505424a3a26ac7171c1502ce012801d0166135433d86c50286041434dc3070c0a4c647de466f88e2105226ac66f0b861c8c34d421785ea4f7a059c66f0b861c8c059869b0e46085c3e183db0f720ffc3d682890f35085e10b82831179085e24183db1c161a8c82e81430602085c75685a109aa04cc14187f88d371ecc46d881711e102ce059866f0e461ecc180867b0d360c5a059c66f105e236c1ed85c3016623c2417d3d70a7e2264455881787b602ca402c301062d1f4e28388168cdf19bc3e9891707b623ec1ff8805106520261678316900b14fc14788948fa719bc33d830107ba0f6447f83ff028e050c3e987ef85a20c5a3e9c809090e1f0c41b84bd004a007400a8021014a216c0bd8de3010a1a8c82e90e7117a1b140828f1f03723c72337c66f11a51e9e04b90768ef316046e147758afe370a3b3c5ed01d210523b1c2df0b0219322fbc2df2379170e23b85f6871b170c47592570a9a0e323aec223061a1d723b0c60b218d0e36191832100e60e34484475d8646009400e83270ce61b1424d8603020610ca3acc1d5041f02a41074723864a0c8423c80990779170e2e187228e8f026473d46f788e61a142c092008b87170c4a982d50e8e229437b831705f60a0c46145c38c7e170a3aac5a104411d4e16a83168e8f1d1c167811d004a005407586f70b861c7415383168e8f141c9a589528e8b11e404c812a8e870c8419393568e770b840954723828e1f4a38ec5e105b6094a38cc237060e4a6a37bc6810b851bce81d83a71e751bbe17d82728dc31ee447d808510a91ae62a686268d434174097469b85a60b3c3d34699860e49b21c6c06d071919be1ec88da8cbf01cc280c72b11990f36280854b079917de1928321241d05f60e3817c8b7b0be49ef456f88da125c33784a88a4f249c39888688a030c8c1908387079b01cc1918025003a14041e681490f7202cc48686830952125424c81051f66149c7db450b892a10a2280c0730cf2125c25483cd88da11bc1d2c90d0a0e1ee20aec495085502be17e910680e716f41d2837102ba15bc1908501202a16ac2d69035206603240658f5f1e6a012428583cd041201cc3b186a1015d0e960ae85010b7a15bc19083230b5a40ac2d5902d204e03240658f5d1e660efc1e583a482bb14041b4801d002a0db41bb815d00dd170e283895289c313849fb45bd86460c84391456f86460c842b7902906fa409a2b7c37506e240c22b6c0cb03f1002626f802f03ce15b4004455586da0dd4785453f859e4a3a29ac4bd002a138c94782cf02fd14c617d8317269a0b3c3ec91e30f4d14b624382f12145149e24c891311fe20141e483c7233d14369cc90c68a0f0c8419185070a4e02cc0ae83770a020df48149013038a401c39185ab0b5a40b481585550a1a03247ae415d8a020c8c19081ab204e0dec81e81c700ee0c8c190902706f640f439186230d7e410482182450b760572293c0b30a020c8c190872303560dc41b6837520620714804804b0c461afc81b90390b76448c12f86cb0e5e143a286c0470cbd0e961d289168a0f02cc1b4801d002a01bc059850186460c8427d8f0706e23c2227dc37706da3c3227cc23705ae4782272d3b31bc5138e168928e89af11fc25244d590de1fbc33b92f704462202259c2cf254512ae938835488633be425243ff86460c848b540b38e5602ca1d0c54b070d08be16686a50efa49346e740b3874224241918327045e3be4252847f0902121448380b3122508be1d0890911fe0f6447d822f07c7110448143a186460c9c0a68145119a20146bf86a320ba4ec44838287092a36949fc842886af171c85e43318ac60cb603f912a845f0c94190832708e2103494a83bd0b8e158c03f927a842f201487388b883e700c475f418584be081c0c4415d89ca00bc88d91ec82a7072441540ab881e4734208404d837a06e480f403f805e0cc2004c1e7037243e2001c63b0c7a0024286800306421be427d9409007e01341fd8fe91cca02ac755815d02a610c46b141539c8e06fc74a84b323061d0c75b851d1d6502ae01f80031cca502428681850a2e146c74a8eb70ef2391a026c03f0006502422c82ad0562117c0268eab030a145c28d842904ea38346f586fd1ac5) (ReplayFast.packedGroup 6 0x150434382ad056209cc001810f0a56072c0e18185054a18dc31c85110b2e187412885cb09be2bd45798ae715e20df49ee45cb800637f22cbc45908be10b42cb825f160210e457f459786fa3ada2a0c6890309021e31c8b17055a0ac41398af908b2117c21680871621137e1be84de82a70914751410f8b96043c0a944df848a3ad20a9c63b030a165c31180030c7a0ad4152854102a613a40fb8d570c62000c6a784df0d2e35ca318c0030cbd054e31d863d0a82000c15a82a5055a16ac31892c70b5a1a240fb8d5702a6197e0dc8d4e82a74dcc0a94631802a18ec31e853909a1150600a81c90a81165e00182a50562188c128418b800637741228df6821f172c0c282b5055a043c0c5851b038a3fd406485ab0441062e0c2810f055a0ac40c5862104e9062e310804f08b2117c2cb80110026042421485430315165e027854d00dd043e0c28621055a0ac413b810f0313146c0e29262821f032422f8459085a000c08780ad037206bc71d410f855a116409e845f085a0ac413b8ddb056a0ab410d80cb006606240378547002a438c23182b5055a086c0c2863d0c76114431c85ad078236cc2cb810f0a7a13444878875004a20020c4d0e3030a118c228863900c606242cb8db30b5a0f022a0c54122ed172e6f78d670006172c0e580512652005401982b508c60324065807d004e033c70745cb9ace37bc4298e0e8a27000c70f41a580a212dc0d2451186fa391a26fc0031a9e079c6b5402f89be00bc0f392508313288c58b8ad9004a2c320c2cd79030a013c70c4185830a39648a5801502ae000c71b8e7903720a9415683170c7a0ad431d845908be3a9c0c48e190a2210a429286d904e213440e2862f09e213dc7658ed303ee3a440f38e2116b609fc5b445119d4e062470c80031c6e39e40dc82031db2106c99b8b10831300540ab863d0c760dd41b68ecb1d22146c27684d0830b386473c81850d8e1b2c35d872f03121b3c76c851104be18b40018e370eca10642fc84af21e6032c6d541899cf2061436687071d4e172c2898ed70c623d240c4463186e23af22e5c18108b20ab4158845f04ea10a437e8dfa8a2706043184185800638dc0dc81851d4e144c6f681898192375a0c2c0031c6e06e43678ed90a22097c0c281890b963b5a1d8c2e108f63f7c1d886528b87075c6a48303057235ec02f80550ac60e340fb42b3802a0c0c0eb823720d6046408d82b325d6009c9b493088a4f0abc150824e8a03005404691a6812300540488ff08113022407443e387c62cb421d8b2a87c7110421b8b3086434e04190438d802a1b240354327802244f2190cccd086e334a039c441173100966ca905b026500560398015027e0e341908327004a103a1e6c0bd0612427a039c38d08e6005409f879a802b00541e6814f00e614041c6874301ca01cc395828d11250e361e6838d0e560f8a283c30922a50e8624b8660809b152c2d840219eb64d24812401d812e07d200ac0210d1205341c6804d003a00547f58507064601bc1d086891e29141e344804d099715342da43e380e60f8a25ec2f91aa110767df81b9035e400a1ffc6890a9618b21e9c2d5264d0e96180866280431cac01043238a9616d2010c07300424f5c0a383a4804305341c683d3074201341ff83d3064616b40a38073002a008405286e11e750ffe34485b287a7152c191c04d099612f42da85b10d0a162a14cc2b51075013602683cd071901361e9804d0b1a0a64191813f07fd0c8e0a382998b1a01341e9832327260a6471782f902861e5a191c3d3009a1634191939305310c8e34282d507a601342c68e2f05ca0c5a14cc32307a60134242858d1c5e129417c82f7083a0a643ff8873098b02f494943ffa7264ea43ff43d386461cac1d0c3a1122e0f7447f43a187b20f6c47d41bb9e320e8c7b5404d837601341e9852711ed06ee0268323124e141c1d0804d0646249c26284bd003a00541908ebd1d76408c1ff88470b861bcc82585a7209206ec0da80770eb640322e1c04d07a623dc19184cb098a00540108147014a1fbc2d243a1809a244c191892707ba0f4c47b83a10a4f1a140a3882e87430e8419088370196169c41443a1874216ac78a43d3809a0f4c039891287a70f4c2d58e9e87a70134191892707a6141e1ec893887a7170c0268323124e163426284bd003a0054190903b1d763af425287350e26408c49c839307a6149c824883709b2244c9fa900d07fe211c3ad85068a4f013419189270b86129439b877d0d4a0c8481d85a72096149c37983a7012e4e443ef45c3809a120c49c4527924e149c434895b1bc648543ef441d85da0bcc45b42998c6a163439a87370f0e1c4c32d865705320bb446988e511b60e4c20e83ce8a6b0b3c7de453183ce3cba192c2f31c5d0c8e39185c3064601342c6882f090a0c9471784a50526197a192c04d105e1214191858d064a0c843ec8e2f094a0a4c17682f30e6e1ecc3d6877d0c8e158c94a87c90d1214c2283c1bb00ed0c8e19283210b860c8c9bf85070a691ee6053919e8a6b1f0c1ed872b0f71141e2838535121a152c4244841a0f647ea191c8410b4e0c8c19087230f860f6c1c387b89093047419183210a6a0e1c486453587b614d2420c5a70b52170c19183210a0e500474f890c907b025c095483b800607da3f7c2fd0fdd20de19183212076))) (q (q (ReplayFast.packedGroup 6 0x3e5a3efc7ff111a1fc482986a320ba1f7c44590e70922225a3efc2eb0fbd1ffe3d987ff0b9e1d2a3ffc4bf099e1ecc1fd85f11f2d1f663ff87a28f873b8c770836b1dc91ece0a487c30026008c07487d90f662004410814d051a2372410c437058a048c351905d0cfe11b4254856f08fe12544a590e7117e24a42638133014e21fc181923290031f0c0a687ff851a1eba3ecc7c3028a0a340a687fa85171534994428185020a2c45947c9a6fa22ca3e1c7c30292055c0ad87d90c1609d492987c90fe11f66445810305aa1eb23e4c67f02920a7417287d90d4641743e487df8a82367445647c38f86226c21b889e8fb31e8c31b815902b61d7c15c9053111a0bec3e4c10311151f0e0098023243603a43d9c67f08da177c9f6841084bf126c998410380461e6c00d825f0206050c3d6c283050e223212fc02300261e6c074875f02ae05640ad8ddb05720b941418287111a0bf417f830110d61fc44568493249e3d9c35a825f0f223da4103865c8ebf008c00d81170ebe040c00981150f3603a46ec475f8556045c0ab801b0046056c3af479b8026008c0ad815504a2093c2f380ea8f2f121c24984911a451d7e139875ba69e09d23a5c8a7051a23b22b0c6010bf6062c9e7444f8ae2113c333844b08ae424c1508560889f0a741549093089e1582203c32f080d1d2630985da8e871684334472b8322431a2aac2210362086a27dc4fb0aaa3c1a391c1510a4a14541c3471384424b1c20d46f38396107440d46e1846e47a2366c1c124c51b2e319868c8d930ba411390728d8f1a9482946ab8b1a38ba34bc56b0c1d1a2e82f81328cbf16348ad46538c2618340a8460f8582474c18845f588221d7c20645db893619822e5c495095107c62f3862883df07bc0f882b888a7193c22584530cca41e413643df86e60f7c88590ec8b2f0b6c2f092e08acf130411b84c3096e0802079c51d2126155c07945418c0a35b2299c059216914962ab851f02a114462a586248a0703c49e7829f053a436c331859d031513fe34384ca834f12540d344df807a3a2c1a684f70ca5005600a906289b7005477944d9802a3a5a269c0151fe5134600a92ee8963005495c4463802a4cfa22fc0152681114600a92be883700547be4363802a0d8a202c01510f10d6600a91d8865f0054307426d802a09b2156c0151ae106c600a81b084c700544104235802a2182101c01523cd080600a8e5a839f005471e41c3802a39420dfc0152461068600a923a831700549144187802a49020c2c0150bb505f600a90a082c700548ef4161802a44920a9c015222d03ce00a80f282a300542684027802a009a087d0b309820e6a044c49b0c061982043c053233501d601a817c808b2cf45a680a9146500e601b8346800300040878003037a06fc70f402f9f4209dc0d04001810e452c00a802f030e021c0ab810f0a56000c31e84630c761164228845f0002389c282803900ea022429284d10e66134c0c5913500821d2487e83591bfa011402481a904e2033c6da8f7d21490226001862b1fbe377203ac0870002117c231800308b211447138039021e00bc0c3852b054a0ac403a85f3085230c49e1862a80eb0054043800108be118c001845908a2389c01c810f0a0a0c6c017818702ae060431e863b054a18dc31c82b11c6a1494268873309a613cc1289135065e38c44488c35186e30c43a4848f0856182c0d48c0b1c820bcc5a582630ace08d434540398006106420d8e35040637f2000c015021e136c04381870c7618f40ab802f007213dc26884ff0a661d2487e874b0d7618dc7ef845f08b2149421485c70c7237e46f49165083600045888cf919ee0cbc0a8819527822f7401fc77b0f0e365201cc015021e021c01781570a5618f431d803909e61344292862a8073043c26d8087030e14ac01c8e9d1da2141489a82450e961d2435d90fd0c56058c0008e1106b21064101403980060ac41528251021e136c043802f030e00e40a9818b226a01043a586bb02c200540ab82451b52385402d80cf0112009a01cc00305620a94128810f030e14ac31585f300720a645a540398c72061c61b818503ce1a1c3448c331836121417686ab23c900be0c38087021e06140e1803909b600bc73e81bd226a1d2c35d8d5b1cba20b4258402f837a437c01784db0c76116431b845f1abe35cc710913504861d2c84886bb007e372c43b83fb0be213c430e8d6b085235d42b5841b19ed00be0de90df09b600bc75180750e9636ec30e8ea480eb37a40e78e08805f06f486f84db0c7618dc710913504861d2c848803f07f601d41008df70c3a17c4278802e8403073c706407589b644d43a5874921fa39dc2fa80751b0636040e7c0cf0066101203ac0c51b623c5c6d64039802a055c001846308b2114422f8e231c4e136403b8e1f037e386c73b87491b0e377487e80390bea37f46da807520c5070e8a58086805f37c46f28df90a0600ba0c3c10f010e0dd41be914b1d29021e08780870402043c2958003010e073c0e182a50562061c1288ae91ae609146a74187821e070c2958003010e073c0c282ad0562187413a8af90d120a1c58140878006043c29581cb03860a941588541010e013c429824f00de00dc0c385111605021e2a08003021e14ac0e581c3030a0a9415884df010e2c0c30e82510a230a3457444df830a) (ReplayFast.packedGroup 6 0x14c63188d56889f19b422744ef86161d0a25fc469230d0d8e154836288cb19d42a0407589de01d214cc2a50531114631b906e84030c0c100412585b20492212c30308a1104e274933886c70ad41b144058ce610121d6c49b0ca61992162c23f0b8909f633580f083d30c0433b82228147075c05140c585be20a2057c09b2309008e417802305a24e3c2c080ae816314c47b28205202102be168815902aa07d404b80af05a21e6a057c0af0faa229c162815902aa0b440fa807f023e1aa4388815902aa0b440fa809b123e01fc9c78563016205344a740b1875a24c2057c15902aa0b440fa807f271e158c89587a3058e191c3bd905d05a21a2425f8fbd02861f3c3d487e70f25008e417815902aa02bc9c7905705be0b743ed815503f201fc9c782dd0f5e0b7c4768dcf0d5a1e140ac9057013609f437a85c70d521c443a088dd119e12fc4738013004603a420983290de2235a057c0af105e03142b1815902aa160400e80b103d22214895835500fe1e0c0fa869305ae119413e41e98b0205540ac801d04521eec2c080b10393158c25540c58ac620bc062807f0b0223b489580970f5d03162b1882f02b205540fa82df05ba0b5c47687af0fb22232057c0c5105e055c0ac815503920b4441b80ae839305540ac801d0e761ebc3fd81e9039223b20f4c7f1029d07260ab8155265e1e2c35887df0ebe23ca062c82f02aa056400e80c5052220ea062c15502b2007439d830f02ae004c00d802302b64ca40e4806d000220840f480e91a92170c3ad913105be1ed4062868f0c3e041420983ed03f210941da8db290770a344108822906f031c0fa401d85ba0072417c28b105e206a416c15702b220b2417c10305222142416c21d043616343dc48298b024e3a3afc15702b21d7a409c2bf27f50a06140888d050a222a3f8ceef097d1f2608b86370f9109f613e888c8fd70b349fd475f86161d7a3edc28d04fb1334058827d11411f16363873684fb1f1482986a320ba09f421d889e84fb09f482887f08f8b0c3c0f447b58f6a0a34220889a8f6b1334058894f11421d0449f47ad860a4a82266c4cd016212fc3cd82d70f6a218c3d684950f8a41cc400891e8f8b218c11587ba8f6b02c425f82430f8a0a4414587b48f8b02c426684bf0f360a7416b868709ca125411187c50fb608ac1458d6910611f166b487c48f5b0bac17682e71026255c3d688c48fa747fc25447c59246139443247b59046206c16b87c48f3f11a425444cd8f6a19d424b84bf0fd60a7416b86650cea125c009802302aa1e7c25484cd08d203ac3e982548fd71e6c25f47bb8516210a3dac7b501620a2c14881450f761f8a3edd29f0f97361437547b5897e1e6c14e81570036008c0ad82870f6a23223e2c15b02aa1efe1ab82508f77124c17682bf1d9a04c23dac273028a04123cfc4970fd51e7624b920a81631f5400980230f3a1f3c05887db050e1ea4222844108761ed43e287cb0a960fb413e93dd0f261efc01283d90f3e1eec41780e9259d02c633980b10f26496c41440b1861e02c23cec6870f3a11ac41687db092e12a2416c1450f2612fc417879f004a1efa3cec4bf02b205543dd81450f2620b43ed882f0f3e364439893450f3a158c82b482f82ae0a1c3d48303250920b60ab869910530a1c3d4482185ae1e6a400c6871ad11fd62d481f88fd719e46b447e7890e439a3efc4c725a647ea3d6c30502ae056c07f87ea8ebf168410e420b84160824800473b82ae056418487fe8ddf121432d44659c161e7a0f5c47b0e7507a63d6888b051a22ca081c1e905f60a740f58147020507ae0f481eb05f6213c232828b104d119617d82fd10da0a740ab815b02aa0894128841d0c460c560ab815528063f5a0f5c1e905fe07ac3f882ff05f60a0c3fa41eb83d607a418088ad05f60a0c46441eb83d207ac17e86ee83d71d7c35281e905f611940a386a503d20b940f5831527421e8a232c46511151d7e0ab81e909261e2c17286b1026a029c172865b062614c2379c15f044a3f5a377c86b05f60bf4141886c8a6316340108209040e3d5a232c1471c161ea218ac233022618d416182d38d62493a0f5c1e905f60c0417f8865109a1f9c427879d1c1649f435141e983d20a9499241e985a607a40f5854d0a960c520f5c15702aa1bca0f4c2d303d207aa18ac013003601ba0f5c1590036056c23282b883d30c5416987df019605540f485311e6207a60aa81eb03d23f5a169c75f059e072437782d28ebf0c5c0ac815b062a1d7c15c47df80be1f7c83c47b39dea1ecc78247ff817a086a3efc2cf0fbe1bbe14781430dde0a2444547df85160b4a3ecd2f106a90b4e1698799059e208c0a1814d0fc620fc70584870d46417487386ef104d1f2617f82d520f11ece0d68efa8eb7055c0ad8ff68ddf055c00d802302b60bec3ad815702b61bba13ec15702b60c1407f860b04f9133e2a8862a897f05240a687d9029205340a284bf0046004c07487b3099e0a3447688dd0ff635fc23486a320ba1f2433a90bd11e6171c17c906127be23823e4c74b0f9223842a08d5105f223ca3a5c4690b95133e3d9889b111a1fc445384691afe1a8c82e93b1113e0d5c83044bf8f6612fc33a87d9099e22343f888a7115a0bac2f8c49327c1133e3a0874a897f12fc26787b307f617c4011801301d21f7c3d187d50b9e)) (q (ReplayFast.packedGroup 6 0x1eda41cc443100520d615f87f7822218d418f831d0e4e1a8c09147d5928a100422189108f930ba417587ec8e43044c353c4930e4d0f4605483d08adf01fc89088ae8a230a1c3fb4401828a14442b784970cf21e7c40581490f2a1f5418c831f20a61a9c21b8721101a1f2420045118ade14440a288068a23051441a856f1032205424787d50c6a15bc18f831d02921e54088868d0dca1e2c3c191e50a221bd241ac1450faa15bc7778831851a1fca417c6a51f81207e11b9252865b0cd485e85c70c2a4fcc2b1832d21d51f560a687d4875f1c441d747d58ade05143fe47b38b8e191c2b186148f57123c403456f903e1f543d5856f0f65207e3d5856f103d0f4618d831d09220f4409a481f85d61f543d5846d103e35444a68495105719fc254481f8faa05249dc87dc8fab124c17c863510451eae3ea882b0d0e207c3d584690952125c23f863310460bac3d947ab8c66044c18f831d105e1eac3e68d7f0d461c9c248892a8f5718cc089831f063a123421b89450e4e208c35182f108ca1eaa417c63308de052c254847f092e23d4416c2eb104520ae24982f9103e18cc41147d58d0e1254254846f103e18cc089831f063a20ac3da872708921a8c35b92df0fa91eae6bf87aa9057207c31986870d8a07a411182e510461244413c8d9050e22ea411c113063e0c7422486b70261207e3438113063e207c4a48495095211ac23789210fae053447790530d461ab482e89330922350c8738635118e1b144ac481f829a23bc0a493b127721f5a1e2c06d0789207618f831d10371c9c3518d7e8fe34b7c09882eb11e91fae3198113063e0c7439386a30fa914462f985c70a211ef63de92bb0f8d1f8e17587db8d6204c23eacd7f0fb91f262e386030a211ed62488493126d1ece0a688f48a4701b472441f7892e19d425440878a46021a01dc1d7053e08f40fb90770076008a3cccd2f1a7228543a08c5c8f27075c0be91551e9d1d7e2c0866d24291cee0eb87550ce621ec06386010bf6061c0fd473382ca497a391c2d12649165e18e831f0d19159e2a583908a8301643b24531a73249fa292cfdb023d140e2ca8e2e8a03160c84344d383ba01f2268c0bd043d0e9633b83a4874319d41d044b1828a2a7222ec5c51c56113422e83c11fd1118e0e087928027004c3ed445f80261f5205fc013017d114600987b4884b004c28143ad80260eb2203c013080d106e0098524880b004c39140f3802603ca1acc0130acd0ace00982b28123004c048432f8026140200ac01300290c4e00984d2855b004c2684281802612c2136c01308c50916009845e8407004c21242018026106a0f7c0130809073e00983588387004c19741bf802611420d0c01304d9062e00982ac830f004c1014185802608020bec013039d05ee00981c282c7004c69d415b802606fa0acc0130341055e009818a82ab004c0c34151802606120a0c01302f9040e0098162818b004c399402780260542011c013004d006e0f7817a80270564081815702b6004c13a86890281004e0ab80c502aa107408186230356004c00d829d273209142a5806f00460a4444642458626040a0acc157018a055420e86210205008e062815702aa207429887b320f20a0412283031de2008c0ac44cd8b2a1d6218ad22d029d0a2e23b9322820703140ab8155020606cc0dc8fc680470314115802282b303144388225004505060628291051222ca081c315018b0a2c081882b018a05044218159108a1d7c39d813f103e1e6417487ea82b3050406281031056210c176884d10921fac09f87988283040c41580c502b218dc146882305b6399c14388268207055408182d102b207dc2b180c50f92210c423807f225605043cc40c5899a150441580c50205150626687e302b60c3c3f888451036008c11381e1103e20b418185410cfa165a40dc7e30fe2211440d82eb02ae0c44374905d0f0e1f7c40f802510691fc6266881b0fc60bac3af83110dd241743f89051107d1d7e01182270ebe207a40dc15902aa0af415f881b003a1e62266c4cd0292210c3f1884f10560bac426881b1062089c40f875f108a20b4143882e90631f8c421884f1056133441f82eb109a206c428856b1062158c24382c106221ba482e8135014e004c00d8099107203347e9806e90a30bac426881b02ae4d14307877b044e41743c3881f0fbe1d7c42244cd909e20ac266814e909f210c0ac81550206211c168807f03ee158c0a3912b0f312136160815503c2008c30783110ac61bac9c7932f05ba1e62424c81b1056089c39d881e908f05640aa918f02051a2e34590c29077177c95e42ab8556116c3334837810a42ac6f1482f8606209a414c1af201d208624a88008ff716348e447db89a21f5623a817d20c1042e08593a68f9f16d42ab85b68b971a1c2e540c18cfe46da05fc0c1017e009c258934689c31534135c1d1006a072a132c26b04ca0ae21cfc23d2405079e27081e7073d1eee2ff823f04ed1ed623985df0cfa4f3c2bc85710c9e189414f85391c5605423d7c3ed24791ea62ef92168f470b849ca44eb89d613a4325479b802200340844793806a3cb22b0c043077d140e33585610bbe140a3adc43b163a0a3457592a712fa1d0e9dc90508d1f15fc79c46538d0e0c8a288c6870a2107be00181ee8c63045c83345c3854e411a2a0c2812809) (q (ReplayFast.packedGroup 6 0x1f063d886890c511ec614b848501ca0c7c18e922f0e6e12943ca86ad0f8220b421d8e0b088a238c44788cb0bce4af43d888d08f8303943ca86ad20a51ef633e86290c5a16cc2e9853902ad0ebe0728319063a158c2c083ae8f6f15142db47b187b223623cac0e5052e044418f831d0c6a12142244059a136435402c88568e4f189c2a182c5004d1c5615686270a864c0401346cb847e38e2229c63711fa2b7416d85e1089a112c2bc857108a6068415385c50cc216740ab4665834219921d7c867010a378c1d786a88d6f25144ac93170d4f11442bc85710bfb181c2fe80268557110414bc37f055625543e482968ab30774140429786fe0a5c47480e5057e0aac3fb8954852f0dfc15589550c6a0394088831f063a24bc247829708921a8c35b8143102204cc70588830966228a186c0e50222207214bc37f05562554353829685570dfc1558947061a10dc4a0430d86fe0c34212895085570dfc18689510cd6180c24d837f0cca0a74180830b11d2220c155837f061a25443278477123a1934072837f061a25442b188370ec6217a155c37f0c06126c332830111d21b14460830d12a209fc2f088a2837f18e433382ab053a06fc23385592125185e2cc844e8913185c277430d86fe24bc244830d093e19cc33282230be6107c4a3448986fe204449780e50c66044418f831d0922206a20fc48901ca18cc088831f06360c7420f429782862042072c37f052e03944a086cb086e251a365c29706fe1c9c4a8879510221c544aa87d5063a0c7c08984930d961ac418787f08e2b0dfc14b872712a218cc3ca87148e4f0dfc14b88390fa11a9e089831f063a18d435340e586fe0a5c3e887e3052e0dfc072892e88030b7441e40e5852e0dfc3938951063e044c248863301ca24746a186b70fa2439c460814707ee208c47440e586fe0a5c3e880e50e8a0b6441a40e586fe0a5c3e880e508011e9624e815b027903961bf82970fa203944114795852e0dfc3f4472786fe0a5c3d487d08b2f152c316826d21c90f2e3398088852f0f2c220843b0f8e1f341f682970fba07a4301825f0f621c9c3eb85970f2a19cc6a3472788e6177c47e85f4852f0f2c21d87cd088211143db831f063a18d424287c10f4a0f6414b87d70d361cd433e8eb90e4d0a5e24283cb088a1edc14b85630a9616dc2d886890b1a4e4c3d847a58c6a1f1c1f6831f063a1ef42e385df0bce1f5c3d282c70c8a1dec39381130f2a0a343f643cb8fe60f2c40587f3088a110421d890112760c6418d87750cfa056426f835b205d20b622088de901b110421d893a901711044a147f387961ea43f9843b12911fce95388a9028e0a3447747eb888210ec4a281e91275165e31984871059131e21d880c87970f2c2638441087604fc40c880b101a4a9c0f487f2898f18cc08984870b2e1ac482884870c66044c2cb86b1090e051c47a843b21ce238c45a83d18ce61b1214bc319063e0c741d487110f020a5c32343cb827e10ec1e884850c660c7c18e880d02260be4393868d0e6a1e2c35884a50cb60f2c26343d188821214319831f063a0f4425287350e6e1c9c3be8295022619142e387eb08ea0fb420880e5027e051c3f9c7f3051a1ff23f5c31d063e18cc24284a50e6a1c9c08987ea87a304fc0a383d1090a18cc18f831d0ffa044c17c868d11b21e2c358879f8f3e196a1e8c48507a2202c953883087970f2c495483986fe48b441ac8a3051a100240ac5630eb91f26247892e87ab25240f488ee826b180c24d837f12a20c6c18e8673240a02246a38933110e1f242c68815090602a41ea90ad02691c56408811309360dfc18d831d0ce64814044892f1106163424880a90b2e1c541ea4823851a228a288c823060e1442411c6730445201e340866b11e9200e2ce80888fdb050c3d840b9817202d401147eb827e202a13ec2e104f9137e170847b09be07ac0208537069a13cc3d147e9827e1f423f1c13f10211f563e88401828e23a21bfc7d506fe05344718401087a232a3eac14d06fe1004465844311be1ed623485ca8f5747ec3cfc3cb098d1ca624a91488cff08dc8b1437f86fe07dc33f437f86fe1e7a33fc1490e52051420089111032110c21e8945129a1d2c33f89590f6a1faa394c14506fe10043cf8729100610f42e5880c8f3f1004234846b11f2110c48c472989260f42390c5b30e1b174c0be470b807a1cfa341c35f216a12dc006834886ff0dfc24b86790d061004254844d0112180c2ce842d08520174859468388021a0c3858901086e2412385c443087a24ea341c37f092e19e43cf437f873a10043ea837f0adf11a434184a908aa177c9e793ef226610421e8c31d063e18d4089868d0fc50dfe0a2840106320c7c18e837f122220644ac893702260bac3da81490c660f5c1e88d430e521f7444486ad0e22378c7058dcf075215bc433437f880218d417687ab06fe208c401437f8e421dec351837f07ae24cc0a482c1249a373c3e0437f8f561c84386870b0d460c6418e83a90756158c03f814906fe044408987948f57124c3d5437f8c6a0c7c18e86e50f220dfc3ca88071bc60a346ca87e90fe63cf43f6437f86320c6c8fd858d0b6214ac1bf47218c6a0c7c18e87210c6a0c7c18e8807091e052439381110f291f560a287d50c6a0bb441a880b0926208a41ac149080220e424988350886) (ReplayFast.packedGroup 6 0xc7414691f120a6271a326c28d1341140e09f864d0a062f2c46a89db198e04b4664848505ee38bc6a684a5088216442c987370d4a1df470586f506aa13742dd876a8a071934281848317922f4c4d288b59df21a6a281c64d0a06110465b83ed247a318c0968cbf0b2a0c92281c12d0a0622ce241869b0e6a1cdc3c386a51b2a35fc4f245038a063372457d17f0245193609f864d0d4e110465b464d8d4e1934455c44113b91936353864d115622b62208cc0915719f422086a716de4f3471688a98a96158c2db464d8cfa21342c090e5279917ae16d85eb0c99140e17b85028d4f1a9c9e748a78af217f2452cc6511470a0c60f48a182ae17f429c8626913f4e6444dd2830bca009a01dc1d700751eb63d680ff23fa4a4a1c6c2ad0c5502c62cc838c804302c401043ad85520c5a1c6c301075900ee0cd803b071a0ae211fd0e718f900ee11f819d00752266225915c912f3a6c10a838e912b07ec2d881db2815224e2c68f528c33186413c473382ca1ccc0e583670851223e0ec807c8c2300dc019840e8857013c02991be87e70fcc30841a9835210aa1cfc0f9073d184630882c480e30fb42da888f0a3e01c2216c88b0859224698281fa911f16dc3e78245055a1892446c5fd055a18a2414c829036e06f47e3482990523ff2445cfd9085122260b28f9d20e11e361b3878d085d221e2da87cf0b4922160fd84f503e9220e0cd8101082d220610a851b1fea4632378c3670c42146c9ac842e87530e4c378907d075121fe1bd8f0890c30ab44304879815220fa43ad221030d21be6f9878a8e3b1784437871c90e700dc1c748718b6a16cc29c818690df4b8c878486d82a60632435c5e50a8618ba434c1730a8a13f2433c1db23812196948939a903717bc40d486387da10a402e914890c3180c33986250a96097a42fc2ed05ce29fa42dc3572579176e24d866b23e9122624d848884bf0fb424d860304be19cc2ed8859a0da10a242ad351103b181c40e45898cfa1622428cfe503f1213e33580b2909b16049e7484988822a1a423c4411529211601b909690870594368483f890e4d822aec55d266520f608080f9004520e60b29056906b4b7c358877d248e171c2a5862a906311347a0482d872e0502123c003048d209e222844119e9208e143828d1831043e0878466903b0fb415685fd10370cfc9f545c5847a09ca04ec3f30b89023e047809c90330b049cb43898b423c6a1aec35d071120460e1887a81df006400680ee901b06842ce83a490171104695480782fa16ca16fc2df01e1035606a821a900b41546ca47938cfa0b7c2c087630b0e174c3c9444f8b42113c902844b10f618042fd87f702ae4c723fec5870341149615f85248fef06849ea409d813a008a06ec3f101b9168e2d185a1061615343398e6b0cc617ec0c347f3860647ca3f8c56315910eae19583aa8fdb41743f5c13319851f8e33d920480b3121c3f1400b801601623f4c4a5211a1cc23f1c48315591f76343928c8faf0a1c5b0476b8ba21dac39647d58c7643323e8c58d0ca51f362dd87bf8bf21cbc39644b58386351a02cc05909691cb602c872c80170164005472383b20a02389c5b50a723ac22e7c2d102690a662e7933a82330bf439140a18612045c2c182d703ae391479e8ea9053202840be81190e251ece17893e08f2b1df42e386408acf0cd42b3474985220a3457746e58a9a4322333c58d0649193e34488088bd3168487a8c8c8bb31ecc3224511865a32b2263d1711c1511ce2c190e48893152c67144258b8e491a01dc1870075107e2a687330c590f5624283d9075f0e4c09980a90b2a46b218fc2d702ca08dc3df40d581aa0c7a1bfc2ed057a36541139054863f016c084431d87b20c6e2ca939286331cc4846869a837f36140df42ab8d120ffc2a585b721ba16d428e8186852f075c181906b24d23aa414c819d030d0a4e351877b100a0d5206ec0dd259d06fe35892de826b1a247de40e588e20cbc1a0916880b30a4c14b8059126e120c0df80e500b20a4c9ec93cf075e2492072c05905260aac4a2405981ca0164096c6730165016609a80e5093e0a5c18c831b084a0c743398d5503de16746a380b323ea17cc02c812d205e107c19d8445120904b60968826863b039409688ef050e4c34463430d8d461cd43bd8dcf249a129209ac80d052d03960728297098e0a4c0728819025a14443fe412d825a039414b814303d2131a096c0e50526050c40c40e581ca18cc186812d12920dfc09a83d4861b10ec14b40e581ca044414b8487063a0c7c22486ad06fe04b4186905308760f521bfc12d052e121c14981bf92b218cc186412d8dca1e541f68473025a0dfc24d85e9247e199c32785d90f9a176c3a481be8f9b03cc35bc41b0851199e24d829d0546199c91b83ac8bd3126c1f684730c6e192c84985e9053a0a8c1d692350ccd0dfe09682930f2a0fec372863f0d6d04b63e6830f025a039408e837f029d1f3614988068f830b7c2c4834526de13dc3264795825a039408e837f029e0a4c3f582968dcb0a5c406829708760a4c212894c85271b9407287950d5a0a4c09147b18bce4af2372c31f063a0a5c072922f0f16121432c85f30c6a044422284410f621b943c187c10b8e1bd43e689012696242a3e6c7b10d120c7c18e829701ca48bc3c584850f93196c3e3c58d0645)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x916146884f08820a3439e83ed247a0914363c287181909161f6923d09061b1c1438c8906fe09145ae473d8e7a207c3edc28719011f361468c41103e0a1c64347bf8b92010c353867d0a960c6c39ec28d088230ea363c2e905da2fb22e4c5c9008a010c09f83d90d8e11044fe83ed247a0a1c4e646c787b204b42a586c7045e1e2c143873d273617cc1ab862a8e7b0f2c40f8c928d8f0a3446245c9808a010c1ec86a70cfa152c18d828d11750f2e1468c4c808701140218083810632d41ed8ca681070f741ec8ca88087020c02283cb00862f245418cb5004a110465f8cb7010319cc04080888087172446083d9150a2f2c17a8cc7088233041f692a7183e0a0c632860b00861a56955877a8087307c16384750e62191c3228b6d0ac6171c04b81f9099e010c20645c98b922f245418cbd196a276484481328b9323041ec8cc7150a2f2c4ed82f5045e1f6a1e5c13f008a020c09683cb179232f465a89d9197e164e166886f1b290f2e09683d9198e2f2c4ed8cc909ca121417b8b6d088233041f6923d18ca228c122c54b25060b5c122835b030e21a42d880270b1a157c32d81fb105e1e2a122c3ed025a12748df842901ee03f412281031129020e2c98083079632d465f8a83004a2f2226fd1b90d4e152c0ac84df243d164e04183cb197e12145e482f7008a32d409f83db0b2a2764653867d0a960c6c60e8e0b0d461e1c32e85698be618b21e5c04507b21a9c456439f8506319218dc5e125062b74312860702ad020e022866d0d8a114c04183d918c60c561418c1c810719b436288a48103200c2cc8860808b0c6c1e580450102020c18a88cf073d15962b285690f9916461488ae2873f293452c8a57090a12943f4873714621df404b9345051a158c52282912322286a18ac8cf14b222dc4af40838102233c040804507960c6c52c8485094a1cdc352828d148a414c916895e810301141e5831b17aa487446b8a488017373c1aa8083010215942b4800a808b0e7c174831b008a0c542429393094a16542c885930e6a1cf482e86950c9a0a44098828d14c6121425287370efa4e7420c86c7254e172411a8a3a8b9328945168a270fc24d1492382870b9215a43df46c7890a129439b86c712d10c56022839f05d20f2c18d88cb158e2aa434b8a4323720c541468a6c862b08d41488a2e808b0e7c1e5831b094623642439363094a1cf434a864d051a0c540a787790089236646c8485094a1cdc39e86a50d2a193414688db1466414c3bc896091b747c4916905312b9236635388d588822aea1cfc39f11aa0c6c1e5921d11af4f9c25248d587960e7c18d921d094a1cd482e813319910e7e18d83cb243a129439a8787151e36545424091873e0242468c6c518fd176e1438c7e87970f2c2ed88cf85d6232e24390a28bb70f2c18d85db0ce61b141438a728bb70f2c18d85db0ce61b141438a468bb70f2c18d85db0ce61b1404488030b32218446a873d0d2a0a4446788d111952356252848311a7110455548d185821cdc3be93450c8a0a3414385630b8e296c48a8a1e91970a1c53e469785d21a5a2edc3cb0636232c2ed88cd09061a6c39e8695119f19341438a3491970c6c25188ca919b0a1c53a43cb86360f2c5248487094a1cd482e90e707a22ed2463cc6d0e622d621e5c3d106362304252873520ba231c87383cb0b3a1664430884891971d7c0a748c985062972463ca6f02663192460c483090e2a1243cc2f510f122fe5bb89e509ca32fa419ccbd19ba278c5ba8485106522be40c86c9090a129439b86a5115e263c3f489d89033110466746c988823342281d3bb13910c6e18d85030d9204b440c828d109f0a1c5d5881f177120664278d071a0a20642428229044e129458c8b810e6e1df49a29247051a158c2e389151871213e241884f094a1cd439e87870d2a36543268b88909f120c25287350e6e1e1c6ca8291051a344c5908c43027e059499789fa8f8b11045f34697844e1a5a364c503063604fc096884f0d9222fc241869b0e6e1df43e289b30e622622364c8c10d92280c5028995044e2062364c6c9051a2e4c5c88b4d10324e7422082290be62e2c3728ad091830ba49b68483063a4384113828700e61ebc5b3484f825a23044278bf717ea26ac2428430909f1f144da884f273a0a3418280ff0be63e7c4d047c589061f1434d48c19182231c5018a051032121411484a512fe1cdc3be9345248e0a342b185c7122a26fa463c28d118a3be42528485189a207c1438c92918b312c40f828719212306241831d0d361cdc3be8291051a1b1c50b8987138e4d1486c9246917f2d045fa88bd89ca26aa45cc2871775213e14389a28ed716048728826863704fc18d464d85d222fa18dc84f0a06193418d8be50ed626a218dc31b1172264c4fa837f13f522e645c8d07118a2e0245cc2bf05d2120c25290e10e6a089c3c38d9517110c6e45c89f5063627ea45cc8bd0ed7120c3b5464d909e140c32688c11172120c34d87370d4a414c14689a111870a1c40f89a2918323044618995140a231615e8227272d230e36488b7172523061748483063a1a6c39b873d0d4a1a54829899f117f089c956464d8a06193445ec28d0d4e47c445dc441188922e64d58bf7116f12143b5c7c509491936427850309061a6c39b86a50ed647c4829864c8ed7120c34d87370d4a) (ReplayFast.packedGroup 6 0x1cd439b877d0e6236944cf4655896607a427283ff0caa290c51984851c161a9439b869b1475195627284b303d2121c32a84a50d36111411786b121ce2d7c0d68b7a8cab1cd439b86a51c1636945ab43ff8d120b442e792f50f161ac439b83ff081f082434d8445156629d454982f30f910ffe24392fb21ce1a6c64942d389361f8a106c2ef030608320f6cde3010a07b20bbc6f902ee103a0f0c2d50ec616048f8875305524a347a741ad8c160ffa038c3551c16158c8728c2a808b3ef4305862905764252021c07100860b4c022804300e206b40f48d132696110468541ad808a010c0388654808b01c402182d303c20b2c0218071008a07a40d68143155106b60f48d070d1204cc0d686b107b61df467288a90c8d1cce3448a9f088a456c3e38cde83c3010c03881e10e662fac59f86f70f891cce0f0804300e219540f486891a262e249a5876a8cab050c32a934b0e6600943f047338882340232acd05004a2a9a0f0c07100860784169c2d303d22fb2169c68902862934222915b0f8e2f5a0f0c04300e201140f486891a0e2e2424185cf0286322455490e7088a1ac4672877d21ca158c1aa814713f506b624382f5107e129405487351a0e417433d90e711a10116021814305ee121432a804300e21a24022854b06464394443858d0ac6181c32d86250f2a1e2a022c2f7008a2a7c548859507b638ba022c025008901c6169807107b206b402181e117ea051c45e41e18f9a010c16981e100e20f641ee81ad03d21a243998cee8f9b121432a804305a6078403883d907ba06b434487cd0e6633b23e6c68905ee1394398877b0f0e196c2c68323028e27a2169c7cd00e2010c16983d903d22fda169c0430f9a01c41ec83dd035a2fd45a08143149e051c16947cd80e2010c3e683d907ba07a467782ab17251f3602181ad00e20f741ec81430f9a1a246768b9115620c8c2e7858d24ba32423e6c2f70086051c24280430d1207a403883d907ba06b43e682d312d22a4c117889306451f365bd87338a9643943b8888685a71a242e782d30e2f197c19142d393d231cc11782d28ccf1c5c34d44d7894a08262418485156501c63e681ad00861fc4038820903d21cca104c7f1090a129439b877d0286295c398854b0d12200c2da8667148d01c602181ad0f9a1fc40f4854b0d1243941048563028e050c5638973088244ac04283551576290c3c180710dce135a3f8c487094a1cd439b87870efa1fc40f4868921ca0c8c2b181470b1a47ec603835513691fc624384a50e6a417417a81308f9b010c0d687f10f99217e2228be28f9b1f340a18847888a292a401c1430b9e28c23e6c1e9090e129439a873720ba1df43e68c070e62439c5a385cf17891fc63f88042847f121c222823e8fe307a43f88803028620362228a9c900707a43f882f71c5e16540a187fd888a2a4a3f8c2f5107e02a43e6844519dd1f3624288d68eb715f4749473382862962105c2cd0eb5081e399820b1eb2081c7aa47938a423fd22f7c5ef01ce4b223adc2c712c1097e03380cc835b010c16a825f0d0a4d2c7de875b278e492c0da8147035906d634282d50bc22b748f88809054e4a920d6c0ed1f023e140d681b51efe3e5403a8ee68eb71a142a685b70f9e229c31646f1888a211a355c44508822f6a0d4c1a9085114ee502813312e5106e29d85b484130bdc355820884bf1bc402186812696152c87283230af2455c12f841b10e60d32104d04d2046081c10485b5201a3d8c2a780568e7b120c34d4733a042402c1028f608de307a4021431b8cfa0c6a124c8810de1006e27a801a816319ec05842478492091a335c66b0ff91cae260880c8d971a1c94c45c985d6217a291d1f10f25113e335844e88a719ac22944df8ce6200a267c5ff0d9510160eb8d4886b30c0c39542b386060d6212fc5570809091616b82b2825b0a341438c0a8087133c1228043008b111466f4043899e0114122804307b62f5c0968a91004a339412f9388825b2f5c24e812d19ca0dfc5bc8441051a0a446708c2b16160fb440f854d0e65133e021804507ba09141ec8bd909be33b434b8b7b0a462a4c2678cef1b224d1492384410b92158c2e38ce713d20fb404b847522be07e2267c25f099d148e1ec83dd0882339c1f6923d050e31ca26fc04507ba09141ec86a7099f1104673424589be1cf412280430a462f9454f8d050bb6341c6c882870882491c63f8d010b8e182c26782910eb5148e26f873d0086148c3f88beb0bb62fb414387cd17711fc60218133004a1ac482e877d0dd20a3432682910882176c6898d0b18862e2459093450bce05943f845238086091439e8a4d0a9621841bf829114720a34512852314c1218639e82450bb62aa23f0c44115411cf60218245008a0f6426f873d0a96176c3f088610b9221a495383cb050e0a343e68c0e90d3281414387cd139921861ec82871922182c864884f851a312a3f0c7e1088234645f78d91050e491c64585c7234920be212862a8fc3110468b45db8a96176a3e6c60b10691cf61ec8ab10a96176c559844115561cf44b487bfa54e0a34531473d87b21104555822f051a1e2c531939b0be643222edc6030ce618b22e4c22f0d62414226fc4df048b1efc2e48043048a110468083ed247a176a122c12d027e152c3e68245135227ec1bf829113260a344be85231379)) (q (ReplayFast.packedGroup 6 0xbcc184929d093a1cd439b87870d4a196c32c8e0b0b1a17cc60e84d10dca042a026c563009906b62a590c880e346e4022c1470286010c169801d008a27ec2598c431c161a8c82e831b1552121c8738c89035a33941ed8d06808b050c021831b0d12011425982fd003a1ccc03883d3064901c61ed848500e209745488a7308821a8c2a5832300760bcc20d8aa080e30f6c038871713cd01c617c84850882135493e86a30ef601c226acc0d18e23204705854b064600ec351841b8f0e05ba022c689008612cc18d801d269a0c9439983db008a06b454840459b4a1dec022432593f22a9c62084c725bd0c6e0a38043003a12cc169814306362aa44fd8c43090e209218dc485094a1cd439b86a51b4a09764b38e0b14c105be2c6859b0cba0ab49a1412d84ba0a6a00ec12d003a010c24e84ef0c2618342d08309017a087c283885724561b641b1815b0a8e05bc03381d282d705ac0e942098aba1cb41cd417189061214664412d864a05c41ee83d9025a0a1c353801d008602f49498c730a960a3418d87cc825b05c41ec83250086007405e9293028604fc184929d01ee03f40968209050e0074021813f017a4a4c64884e51399082600e8043017a4a4c1438b5e82e30c94021801d017a4a4c0a1813f06124a7407b80fd025a05c4353820907530a1c2208c98841312149c984a50b1a1cdc28386a5055e0a8414682870412378c38e89b68413414c4c64171864a010c00e80bd2526050c09f8309253a03dc07e812d07520824241828702e108261048b928753121425287370d4a0a1c1d487e91bc6274a1d4c98d1b0a2d92192c043003a02f49498143027e0c2494e80f701fa04b419283d908821fc2192c043003a02f49498143027e0c2494e80f701fa04b41d486a70d921a9c33e813f028602f49498485094a1cdc3528503064a163419193cc875322bc41983fb117e1fc4242869b0fd21cdc6c2898e825b02f418481d70a46427c08192b30b1a41c41d4841b27260f74066806d0259106e14389d51926306424184d50d350ea60eb907108360ea4041848980da033220dc7e119920ff639b873c8753121419284a5139213546044295850e2632104ca0509ca34920bbc59f258505c665287e916cd00ee2cf841a803b010c01d801d02ee05c41c4820909ad05c60bb801d0076200c021817104130f644664171871208241468171052a48b41438a5a852b0a1c51a87e914f905c639b877d0e1e0b740eb8779012e41dc4428563268a29ac55892a7250605c41d48ab9069a0cac43a8a9a82ef05dc32a803b00860e243f14177803a195401d8803008629bc0bb8a8d245a23220bbc389151e487431a87370efa1cc451b82dd012e41dc2b186470c820a541638a5d254e2a1c54283d90e6e1c3c39a839307fa0ea200ec03b1006010c00e81770912135c1ec84410f7e2aaa0bbc03b1006195402187a9146e11142208a81150e0f2c1f68475254e28840bb8a8514ba0f649e9401d803a1cdc3be803b1006010c2fc860b0faa1cc41468a6b05220d6451647d58c161ea41468a3305220d6450c47a98606045416e81d7012e41dc44287d5030e05f48a3401d8076200c32a801d00851cb60ef821c803b1cdc3be801d0f52212200ec303022a2a343988a3705ba075c3ae81cf003a1f540c388491aba36622c7c0b70176008a1e5c191052f01b4989403b90061954021858f0bf200ec243881708821a6c14b828719150a5e24388170d364a9c143828d181d00ee1c48487102e1a6c220803b1a320e2495383ca80770a5c01d8da50ef6345c3988b8a80770c0c16e81d70fbe49a400e80b7000600ea14bd2a701220a5c3bd828d18961cc45a6458f8b1e17e60ac867d0b3e173629c85b48b1f121c2c7869b0882331c2fc85cd19821cb42b1856b0eba2db2396d2a718ca307c87382c7219d17e61c48cc88b9b1734660809116da1dec39845cd852e33022c7c389090e106439a873720ba1e1c3be90e7102a31bc46388b118da47ec6c4875d0a12158c3238641058e16ec60485f9254e1cbc63385cd18ca163c39648158e6e1df439a8389022a20540e78da519ba1cc45bb48158e6e1df41c493e719ba30a439882c716ee205432347df8606045416e81d7012e1d743ea88850aa90a5e08a82dd03ae1d7499582971b320072048c30308ea41743c390af0fbe0a840ee819b0282024409548038caa46e23f8ccc116da276c35384e5198d1f8e90e869b15091f8635289e519ba382c97a82d7185119560a386548f9b110460847c58e6a1cdc82e86a521ce382c6f18b488ed7382c6f18b548ea71a943b5465583d2195402187530f9a08243e247cd85fa0f4c4b847c982be3dfa3e2c689096607a43e28523269a1dac35186a50f0e1cdc20747c594d6382c35287370d362ac23a9c1e90caa010c3e28753142e4d2c9c14753890e12cc0f487c90a464d2c9a687530d46110482e90e719311f2624381e918be382c351905d21ce329422281ad19fd1f16021865505fa1f141e98689088a456c3e389f08f8b0bf41e984b305fa1e5415093248f2b121c17e90af0d461cd4705869b18951dae7058de314650c36166830c8ea7382c6f18b568cab010c0f4865502321d4c4b9895d090a1fa41ec89688ea707a424387530d361114502876b132a273496587308ed71a240f48045035a1dec6d289f28ea7) (ReplayFast.packedGroup 6 0x10ec4ef8319179d0d460cc90c6863308dc16b83071986120c34d87350e6e41740998a89022e44446c28cd50b0219b42f584b4856f0adc3d48318810710ec041833b8d4a0ff466142b780e2007418c843b028e0ada18cc43b06310c7618a8070863301c400e930d06310ade5e782b7090e0c743f68734864b19cc8fa43198632016418ec69b062a330a18cc7370d4a020c18ac2d10ecd03e64ff8e0b188d020e4ef8e0b184501c607c8083003a0c9403880f9003a0c5421d83f710150c5600e808301f20c620cbc09702ca41c429381d90626018c0cb91dc80e3007404180f9063a10ec5088071062a110419d8d2a863b0c74192c43b050e327a18ec31d087608dc2208d2b0bce37fc1488b34863b10ec18e400b86a60d441f4800a863b31645088e0b0d4a1cdc39e8d1e863310ec18ac28d18b103e621d80f8835b0abc150825281f30c9418a8083003a03e40d684850fae0a1c9168c9d0fd20f6464641ad85da12143eb8287139e378c27286a3193a1e1c9cd865b0be616343de40f9862a020c00e80f9035a1bac3be8441063a1cc491683f71a5106b607c82ed09460f54222844107fe0c74956822b035a17cc9cd908f0f161df439885f906310ffe1fb8bf887ab03e43268441063b0fdc5ca40f981f20c7422083d507fe0cec50343ff888a128c14881ad20a617cc43243d597f20cee33e85ec863b03e418e833b0dd21bac3c386a5273611042f9905308a2281a07cc3d507fe128c1488445035a17cc9cd939d0f160f643be80f8835b0d640d643ff96862ffc27289ae87ab12141ea86eb0dda1a9437384a507fe378c1178b9c87ff266434b8a0e87ab0c7419dc64d17190c9619291f10629063e391818e864b0c54041801d08760c92198c291164d0c96192833b06620a441ea433185220a1c64e8bbf15fe273c0eb8839066241c219dc31d06750f56143823515fd0f4e11a8b3286770a1c64643258676121414883d306361cdc34d8441088a0c921e9c7a9046a2b7a19dc31d0522128c2228441064a0c6c04b8e7b046a0f8a192c4a30f164e6c2f981ad0dca34520d6c3e3035a2c4218dc77d0d4a08dc16b831b02ca09442e3924720a6283a18dcb331b0a260218ac083003a0c5421d828d0cfa11142208c31189e152c2ef862e862b020c00e843b062a0f641468c46863304fc55f4315890a4e7425293930a121cdc3be828d113a315c16082870c8e159432240bf8322138405f8d490ab24c3a179ca890a5a31a2169cbbf21ce294a0bac96d1c16299a07ccb8d0e623472041c01d010603e421d8147244e05d415bc13f151105d60a3817516e2051c2fc8cd5055704643f441758f5231a4296811987b2330a07cc083003a051c09f82b708762a245e783d51985020e00e808301f20b7c00e843b02320bf41e982f281f303e4913817508762dc46f186a50e6e1a6c6614175a44e148c21d8cd5116a330a07cc143062a10ec07c80712696202a07cd3b701f24d2c9a682aa81f34edc34484b301f20c3425283dd02ea0b4c3c5840e861b1cdc3e2875281f34edc259813501f20a8434d830d09ca2e3218ac4b303ae148c1ff843b061b34dc3ca8abe84bb3aa40be4083803a020c12e814305bd0bce5078a1113fe2664242831885bf10ec4ef425d887625b450889af07aa27fa041c01d010609740a182b70876020c0a19227179e0bdc16f8b711bc611043518ccb0f0e450c22842df8cfa0b7c9c0425d88760074041814319aa2f3c4598cc281074edc041825d056e4d2c21d880a856f10ec66b425d88760974251814f26960aae155844115690aae9a5867d0556110425283dd0e2e33c2155c7350e6e4174352924f1c16378c60991f116c10976251934d029d020e9db825d055610ec9db8c9f1a6e020c56042ab8876335c2e7807084bb10ec12e82ab15123354634927d06190aae3448445056e12941558abf14f2294c54b830d05de1fec19142ab8d120b4c352822f0556378c5ce42d38f161ac48fd90e70b1a0c8c63b42ab845e0aac67b42b78e6e4f9c6c28abe84bb128c07c84a5029e0bec34481350b9e202414f81750f1609142f98d890cb20bdc52942458c5a09dc13a854d0a723fd20bac6a5045e1daa07cc7350e6e1a946f180f90217361466a40f98b9e369451f4083a1ce417418640719a6e13945cf40458dd20a4c9564043839e0adc122401d80860e24041801d008a01c407c92a708821f6a07cc28d0d8d020e02180710bf2020c070c60b0606045416c82b3046e4a0c7a5888322de009c07c820325520384011825103ba091a041c01d008a01c4041828d1885020e146860b027e31045308445106a30aa022c071008a00740858043003a0114038808318c6110465b92a70629020e1c487a90bf232fc5b58cbd0596110465b860b090e0fb423a80910e6a1dec25286450c8e020c2e385630a9610342d8833b260205f2085c13f150501c60218389003a011403880bd2526042c65f82871911042e0ba80bd25260a3422084450d8e0a1c9418309017a4a7407e9293190231c42a5810a82eb121418480bd253a03f494989d918c6110465b825d094a020c2a58283183a4a0c085c10b0c0e109c1c7838700da0cec1b192b282174a0c2f3854b07da0c2405e929d01fa4a4c24e86e50852189408592b306b613440ee83630b521e940ba84fc84bb0fb405e929318c6))) (q (q (ReplayFast.packedGroup 6 0x2f043888c8f091e0eac1f38c79250600ec0ab411f836a114c916819f1a22328c50a80850592047c351905d0b0a050c1438cda8b0b114c0cf8ca3158a1e5c873456b8b46336a291c4770cfa15fc32585d30ca20a742c2861703424a2c01343fd87fa42ca284c0b7245506d60da85090a462d4a284c509028617b42f486710bee2714534856b18b917de14185ed8a124f5c0da8c85028629ec16a86850bd227446f186a325e641745e08133191d17a60a38509836a43440da828d0a1106d69a681b48ab319f423b857f0b0a1c8432541b58bd230940da85588bd708ac1138ae08bd306d4148828d15e10ebe24983ae89af0cbc26b41b58cfa06d22d1c0251989161e6d286a28ad7493c35886a5274115962ef83ed0be9157621380268ab30a3c584452d80320034962452385062d8a284c28318d5140e290827489fb057c51544d7877e0f041a0839700451356249931e896b0a1c642447b850e2d8a1f3cc9719360f9c6a18c8e833f19f40cf44758b1a2102228c711239d0eae1c983d70755113e2d0887b0c023ac2224c1071f4d109e181819102f64cb220dc4690821020e04192f687ff175c0a9435786ae22221afc3ff06bd103e9b787510b6d101e11384cc87ff14cc1fec51f2296087a1f4c60307410f562a18026861b10ec1ee830d00e200741ea43dd87b214fc19d43d9861a0074038843b19060a0c61e43cf896e0f62186c3dd079e01c400e83f708760c321eec071003a0fa421d83dd19710fa60a383ce87b3167420343cf803a01c419d83cf08760f6208cc67302310f6665c89f70e864c3455143cf803a01c419d843b13ee110468483cf187a19dc30281f0879f0f3c70543d587b232e219dc3d506760fa4038801d08760a1c64183f706190fa600e807108760f761468c3c87ab0cec038801d0876051c65c433b803a01c419d83d508760a3461e867d0bda0c321eac3d5087627da1eac43b1a1e34341ea83d9850e320a1eac28d187a110468485e705da1d0c55180f9170a01143c3939b0be6111422490c8867710ec19d43d383ba008a19dc33b00e200740a18cb8879f1a243568785088211146848ce3269634341a9d1c321c90cee21d801d276e01c468789f7197200740388aa3057234349a5830d8882342215cc2f927c10ade89d86990f261c620f6c56b059607b2095c3130255091e24387b2823308dc1838605023106d62a685b50b6e1f3c2bc817b0c4e174c131930a833f0b6c2f08add046e15e42b892a502f61ae20c7c5e1036a05ce2a6862e81f30b5c08b8305046e476c971825122224434123817b031d020e35a8791258101c600e8071010603e40cf813f02e61ba4376905d0dce1cf421d9051155905ce21d8173056e113c2d090f5050e327215bc28d05564abc5a8864d175d0aae5ce864d17fd05ce02c828702e617a42d083d921ea1fa45b04173850e01641558172833f03e409f80f9010601c400e843b051a0a44170875f00b2067c155828702e50aae339860523ea44ec22a85990b3a1c5439385c7248e1e0c37382b6833f0f4c62b40f980e2067c07c8083003a0c3498a843b067503e60cf80f9010601c400e82ab262a10ec3eb8de30d4a1cdc143873d19190aae3a1843b05562ab402c8666833f03e400e82b90876266450787310f061b9c0cf42b981f2020c038801d08760ae424f8353033f1cf40cf43538e6e1a946f183250fad0ae63a182b909ca28fa18ec49f017a16842778857043e486436c40f980e20c7407c433b850e273a18ec6170cda17dc3b1844b0b0e19ac2e986610637167401340f9810601c400e843b01f1002e00583ce86330a1c60b430d81060c3c8dc40f98ce60b8407c81ef05e7150c2be85b685a7111467440f981f20b4a170c6730b42168c87a915085a71cf4556810b8e8627fa07cc2870e6e042c0b98291063603e215ccabf0e86283a085ca530e8626ba041c10b003a0ae4041843b16e204fc4ef833b1bc5020e03882d301064abc15c91b885a70ae4041810b00e2007421d8a8916e2335424387310fd21dec1ee905d195a439c7f38c688573020c29f8070855725b46f18a3e8107020c09f843b0216020c0a38071003a2a245b882ab19aa11ec170866d0c2e36fc84984f119862a2424383d90d360bcc39a881120ba04cc5e742ab890e0aaa041c01d0572050c04142b98946053c085801d00e210ec02c817505721cf4220819f2696345215cc735061a41744b687e7139d067e5c68d1d09ca27fa0bac67b02a30c043b38605053e046643d824481f31cd439b905d0d4a03e2085c11902ea042c00e80971cf64e02085c11902ea01c48dc801d087605444ef8cc309061a6c085873682a319b43b186171a8e102428e815082eb01c418082d7062e19dc0384173977e323453c83d910f104660b9801d02ea10ec041813f02320bca0bac17500e20b4439d417582e6007421d8147033e050c37b805902ea0ade34d81c3888234520cfc14300b205d434d8c8d155a34744ff8bf105de4f820bac7350e6e417435282d301f303e4099817482e701c431c84a3056e08dc0b984b320d618c408a814e82e70adc18c819700e20c1c31c82d7046e045415c81d902e61c6434c824f1fea067c1894173832e025c183863905ae08dc08a82b903b244440b981c31f3e431c7fa819f0a420c4c7f1866886330c7415b8071003a) (ReplayFast.packedGroup 6 0x47c55f851121861ba43c382e90c1e158c1608aad00b236548708ac107b619cc8728a9689bf047425184df254e053a26fc11d09be0f62300c11d2371137e8dc884903b6093426f864d0dd21e1c46a8d9511a5137e2208a3c849b4a0c339860309be02242cc889b004e150c31241db81320b643a28583235e1d6c24181f903b6152c12685fd0c5515ce2cc80270a8616da288c229044e28a43008a3e88ef128c19084450a2111769c2862a886726cc9a589ac8863158c94643dda7ae0c321ecc3dd07b210ec5d743d987ba10c41ec93d71766051c23b89a0886304741ee8a45174e0f643a189a108762ebc04c844508822ea45d68335257a3f4c2f192210baa15cc01343dd823a10c41ee811f0caa10cc0a3843b0c0e1852219c60d090e0f7408f81470cba111422084330572117232ec44117f611142f392bd17c1195629f84308c1b0f7408f8a57028e257c2208a510876294c42d88468c0f18344d7445d936a2ff442d8be288630474186860708ba10c43a1843b135e11142208432886310c41864607861a047c22e87470caa10c417584410c2a1aac5fe860717f6182c2a5862b0b8e491c6d0877a8cab0c343a3811908621104303443188761114220843088bb0c3421d88470882294c3d88a508867269c3d889ac88632f3c5e387b1179907663a391b8823b11740a181d9023a2e9c19d843108762f3a218c11f17a604fc4d28bd5090a11045e6885b17962f1c1ed843083b3050c08e81d90cba10cc32a465d80e2307232ac14303b20474614833b183e36543c586a50caa4f6432cc44118411956613813f1afe26e2328c41d0d3a3a6a325c1cb04d64d6a0ecc45d03b119064e4828912f115162a28fa285bf05b49bb41d9823a07640a182de8c2f1ec44eb42df8c2e04fc16f4617867604fc30b87b1088a275a30bc13f115517de3139297273107660ec85f7023a0c340a186171b2a1e2c220843b088a1a943208d7f199d19066c28cb10c6f1ec466a461799ba11046688445065a32ca2fbc33b023a050c45681430bee10ec66145f78f62111465445658efa176217fc5e701f1056e17f864e823b04740ad8565027e26822b2c11d02b60c342b28bb3088211dc3068bac8acb4f642208bac88ef11045d6885b088a2ea208ec15b07b210cc08e815b08ee04fc21d89c288ef11dc220813f138111de1f6813f247a09be14389b6823b0cec0ad811d04de4f6423b88ba84df09bc23bc5f708763162137c2e9189631342e884dd0b1a2d34137854d0ac1047608e815b0c2e190424e8637022e42ec1ca84770aca215230bc15b0c2e190645d85f70c631104629461787da185c2fb923d0c6117de17485f68c630a1c60c46179896216c309c4451859120e04d8583271602ba0adc30d02b6120c09f8613087626ba309c13f1185120e0ad84830c26185621d844117f1184e08f860d887611145ff832d17b90cde0c5833702f5181e1438bbc8907207c0ad88b90906414c30386a507b64eba303c2bf20a61ab43c2811f050e2f0c5db84410bb22ef2300c165015d17e668f83db19f1178616b85831fd646bc2db81db0a2a16920adc45d02b50ea61d481ee88bb10cc186443581ea08e2219c1ef0ce60ea62a183318af616da0adc1d902b509ce4ff843513f9076608f830c82b70c3419885e101360b5c2c191af222609cc3ad82af0552076c0ec845d0b4a147428f852102b6431c2fc8433075117e605c80cd24d604f2219c5e707eb0fc406f877282b71e940ad843307ea02e2198c5e1066204fc18685f905d2026c16b91af0eb60abc0ed845d0b1a1694377851d0a2a1e2c3be882e8bf30c3404d84410522282c4c285e711110cc618685e106620ba404d82d7235e1d6c15781db08ba163493786ee88bb026c2c183bf015e3fac13785390c42188c22e802686630c34174809b0b06464419885f78b2a17422f0c13f0bc20c342fb8445087611044c889990f62265a2fbc2e9044e17dc50b93650c1e171c2b18445270618544f945f786fe137450145ed82da1b422f0c30d0bc217b45d2844117320cb45bf45ed85d217442ca8b9108822e2c222832d16f517a63e583108bc30ba411388128ba34efc37744dd8d2e13722ddc5ff26011376174864d044e1ba437693650c1e1e1c37384dd090a36549cd84a5088216ec22285d10e061da22b0c09b0b06158405745a38ce6181487a86270b32167415645858ce616842da458186c608720f1c2f90926044c319865b10821e2c0f1829a8ae315c443f8f128ae30ddc1be8f0a89fb015486080c2896b3c4c1ba8f0c88f7110c21e8d2688a701041a443e79d864ed21d5ca4109fa29a20cfc06900ca008a042c0850b12067a195c0cf22310b6e96a8cae84e7024c73f402f805e09ca0f0c51d004d067e04291f1010a067c34081e0836b0034074419f810a160433e884d0ef2439407687c1033e32ec6668caf06563e320cfc0850cfa1604872884d051a31442218c32831f06640c64085836a021408fc4770afe4e7a078d3d7029d02160da80850d0a063a042c085036a2dcc0cf847a810b06d433e818f036a067c04284b51975021608f867d036a0b6c078808507560a1c66643ab810a10dc33e81b515ba15e42b885e107564a0c45043ab850e334a042c6350cfa06d456e856305b603c4916819f18d6325c4e89053106e044404286a90d5a)) (q (ReplayFast.packedGroup 6 0x15ba030c0bb00c100c601892da88f7111423d44bb8ac244e2213c4bb084d130624384d4879f13041e74549896e1caa274c3d9176104b6121812c80cb090c03244dfa0ee2252072c01101c90f8e50e8a5b07b2060c11283e289bb4eac39842bd85d60af49568fcd07ea1ba2241c6730b4221ec2fd81d889031a8c35283f5275d10ce30a8bc6882b2f54659833719910fd682e87870f550f8665983db19910f0e113868a876726d450289f3066f0bd405483db107d0c4e3f58bce85bf16842c28673014213a43fb42578866269208fc5491cbd02862d086730b65027e2e48310809b0c3402682d7048604b40eb91ae809b0c34121812d08761104222804d05be1d1c21f8287013e0b6408a8c9519e20c0c11b80a10132152c8b783370c55027e06d80e118ea023404c819f06250136222844108760ecc04f8243025a128c1e1804d0e8e2dbc19093cd082a047c126854b0fce0fd4668915b0d620b2c2c6877d048f0f84323404d813e0ecc21d8441088a0f0c121812d023e0fd40268257048e105424091ef19ae216c659448198de0e24634425793be09344f2404d876610ec2208445023e0fd404f83c3048604b402684150bce095c1598da50d46039c19a8d7f13ad095e4e4825710b6318220ac4a306424f34633854b01424692026c3b308761104222811f07ea027c1e187e722b61ac42c6877d009a361430b89de809b27749e6804d06a90fd66588637199d0f0e5438a810f622a22189c31301990b7e1d982de862702ec18943bb8d5e17621d9c243096604b216fc09f2371095e21d8c68811b077405b8397011a01f202cc48100b1094e19783be8403115c225809509bd028615985e50bae080c1b1815502fa3f0a04fc30d048604b4050809f0619039e23893eb27e613741dd409f848604b404f85e701ce095c10080bd0af600041af825304720f0c030c06303260182129c0bd02ee153405f85e706120354129821b00b604241f880df022e09540e080cd02760eca129c5e705420b7c12992ff0dfa1ce40e840e7848604b404f8471096635642f38309017a04fc1fa80e7027a115440d93eb26ea0cd47ce82210b1a05f411d92ff082a10ec22285f9195a27b421cc2ed0ba110562f984150b563eda20ac7e509062c1c21c939d1669039e121812d013e0c242f380bd01ce10546ac83f5256e0a8433086650c5513761f78154893b0cd41c3448388762c4220ac0bd046e10d496683c389ba008a073c4710682039c2f7865d078610541f7855487eb120c33342018bce0c2408b849d0f620fd400082010aa242ea1e1c34101ce4ad41e144dba5c6136a300c6cd0199027e1868243025a027c2a6816b0cce4f242bdc54d00da0744921838e813f04fc121812d017a0284184860d013e15ec03792e726f249522bdc095006a00cc96d82550a4e15ec2eb8554813f090c096860d00d2199c2a5813f017a0284184809f0c0218ac28392650c12166c2a2817a813f090c096860d00d2199c09f811f0b8e10ec69490bd013d1836121812d017a033404a8667279202f4336854b019a0254333813f01420c24300821b23160e3a300c2af05423e7430692a50df21802336c54b0bca175c0be821f0b624e1c1c7466b889a4742334c309253a03f407b8667065e097a333c0bd06124a7407e80f70f4a137619784dc82d7019c0b5466588ee3d34157823b232e088228ac21f043614541b14661855e0a8430d465d855e0a8497146558a4e499230dd3851e99183697192e48c03226409e425d8612045c0eb8e4505ae09741e645f7807605543db88068bc300d484143d387a64aca16fc2af05be0d8a06ac2af01a915461cb87a48a2301748c591b109a1137e0668037077913760ee90b689070fb496e4477897612dc30d44739e4a16da21fc2d90e8909ce2a881d2825b10ec032c065025a0c34288864e825b0f6408e806504e610fc23982f5090e0f7409693e10d1234a422285e7253233da096c3d900ca09cc08e83dd087e11cc29f82f502260b3c4cc8a0f1422075431982cb026a273c3f386b1025a423a239c96d07ba2afc167853f276e2b0422082f7156a1a242f38317054e3614971878b228617da21fc14700c901c61ce807087c7068c802427380ca09cc00e853f07c611c41f686890bce1c242f093e50c5e153437c43e3803a4a0c344859703b2197c41342ab844a1d62139c065023a1a2400e82cf10120a9c28885970de221ac2f381731e9907662d985b50a7205520e1c155209d042e1ab8a2680cb0194186407386ce06a2032c3d9023a137c0398064813f1104503406588ee07641558065013e19cc085802502664224508409f813e09cc68a87cb087e193467484731719027e099868b0d6208a43be93450ac64a3487293a480cb0aac25182d9013e1d1404c80db0386160c8d79191090605841f1854b00ca225a0e1c1c30d16089c2208b948557047c68e811f004a04cc69b905d0ce61ba41558583013614443ad88672226199223bc4dd13be047c23b8cd489bb128c3a3832084c3098410841db8dae0832039c60103b64a9c306811f09be0f6412684410c4a01cc5c584dd1a3118963128d1680e70094345822700e5076e95381da8c4b0094698460d87b2137c126860d0f6211146598615804a32a2306c4410c0f33040128cd08a230aa414e91ae89bf0f6408e84df1512) (q (ReplayFast.packedGroup 6 0x16603880f1025a0c3402c93d914d50166044808101e20164146822280b3022404080f1061a4f5c02c80051561088e4b18a85000b0014705408980e203c4096830d011207ae2b38153888a297a044c30d028e01c404080f101120b1c089c28d150a3654222878b0aca2a02044c07101e20a340a3830d02a62a32038c08101e204b40448071088225ac70586a30f0e3654555408980e2051c220828d150d0206078830d0026110455d8089158e02044b9843b1582216c406408981e2004c2208abb26960222040c0f1002604b45368147010103c6186848701e20f6408982230876095c0f58e0b09022fc4222885b17b107ae078811304ae10ec1ec81eb135e09f414689a485a70fd49b3427d861a004c34481a3088a269a0f5c30d01e2044c12b83d9028e07ac06e828d088a2f1a0f5c14701e210ec0f5425787b211042438bef0902382c13e89ac8447044c07883d9090e088c3a18e0b090211045f78bcb26962fd2111c2d301e2088c1fd83d9051a095a169c0f104460f64146830d028e054c5e9427d828e0a345e6422387b2088c4d9828d07ba2692111c30d08821dd45fd41eb87b2060e1468bce822703c418680130306301c2208bfd022626d421d8c0110b6217a0c1c0f10026044c4da874307ba2f52089c0f100260f640a3828d17a903c608980f1090e054617a93e08227044c01280f1025a0c340a88183137e0b1c11189db1b2217640f54223887600944ff830d00261a240d181eb888a27a20d1c3350a9648844434183825a044c0a8843b004a0c340c18c4701ba184a0c1c30d028e04b408981510306037414684450865060e21d8025061a159c1694151804a054422089fc82a300940a388bb0026110414686068283158c23a411381e204b418680130876044c0a0815118b2313442d81a282a30b340098e0b0d461ab482e8785088a04cc2ec8cee828305040a884c70265044e18680f1025a004c0898183138e0ecc29d82c70775060e21d812d061a004c0c1828d18b2313406e81a3866e30da0c1c147061a004c66b80dd0829044e096801302a211040898a0c82a3004c3184113828e004c220857a81e304b418680f1022600940a8874327b2331c6258e0b0d461e1c222868923f61f1c676415181e2044c012801302a20f74220862482a31d0c456411381e204b4009811302a2317c70586a320ba04cc6924151887604b435381828227004c0a8830d27ae1d0c089418380263164146934b19ad05462208d308283004c2208d1881e305040a8802514060c3425180f082a30504096830d0026285c4e393d70b9105060a08025025a0c340a88775109d0546012830d028e1dd46634141828e04b41868013087605040a88153051a317a0a9c0990815054604c8cdd19ae15fc34781eb10760ec48654141828e0456096801302260a34318411380261b2206ec09901b90226096801314da02061468a8e80b30f744b84013809a004a00ec6730c0a054a009c01300b2127c08e84ef0b420074186843b063a02f426888570db219a41438c1280b30164241830c80b310ec00983d900b2299c04080718882299202cc01d0ba210ec18680130ce6158402c828700e20f445a483c3181d01c65a883c3188d016662b828707a2305a00ec43b00260074611844101023082009c30d0ce60ea402c828d0025019618387ba80270c340328013027e01c2009c6030936045431c83ed217610a41ca839710c6004c0a0851f26e21d12038c065061a090c00e83890a4619cc1e88089044615842c682e500e10196089827d061a007421d867309060192089c01d27010376875839725a20cd406e819f06ba050202cd1b9003b051c1ee814303d21524026867b06020164186843b02a2120c2b0857302fe44e42fd81a3074a163408983d9003a2d4462382ab15dd044e08989af13321bcc4c041138306044c1448bbe803b19ec186861708760c045198a670d8a00741f14153860e43d415b86991e4216642a68e6302a5070e2a681c2841f17dc2ea92bc838718bc31690dd0bc609b40be85ae816317540e182ac803b1db400e80b10a8e0cc2056c0c90159044e0c18113173a2d843d98a3e83072ccc51487b315fd044e0ea815f044a3ee40c18a79041e3232038c07102260e7c189856f0c6617e409987590d6208943be82c30466319c57b8431053115be1418c6c86270a0c5ac4071850629ba032c07100ca335465c856116e215bc4ef8e0b0d46417418983a9151115be3198bcf027e0264544811305ea0c4c358877d058608cc63483250ade444c6658563053118de14f93bc8c2f0b4404d887d062d05fe2a6928d0b6a192c290817e8ae705542b9417f8da2192c209817f001a429a2b9c5730b650f562cc83d48c2b05542d9460d82aa444a300c59d0b69159e2a580990ace0cd4875849d00a620b48b645f985062ed2205c57f0d1e1e8c20581ea8bdf067c2b345d18a460c322c4c24313c615fc2c493d90cfa4a344c780ed09761f244bc45c9851a27922bdc28d19a115be33990f5064a18141e7859922260ab47b981548ac3160c946856087d74cac2b743cd814615340c881cb0c9636bc79c40af817a0c241e681d7013602bc2b784050b3e180410d400b87d6002a2b7c583015e12ec04d8f3c8673152c19c45558356194226bc47109ad1546181920681cb003407244d5a7b2) (ReplayFast.packedGroup 6 0x101206ecfaf27a23ed201dc03b196210f466a800519b203743da8cce81bb00ec2218cb08077001466c80dd01ca335401d80e919b9039600280e50b96336201dc00505f2331c2488cd90d0e152c0788d51199e1ad43c8803b17a615a48c0403b8d0e152c329803b02dd04560be8363044103c600280e519b210dc2e58cd481d3001407281f719b1039607480e519a903a60028cc701d22a3466c80f119ba19e43ce8bd302661ac435280050a96336423789e3089611340908e0b024601fc613917f25061d6c43890e50f9e17f435b40f1800a33640748a8d0fa2456a074c005028a3362072c00519b211a421b8cce81bb051454640d188da20aa058c63b0c7a009a057c00513de1d0467940a38afe0a2c44c870b222502460028b531742478c5cb408f800a2dcc9aa8c24810300141d5407185ba058404781f480b3169c448404d800a2f442b58a8a808317fc1624031800a348a009c60b22e90016026803102860c3402c8041000a0204038885b02a6016400281bf002501c602c8013090a001422082cd008229940388c44810301640098485000a0b3421d804114ce01c4623401380b20014186843b0082004c62c844118a6216c2228c36800b0014186803101024f5c02c8041002629ac62f8b55090e0b240388c4a80630c340028041014602f422080310cce0254066803300d211140728c2e80630164048848500621104002830d014602bc05e843b0082308c5a88c4f05da10e4022858d0f0e141c8f282af03be17cc97f80b102ee1d22058c155004e150c2d84091800a028c21d80410026316461484c5104500c6002830d014602f402080910cce131404a80cd006215fc18c8c26812310ec186855918ad01c6240812280b3001402080590876270c03889610286131413789b880e3010402c8005061a10ec4e1807113721a2422084451382083c4dd408181361402038c04100b20014186843b138626fc00989c7011a0a1c4db83eb0c16262c15e822b12ea1534906819104d620f2020c059000a0c3404080b100e211c41968091090a1114705828d0d461a9435690bd20ba1cdc3c285c7094a0d542b180d107da4b7c208840d0bea010433380e91502006434485b70b661b0c2cd881d085d034621d8ce9195a0fd4078409181620c340408071065a11c421d8059000a004c2228e0b19f21a8c85e83ed20ba171c830840d0bea010433380e9101a03443f3823f27f23d1a038c08101621d042228e0b00e21214146809119ce32ac24080dc812302c40408071051a121470586ad0f0a0d542b180050e8204540968481023a0c340488a86825b330408ec68921c901c605880811c161ab43c283550ac61d0400281150026209c872868919a21d0c13f8071098a326208ac4a31c164f2414686ad06421e14344835281e3050c54b40dd82861bc2058c08101ba004c2228e0b01e204540588cff19da121414684811962050c54d40b181620c3208ac43b061a33dc14683c50a96335425d8b33093a1a248c5882881e311040098d31090a0a3468b8ccf0902050c55c4091822a199a040c30d01ba0164002843b088a020404889ed051a275c34481c3051e25ea048c0dd01020c34002843b011a016419a854b0bde0e1c1f893eb0bc617540be85f70b621a240aa835b01210206222844101e20b1c02c808113d60a344ee868902864394191814112d503c61868059087611042228a0f141627c4058c471257a0cd491080b081bb00142ac830c814701648dc4091851a277a040c05900264e0a02cc00500260cec0268059012203c421d8445023a028c09f8081025a0a1c0b880dd181630b41e682bd04562ba20b8c567186104b65a880dd1695047662c80dd186d03c60488059009a004c19d80050882314c09f8a65188a0a1c0518c11169e0f3415e822b15d902460a38059009a004c19d8091028e01640268658812310ec2228c2301ba306a040c01303d60cea038c01311a90166146814701020b1c038844100260cec002843b088a023409f80590ace32b454080f10ac6191c3bd905d01221f9c63040f1813211e479c83c122260cfc1ca8da50bfa1dec43180f10c89016609f8485279a2a1c660811d0ac60164323411d8a96022632f85b08103020404480130676159c2228cb081132064040c0130eea0cea038c1470882004c6688013067610ec66b80dd088a32ca02cc77b05a61e0a002c08900b204741468081090a01c4009833b000a016408e8bcb134a10ec70581830d4a1cdc22084a5179a0f6c3538bc7065a2f4a08ac069067103c62e3845e800b01640a180f100b20474038828d0009044e36185b0800b0014009833b087611140898d950f161a943be8e0b13ae162416385d88227330c4ed8ca90d4e216c663400588820a34660800513b903c6040808982860162040c07100b204740408441011210ec1468013067605c44f28cd71c16216c35283e1275d0226009857a810301640a18059023a0454146801306764f6466e4071827e016618680f100b20f64038895f051a11045248a51108e4d2c1968a5680e303c402c83d9028e0a34524405981e204b418680710112016404089610876299c42d8152810303c4096808900b2082c0388081061a088c0d181128447382c35186ad0f0e1e146ca85d90ff9068e21d830d011201c4078801312da111434481a312c9))))) (q (q (q (ReplayFast.packedGroup 6 0x15ee2bd89f3050e0e84189814513d22594012828d134e0a444dd867f12f515ee1898481850e11941d0c4810b1231dc24a858718c2165c2bd85cb27f231f422683a110b220c22c4c4810292272c2c38c610b2e29c4175858905b631ea2cbc14509011626240858718c23bbc1468c0a8b0f0534240457b94e212041488af90af647ec2c684fe8af71e4435a92de8ae70d24983834688071cfc27b80c508060e541a441b7836e06ac3c486f91ffd132e10584ef1b2a068a25ec5cf043108ee0b2823a8943382c83f8298890709ac0fa815f073d0f362b983e085ab0b04165838885730bcc0be88708433021410c42a39b2a09ba10cc4710432120a13bc58d0995086610c8085028607aa10cc2190af60214238827705060eca13bc08508e209dc144833084ef0b3c04284710a7e0c5c0a381710552131492786b10d4a02142a693a1075239240659070843302142388689050e00ea109c2810b8a008a0dcc2af042502762c4837906e63ea204ac14d0c7a050c04e81b9012a17cc302860b04320f141d89275097908660a3828f05920b4c2de838683730fac147833a813b050c04a809d0c160f2c21c843d0829027604e80952622182c1e5842f087a054a04ec1911fd90256344814d010a050c04a8551033a066c9048303028e18f43f78663062e0a7c15d82770b66158c10c8615013a171c0dc83b307d60ec487492de837302140dc4241851e0b2210cc241054606e6147833105920cec16987970571025618181470c7a1a243f783170286053414f82d504ea064410c81b9012a1684120828f05470fac18683cd0762161c6f14241875205fc1d2816921620ae20dcc2c906ba0cec70586a320ba4b7c3fc82d2812b0c0c3448317053e09d40ce859b0e2a0c0c3448317053e09d40c8863d097616841ce82a5054605340a18629012a0da487285f70b2e152c2e0918b09421f941da83e507161c6c05690911b9606e40de9016812b1a241818317053e09d431e8191043212ec314814701da18b42d38543012a0efc0658edf03723b7204ac48d0e7e0254066409d813a0904082464586620d4c16484e5058918f634485348c77365414543a387463dec87783e48c730eec31ac28308e90bde31a820f05ee06fa31ac2ed05d205ba127c24f025918c6141849c8c4b18d431981708c270eec18e84450e820f82303c28d050e121a2fcc28d076117d614684868bdf0a1c24e45eb85220b222f1c28f0775176614183ba85af32b416d89d684770b5c11d85d704a112d625a837d06e23c3a2e8c20f050e127a2e4c27b09f516be193827a8b133ed47d8836b1f590d3e1a782910512318a2c1c437088915f614684e88af702142388483850e0f821a8c3d9051a0e22196c29104d50ac611b8305022e0b5c07c9111221a175c0bd835109b10a56137828704f9093e14683da83ef4dbc42841f1810a0ea2068c49501a105fe097895d028a0cb2097c12f131e0cb40bf899708d21a1c2e5899903ee267c9d886b50f220a346c4898b0be607c20bfc17f025e263c19686870b9611b44ce824f133e0f4414a424f9b4a0a1c3bd898d248e182c97c417f886e2662097c14d0659000e1588003049d029e0a68143251e0b3c150857b025e029c3aa817f05060fac05484e882ff0fd4054849e825f4a3c167814d0af6050c0a3812f050612741fa8e0b09221a84351412fa51e0b3c33d814d0af6050c2718147090e0c341ec83eb05121244097835d0d621a946f183cd090605fa2bdc27d050607d22b9c3dd0712139418e425382aa094a2b7c4ed09e616da2b5c287075515a62fd85d71e4208ec313829d0a9a186a2b3c20f026609ba04dc09b0b060efa246c385006e0d2a16dc48d27c1001600282da8acb00142f54085800a02122b0c0050f310f7e00283de8ab300149af4549800a4d4a2a3c005267914ee00293208a470014924451f800a2172280c005168913be0028a54898f001460144c5800a284a252c0051a050f9600283e4888f001422344a3800a349a24fc0051781127600289d0890f001460a4485800a3212240c00518f111d60028c6a88e30014650446f800a328a22fc005156d11160028ccc88830014696443b800a2e6a21cc005157910ce0028cd288630014699442f800a34d220ac0051531102e002896e880b001455243f5800a29ea1f5c00514d10f8e0028a8a87c3001466c43dd800a32ea1edc005195d0f660028b52879b001461f43c5800a31521ddc00518490ece0028c5a8763001462e43ab800a2d8a1d4c00517410e960028a40873f00145c74397800a2e1a1c4c00516e50e1e0028b3086bb0014578435b800a2b821a9c00515a90cee0028a2a867300145804337800a2c22198c005166d0cb6002899a863b00144f04319800a2852189c00513dd0c3600289c4860f001450442d3800a2ce2164c00513050b160028b1e857b0014589428b800a348213fc005140109f60028c8e84df0014662426b800a2c9212bc00517d108fe00289b0844700145f9420f800a2f42105c005155d07d60028c4883d7001456141c3800a33ea0dfc00519b5068e0028ac4830700146884171800a34e20b7c005180905a60028ba282a7001467e4141800a33aa096c005186504860028bde823b00145be40f19f123e4c1b78f8e81cb0394181908101d235742cd855c81d315f40b440e5818e) (ReplayFast.packedGroup 6 0x16c06c80d50326462c07880cb00ce05dc366806d015e153422b8141021204542eb8f9d00fa008c06f847a821311dc85f40f18a9a02961c780a481b3016c0a181450a4503560a2805b061202f400f813d0896115442b813f028613443ff85ab0b520abc0eb81dd01ce032c88980d50a46019c0e58063004603646ef862a81ab021430e847701aa019c03680af0692103423d40d5a20a0352073ce9b03a2028e096833680b7007c184805b0ffe0abc898405b817e0c2405e801f027a066c0ce918b0146016c2ff811501ce08042a280af00de12d2073c145017e04fc0a18085022e054c0e780c081af02341008022814b12d405740a38a861eec08a405b828a02fc0a1801f1e96030200fc0bd0612028c00f80fb0b86016c0579115014a0a0405f852901ae039c13892ff022a150c1a184fb232a03c2073c145017e03d407d813f0286021418484d10ffe16a40eb84d702a5035e0a28529017e02f405282810bc202bc07a80fb027e0c2406b84d10ffe166c0eb8085031a17fc0bd86bf06861074129864481af170c13892ff0e2a12e408a40a581ea03ec0a2813f0286021405e800f011a07746a4827b019a040c0a9405b803e028c05e830900b614240ee859b0b3e086c138854b0719016e00f80f501f6028c140819f067a489200fc0a3028a021405e830901ce016c8c5801f014a4adc8bd92b103ae14e49b585b1066a1dc2052c06d0a9e0e3a00fc0e700b6042406b918b0f36028c09d813f017a0c2408b81b3213e088415a801f014a15342d883b5212d0296057805b22f609ec29c84b4803f077c057805b0212035c067879b003e0294156853902ee1722052c0af0cde0294066818901e106ce05780e700b60424067918b0146166c2cf92b1055a15340788d5900b6042406b80cf0f3618ac3b984770691039e3cd8309017a007c051813b027e045c26887ff0b36167c15a81d7036602bc88a82ad038609ec06680a5096a150c28a83ef076e039a0e1c59f0b360ab488a80af03ae15340e881cb0dfa06b46d780f083670a5c051814506121ffc0eb84d10b3e04fc042854b1d060cd437c80d5883a1912051c1b301ea03ec0519115015e02f406a80cd22ce0cbc7fc87c281ab05140d980bf0146050c042885301aa03020d9c0a3028a04fc0a180bd06121e6c87881b3009e01bc0a0815683671e6c0519115015e12d409f90f1222a02bc2a1834b0f85028e2a580a30366032c288838e8367050c0a280bd0912148a051c54b03660674761854b036609c4315819d0502023405141b3861213443ff859f03ba3b0c14041578c0e18e20a0c177231204542eb8255035a484206ac309017a035412e814105420b6428392b70b36080c12a85e1050202340a9c3cd02970a4432240d5846e03520a0c309022e45bc291820323b504b6143833882570e2c08ec4fb015d02ce16c812a815f047405783db02a632cc0968cad0cea02cc540846507420504189800919621ecc2488ca8825b0474057815319660f6c23283a1015e04740968a81001232c4178814a82a702bc08e8153001232c20a9c0af023a04b454082f9092605049f08312829710640a0811d015e0b5a096c11d015e05141ed4121885a18b2057c14d0d12052c35880af0a6a050c1d08121082902be0a5878b0d120504189812d036602bc85e84ab02ae0e842e393350ac604b414782bd0a9a455431385a30b1a17cc0a98d1b0cad055e141812c8297050418986a50296382c096414b8d12050418985351b0a0862090c12121cd05060a4811d028e0f6a08ec157028204740a584190d0e0a441438b1727f2153431641bb8aea16642d94157890204720a0c009028204740a4868720d2055c148915b04ee2c520abc313092604741768291050e0e8409184ab0d46158c3c38156828304740a2814906262a6c08e868709560a442b1928d1445047608e81530af60a3408c812c824312440a0411d83760c3c0008287049e0a441d082bd056202fc08e812106fe05020ddc415050e0e841878141004a048412782910cfe0af20d9c0850385052e0a981b306260dac0dd8c3707ee0e840a58287196506ee1a781ba86d70dac67c434f83660c4c0a58152836733e40d98cff069e0dae21b8cf4869f054c7778c37269606ee1468cb28367054c0d9814d196506ce67c815303660d543bd905d276212c20d9c1530ac61a1c9468291162d055e23286870fba16cc8f58b1681e711349f640d1892a1f4a004c0f30c7e0864777867d029a06cc0a480d1028a041c00485b30ca615e42bf84d5068a03b41a7815701963b6a0d9c63f01e6086400484fe82af06ec7b640f186d603c2079c0f3010a11b4004867d0952115426785cd02ad05660a2808481e7002433e85b28013002404240c181820a442f140c1866e0a341ae40a387ce3a0a004c67d001211b405180c10c9203cc31640c18cfa002431740a38cfa16dc004c54d0b4e03042c3867d08da424c14e829f0c3e09148e5853909d6174c01385530a96135425480a30ea205640688f791dde471c88f84990c7e03b40838f6903661f0c0568f6f00123daa0d9ceef01da16240d98f6686d70dbc7c8836b1f150dbe1b98596813b02747da8fab06de3eba2cbc3791f0d16265888437161d157e2af886c8b0f177438645298a7218242cf819d0a5115ee14383a086270c4c2bd814d13ad)) (q (ReplayFast.packedGroup 6 0x8fc06a84b30619035609386308153049c24e80a9061a08cc06a817f05de021426286330286152420582c30d6204a2054c64f0286102c2a480d502fe0754093849d05de0214262825d0c660c0418c924f0d621acc14d86d504fe02a42ca826123010356085812701a904a6099827e824f0bec3448809061a173c0a18095081608fc13f824105ea02a409986b10d661df436a928d0a9a05fc0ea830d001213142b1864b0532060418382110b46165418c4123844a057c024410d85060a3c19c40cf892a4f2a056d3e3021a106a03cc17d0fe501c609190bd0d46171c3c387010c55013e780812f1df9012e78081dd1dfd0126778829703660e047e583851f9e14140568f9b1eea07dc02780cf0e0a1c940fe83fb223243140248f751f36033c0d98297070a3f3c05683811f9614140fb87050e4a07f41fd91190252049c027803700e244b48b387070e9e1cbc011832900ee096411b825109ee14dc1ce91a104ee155c1098fd50a1e12bc2dc9261036206da024cf751f36033c0d98297070a3f3c05683811f9614140fb87050e4a07f41fd9119024e00dc02780230a26387402580491f723d0c09b807904ca42920fbc0ad00ee0a5c0fb83c901923d0a0d9cfc90192032c7a18f2300ee0a5c37f81b31f960e0c7e740ad883202b214bc2971f96077403b42a5892a42ea14bc077025e074c7e484ad1f9d0a16079815c84ef3f441e383de82b7189c23b8f4c82171a2425985cf02b6053420f82770d1220240a385cf029a12f417284e3021611bc2f8849c821712cc3448809028e173c20f814d097a0b94271810a83c318bc31681e10b69042e3cb93e1021509de1fa82890675042e14482c880ff0b34938864280d3117c03f8a3d029225ac034828480ff09dc03f8abb08be05345438aab091e002455c82ed029225ac08582ad14a208ac5138287008a29dc3c3914306b10a160a68a8680ff117c0a6807f150d09de22f814d052e2a1a085c069147a002411382ac80ff117c23282a480d301a414b8ab904ee29dc03f87850dea0d542e38563050a2454513407f8d5a373c142807f02150ab655c82ad147a0bb43e592ac855b2ae416082ed055a29444028aaa855b2ae4176828d0a4a183c8948a64854b0a1c53b4297851a299213bcab9063e0a445134273a07e075c819425f85220cea12ec2cd059605fa129c16909ca060a127c5eb010a4db400e82f706221ba43c3824f098e18ec0b8424fa6da17a2126c01d041e06fc18e80850076164c1374239885e068c8fb816e84430dfc13e421ba356084c20d41e18b7e0782109c51d0189082601b8572815711a4055420186d20f920fec369088d07de1b490fe815f0dec05741f387ae02ba0f4c43d015d078e1ba80ae83bb0dc405741d786da02ba0e9c37d015d05de339817680c319dc03041cf846e4f120e1c305042506d6339856880270c0c00941b386f20e8a0cfcff903ed066e264842680070a94001418d89da12320c4c2cb03c505de185844e82a701ec1044151816213620a5c4ed08a5006600c81b482830c9c89b4109821219d424d84a902120fa424d8603089a20c4214805d0bb63fba097c377015d04b61f1826f08ea0c7424887b2823f0ecc042828d07c1045614683ea822741742b383e28213093424d81e902120eec19286348213093408482590c0d042612683d10be903f67f0822281ef04cc135820d073d03c62b2850104520d4a073c2870909037e2f2845c81b345241f6888a81af110c05740d5893a0a0c18640bd8842108c1da409d80220064037408f8ae20e440574069a38e0212033c151025d018604a913b1fda1e4c3d3405b9fde044a020c5ab2362029200fc6f92789006e18480bd028a050c00d9293253a03f407b801f065e199c12f8522803f006c05e8309253a03dc07e9293008202bc2a5801f0196040c0f980a525ae0f4c86a862b04e602fc9094041817a051400d8309253a03f41b483fd2526086409f8143010a148c0bb854d0082033403387a503ba01f41cc821b0382016c12e80e901b2181c446861280b70f34143849d0756139424240418196074c1b0812a803f1224066806907a5006e18480bd003e04f442b813f02860514042805b01aa0334020825d01be167c04780bf0036004400c8061013a01bc2a590e51f3a189c932818b02950276987854d03f901860668db70c5d006e05e8309003e04f422b80d509a6016c020825d01be166c0668117033e0d7c04e800d00c2495415780d7003611ca06bc0df0b3e3e7405fc5e50bae045204ec0230bc200cc033865504060952047c0df019a10cc047854d251a097c24480630b0602bc1af8239013a035c84b408f8866033404792650b06077411c819f0009023e2cd82370f7621ac0c24041828a02f406a80cd00b60c2400f813d08aa050c073843307760a0c21b8475088a02fc02082b90d3a023c05640e7828a039c05f860681cf05140a180c081ab016c0a181450196035407340418baa0102073c0c10a9a212c94640d58196016c18480bd003e04f422a885702860514042825d01be166c2cf80e70a46047c946811501aa3dda073d27f1e96462c0bd85430ade04aa06fc2210b6a0abc150854d0a72150c08a85d70c3503562d391971b1a0ee4095918b01cd016e0a2805b028603540ab40d98fea427a06ac309017a051400f813d10ae) (ReplayFast.packedGroup 6 0x22c051858d005e165429181ab00da39bc2a782310ac61b7c36e871f0e9a48e43ab9085014a0ca427980b1017a036c1aa80b30151036e3bd8781026e114205ec56300be0f7410080bd1f6902ce398864707120b1c11a83ba8147001c04cc00307c6456c0df408d8e620e22003c13d013e01f404680070145023611582290ad6018e3ae85d0800f01f409e80070ad6025c8c88156800f0a54094848f027a022c03a806301ce1cc43bd87870a9a001c32d4063813e089c2e8813f00f9008e0468479013210fc05980db00c6008a09fc157011a11e404c80b3017603340318522827b0a54094856300ea123c04593450ef64174001828702620fd209dc6b10efa4d1204fc2950a46022c04f82c1058e0b5416683bb046a02a204fc5230a9a04a424780750116000c04f847507c604ec3bd908b0cb61634123413b80060f8c93e8474813f04a400181f5091e01d4001809e826f123c82e87870f3d047e0b4873103050476006910e822317fc2eb86288117021401d81710516022c001808503d60a1c1488471004a0cc433f84c68117021408f407d8006053a03ac00300f9008e0e8816b0045000e00182190036047403a8367014a092c2d88563027e12ac05440758116047403a81430396059400181ef0252086416a801b05ee18cc09f80a9022204dc1078475071209bc01781d51b2a1e2c3c7878705361b54149825a826f0a1c001801b093e08841d54129837e0a1c237408b8286022a08ec143000615342914075828601d208bd1c5260616da05ac10305d60ba417380b51ab247bc1fa41038ab2000c29d407986c601e207fc157051a000c1f540fb8abe07ea011c193004503d68a58619216503c60ee812f1e0d03ae6b081d31ac9038e24987b281731f3c0f040b589de000c24f4093844a0d72048c1430749022e001852280fb151c2ac83e280eb000c0ab403f833e025c07180e9069100be0df826f0b2a083a005c283093d000e986814300061ebc0048625005e00fc03a801b00fa04fc05481110116024421d81690a3e14041cb848b026e0e4c2ca8d950f161e3c352877d045e1a34348800a8123089c272825681170ea411384c680fb006c17b803f027e204c0544075803601d4004803f000604fc09b802f0b7601f42a6808b046e10d40b591d501720cbc26b8023216e062c0c78154811700fc01783510afa0dfc2fc407d86a60d6c1bf82d280eb00fc09f802f035603c412780c0807f04fc01f83bb0036093201fc1bf0152382c351878700360a8c107402f8012000c17f801b027e02a40178563007e01c61dd87d907c100fe004828d07620ecc2749345007e04a2017c00305fe00bc04981f902ce0302017c01b00060bfc182802f01f603d41408161020602e403e81f903f603341cc8075053e16c42d286090a0500be182802f016a022c09e8457111d00be00182ff0182000c3d7854d005e074403181c2805f462c052806d08c615b2001c143000604fc0ac863f0c26019400d813f00060564054863f051a35fc2b084e90d4a1ab42c986eb0f0a04a43268090800701940a1801b05ee000c11b8159027e02a41668305022e01c401780fb01d6431c30485ff01fe1f2c19080f1062103fe886815081d71e843bf81c90b6100be0a18003003608dc09f830524fe3e7c017926725ce3b6a038c3050f59000e40f806500360c140018f9f24fe06640ac863f23161534075816b027e02a41668887014a1874064806d03820d5c09e82550896115c23f8213077a0f34038825281d7032c0524003846e475409f81590c7e0c1408b80ff01ea15340b580b9027615340b580eb2312008c00180cb065e0d340474003a31213e42a6816b046e12243b7834b023a000c85b83bf0a4e062c23190c6800711f4001839902f6162c31590c707fe16c2001c00307f206b403e4213a3ae444c3bb415982b21104109881f086e10c2109c1590286047a0fac28707e903be06b81e909450196077806503ea19cc0da85b30b6e16741ea41f581de046407780650ce606d40bb880f0a4505de339854d0b0a16d43e78413063505d60bb855b05bd03be03280ed028e04240f780ef23de43d42c68321022a0a341ec81f509d2084c3ac40ef81da051c0ab40ed83de053c0ba81090cf603b40f781071ee10196170867300ca03bc0ab841f0a4503be03280a681ab0c6c438406580ca042418a832080cb19cc18780d50f520074192844b080203bc0f78109225e0f3c87a859905e6019401341ef8ce6050c00d813f01aa07bc2a184090b3a055c2f68522842713a411383d8842305a4169815f076107f634f8273025e077481541f7a032075c80e41b39e12075c7864017896e06cc00b90b2813f435c04f41b78c820a441438976836712e419f839a81f3025407c41b18bce4cd20c0c33b04d60b4c012835a8243112c226812082ff03c41078389044a0cda09bc12901aa02a415f828b00620e7c176814f0036088c11385e8825302a41458129063e0cb2094c28d03e9049e1d8831f05a503e600d814e81ab4c340a740a98252006c11f827f010a131406a817f01520c7409b83191b2a1e2c3be8181024e0c3421280f8830302a42f7831c81ab02a418e80d5063204a400d823f06fe09fa06ac127061a035408c849c826f0354986849c825302a40a7412781520a3418e40d581520a1c18e40a98152))) (q (q (ReplayFast.packedGroup 6 0xbe00280c1000e001405080950432051c0548025005e010e1448486805f001404a810c804b000c19d833901c60b4a009c0070142001400980250045004e0038013014202540178237008601b405b80bb01f20b6426d4043805e001c05080950116000c1f181bf08660be402182db0151010e04a83f70b0500be04a80308027001c050802f0086008c25980128087001c022859b000a025410180c0805f00bc04a8042808b16cc31185b08087090c018c005018100be002810c804b12cc08680138046000c344848707d60ec41e280830b1a0c8c0f44007800e00140ba80230d12051c05482fd0432158c97982a10e26169c020862e800f02548f7808b000e00c42b18005268a000c3bd8da504bd001e04a91ef0116158c0df8007004a004c1c44025812a010c3d480448027000c1f182cb013d001e04a91ef037e000c1f18007033a022c2dd818702aa0e2426e83dc800f001c304859f0aa1001e1818025005e004c003860b0aa100be2a185a70b01001e1818025002608740038e8706c500962ff932c8027163404a91ef0116158c0028003030e05f416a84f5083a0cec42082d2800f0d7c18180050006087410f81b90b5e0292002c54d000a001c01283cb03360644009835f039614a427a8078804b0094187802f011600c400380050ac6153403e860900fe01c46d2877b27b6440a038c30f006201d4038407f800e01f40cc8025061e00bc0458031000a158c00190d30afa026c08a407d804a0c3c017808b006200142b1807d030e08ec2be809b0006045203ec025061e00bc0458031000a158c038807502764b7a03ac003074a089c2774071861e022c001929f0dd241743c392df099500be003854d0b460192003c025061e001400381570ce601f42a68585108606d40bb4025800a00940178071004601940bb85fb1e4d01c60178025043200142b1854d028e14fc25986890152104c2da87cf0b1a017c31385fd1afe1a943c586b1000608e496f83f5258210e202fc2190083171c03f402f804a086400285630a9a00bc344814701520b34020805f0c4e171c321877b0f0641743498e0b00d1017e2a686890f9e16d4002851d00be009c278817280d3000c1d88487249e0faa02fc6890a9a4372020c00500ca4a3c0bb829f0bf64bfa017c157004b00142b18085004a02a4017804100e200142a680950b9e1a2432585b50f9e066413186270c0a1692020c02f004a1534261819b0b7603b40208886808b02a4042803b088a12841dd4041810a1a24309402f804a02a40018085023200bc0cd811125061a24219803b07c60bdc16d402f846e010402290fb005d01160128003059e053a020c119000a158c001808502da00bc15d82cf00760f8c04f81be805f08dc01280a9000a158c02f8003010a04d401d802f1afe044c351402f860645bc0c24025800a158c02f854d004a08dc16c802f0606066c0c8916f1c9a0612017c085028e00ec012823505aa04640df800307c600142b18841028e009408c802e804b051c002854d004a10cc21b84450b46026401781910f52192a012c147002604240464005a51a1a243398023000a01040df800307c6004c107802504dd010694686890ce6008c0028013011615342d8858d000602d401880750416123c32d87870082011408a40138c16004c0c8935d047a13842c74041a51a19cc34480310a9a16c403a80030416008c2779157008201a203ad28d0ce61a242a685b10b1a00c43dc806c80d30dfc1d2404580060112002d28d0d1219cc2a685b10b1a026405a80311a36196c3c380050046022c001915b087201a4022c0a9063e01141d2406980061a243398023046e3f1421b806880db01d40184041812e0b7407484df01f5001694686890ce6008c2a685b10b1a010403680050062456c07f4041a48a0102059c0e5017a000c0ea80db0166378c0f686a3044a1b4c07b833a81cb0a241a940bd817a4ba412b40db8d621acc35286d51bc6083416240bf80060fd41d5849f04fa0aac19c40bd800603f427740b38006101409984a4814702141d98331024607c2046c003009901f629e8600806300c414882d28063008c018807d02de0c0c00181a30f2e022c081819101ca05a42fc823724fe04c4358905d0a9a004c3be804503a2047c05491b3087d01f600181a30116008c14882d300fa05a414683b1024e065c054407d8786022a03ac07d0046000c03a808d041613bc1bf83a501fe0a440cb833a811b456c03a808d0115027e9d58646813736449a2408d8b1a1e5c1608103011a16c42b186950c8d0236001854d01130a440c0407580fa01d401187df0606023406082d9046e0acc05f92a50c360222046d35d261e09a48b14075804601f4181800300ea167c2cd80ff052202fc16c8237067609440b6855c80eb000c90c825e80c744149bd84b7097216942d8403f86a60d6c169840704d5008e001800708ea06fc1f1802324e610ca011c523000e06fc00183e32756028c03a8003000e0f8c0df809f052a022c011803f07ba07cc39880b3075e0e242b18062807f153404d808c8047153405180750006001c1f181bf08ea0a54045803f004a174401185d8811b000c1f1847505aa0e2432380250ac617442d880230b1a0eec1198188807f0f7401f808c8147001c001812d011501d6003800307c606fc04f829500ea) (ReplayFast.packedGroup 6 0x15441e8403002a01a2013c017014a13b406380130ea20d2c012802d0cd60f0400e807d072a145c89f80c507e6009a016c089002d00ae2d585a722260122014c0512331005e014802b019600b400b4029805206ac026852b011a00cc09781d7007e00d401c80dc806b023403f88531f1d00ce026808d0196024c0148007002600d40d5808d013a00fc03180330086184402585e700ea0064037403383d2035c6848d1508c207cc7c44029809a004c014812f03ba00cc0158035011a3ea401cc54d012100d6046803f0a9a018c03f809d00da49da019c029005b04bc065808d005a0174774402d8d860132014c0290196005e026808d0a32001c00b80390eca0d949738f6c805300ac04280291e6e075c79a402b809a00ac066803921c500a6026802b019a00a40288463038a01dc3d0806f03ca07fc019822d0db61aec43b8f8880570134064808d00721502014c04d01ae033401690091ebe00d4014802b00ee071c0294035840a011c01a807703ca079c0e690330b4e40d201ac1c7006a014e13d8faa805b01340eb802d00ee071c01a869f04f63eba016c02d009a07947a884e70d7a1b0436e86fb045a0ccc10383a70b4e07f2026c08f00f2014c7f7803f0b6900e601f8039002e146431486cf0d3e001c76d92e7216500e630f86231fb2018200bd3d100ae188c026400fa1523db2006c00d023a1b0a006c0390d0600041f68045008603ac23380170692114c006800e80731d441a28039068e12dc29780a4812700941df83bd0b5a115c0184091802616ba046c0f1036501e604681d300f1023604681dd025e40a2046d03103ae40f203cc1e3015e409a007c04300f203ac007810e8117009408d9074810f13c405c40598102021c02c4089808a16b402b8049081d021604281dd025e404a042d01b03ae4052001c21b0005020e104800281034fc4001407f850a000a03ec15d000501e6055800280eb46ac0014071854a000a036c0cf000501a6056800280cf2084001406589fe000a031c0f300050186068800280bf1b2c00140598e52000a02bc74b0005013e0d38002809b12fc001404ba7de000a024cd690005011624a8002808711a40014041892e000a01fc687000500c62548002805f129c001402588d6000a011c003092a1d2c31080d8803f0534001401d8a16000a009c1450005002e001860d1001001e0a48002800b465c2d490dc8007002c00280c10026002c001802300ca19cc0dd82f303423c9c06a4003800e0074003800b000a000c044804c8027002c0038005000605fc00980250046022c17b82d5006200bc305803f003e085402080a527d214842d885630c56171c32190650099010630582370a7209243d0805727d23fd40d880cd0c6e0494296401f846e105c20e87610a960a747dd801f10a6013a01fc60b046e00fc02087611d360a7406f9104805f00c40058007004a00140bf802f007e01040318e9a80831be42a58db7009d00fe37c8215007e04ac792800d0f4100fe0d29104805f00c40058007000a05fc0018049037a00bc7818fa523663e0a017c007000a00fc10a800b02fe152c017804a807f0014005800702fe012401881af083a00bc77b40318016001c012800500060cdc01f833a805f001400580070026009401182370006152c29c90e327d200bc018861f048a010414e81ce8083002c003800502fe07da018c255236614c2017c6210c461432012c013000a002c003817f000619cc08482b70891004e018800b800a002c03080a680171a24002800b0b6616d42b18013028e042c16788090a6a02a415382190082186a009c0250026173c14780428027001c042802f008a131c0b782f90926004a022c689001616d42a1800502f2009401780450d12002c2da8543000a05e4051802f02d2124c0a38066808b0894091804907621334241402f80060fac00384ef004a1a2400585b50a8600140bc81230121009600282d300060cec17c8493000a000c19d80850662004e0a393e10151002e00980450d1200140a380a90016042c1678809054e00942a5861b0bce03ba012c0050b6e056c2b1805e80171a240a380a9000e001402291cb0432009400582d1062e0aa402c802f0b6d002e00280450432051c0548025000e472c2c6800b0aa901160098689000e001400182fb0b9e14d40a380a9008a468c1938141022e01b4038854b0b5e01a2038c0a9000e0014001855506760e1c1ad821706b901b600380850752024428084c100cd01a676f8005000602140348edd010208440af82f909824f841984069800e001404984e8808b0bec09a80450c12051c34485350efe4fa413880191db5011614f86370f2609d2009c007000a004c17d81350c160a7c31b827502021dfa009c6890026158c2d38045028e09b4054805f0c4d011600985570d120214022810b1012162c3b884f5113d011600985a7000e00148e58219028e02a4012802f883a4bf474d40138b1a1a2400285b7002600bc0a3800b05a20eb4448400b800a447c005402f8432001c0028147021602a405980be80271a242db85390a86439400280132506042c1678809004e0a9c30d801f0c3e04848274013828e1a2400284bb0c2e002e0548219000e0014012800b051e0f62005c00b09d2121c0ed80688017048c0054007800e02840018013005e12cc01180e1029d)) (q (ReplayFast.packedGroup 4 0x340228007002e002c01b801b002210ac009806f0002008c1b081ca8047011421580370116016441e90a48023002c00b8037000e006c1a5832b096e0052006c007002e002c01b8011001a006e1f680d2801b005c005803700a201bc0068191003600448528195002b458403e4011802e002c0338082801b005c0058045001a020c065801107da452c0d44011808a00dc1a591d7096e19ac8b081a8801b002c00b803700a2001c006832b01a601f407a878c801b002c00b803700a201bc02283ed00e606a40cc91608017005c00580cd007a001c006834b0dc612dc05290b325ce017476d400d801a00549e8803f0021005600b800b019a00348be80a51ef216c2006c0170016033402283ed0046000405280eb076e0032005c00b0a66005c033800c801f145c062400b802e02942768013002a002c1a58327004d002e06380a5002e004c00a800f005600b4013810709fa154428d85bb001500b602180c7014a005c0098015001e00ac28b802700aa041c897810509fa0c0c13883f1043a10440ef80c4804f3bb40ee8eea80233c440ee8f14801f029427683490296004400781dd1dc5005600b80a509da031c0098045004e010c027808107da145c02a80b100d6119c03d80c3002a00441a0913f027209c40a94015808a010c1f6846700f6) (q (ReplayFast.packedGroup 3 0xe00b800b006e475c0038001001201bc0488051001e000c002c0050c59000e0018278801f00242da40038aae147400185a50dc20062006c03f009100260058009002e36cc01285a70b5600340184009802e002c01b8029019200fc0108017001606346d9803f03b2001c03285bb0b66158c01b80290192087c004801f036e12ac2c8803a801b032c88940018016005c022800d1b660634009842b07da058c0008071004603649d18395001d003600b800b006e003400880830196006c7f2834b23ae072c25b866b04f6005200dc045002e002c00880830002009421583ed02c6119c1da83950b62016c001801c8023) (ReplayFast.packedGroup 2 0x401f90e50a96021c02f4001802e002c0048001108a00fc2db4001801a00bc004862d0002003422a8041005e002c06591130006005c01b91d709e6116c22c8007003e0024317817b0bbe179c2bb855b05c6099c3254001801a00bc00485b50002002c0068041005e032c88980090009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31758 : (runProg 6 (evenMask 217) (s31758,get4 s31758 0) p31758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h56 h64 h72 h76 h80 h88 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4214,(R (R Z7570 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z1149,(R Z5167 u103 103),Z1149,Z1149⟩,⟨(R (R Z2161 u10 10) u46 46),Z5576,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u124 Z3030 124),(R Z6244 u11 11),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z256,Z4400,Z256,Z256⟩,⟨(R u28 Z1415 28),Z5258,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2383 45),Z5673,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3303 124),(R Z6540 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z558,Z4563,Z558,Z558⟩,⟨(R u93 Z1583 93),Z5358,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R Z5789 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,(R (R (R Z6821 u4 4) u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z936,Z5082,Z936,Z936⟩,⟨Z1848,(R Z5473 u103 103),Z1848,Z1848⟩,⟨(R u120 Z2775 120),(R Z6036 u10 10),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3877,(R (R Z7226 u10 10) u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4260,(R (R Z7663 u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),Z5197,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2230,Z5601,Z2230,Z2230⟩,⟨(R u124 Z3083 124),Z6362,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z292,Z4450,Z292,Z292⟩,⟨(R u93 Z1486 93),Z5278,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2433 u103 103),Z5700,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3390,Z6588,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),Z4615,(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5389,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R Z5830 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,Z6946,Z3710,Z3710⟩⟩,⟨⟨Z983,Z5102,Z983,Z983⟩,⟨Z1936,Z5501,Z1936,Z1936⟩,⟨(R u120 Z2822 120),Z6082,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z4136,(R (R Z7312 u11 11) u104 104),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4296,(R Z7773 u104 104),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5623,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6414,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z343,Z4495,Z343,Z343⟩,⟨(R u29 Z1504 29),Z5302,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R Z5725 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z806 80),Z4655,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1756,(R Z5423 u103 103),Z1756,Z1756⟩,⟨(R u124 Z2663 124),(R Z5956 u4 4),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3767,Z7082,Z3767,Z3767⟩⟩,⟨⟨Z1018,Z5120,Z1018,Z1018⟩,⟨(R Z1974 u104 104),Z5527,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2927 113),Z6132,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4159 u103 103),Z7495,(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨Z139,Z4352,Z139,Z139⟩,⟨Z1375,Z5238,Z1375,Z1375⟩,⟨(R u109 Z2324 109),Z5653,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,(R Z6460 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z502,Z4530,Z502,Z502⟩,⟨(R u93 Z1536 93),Z5335,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z5754,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3551,(R (R Z6754 u4 4) u10 10),Z3551,Z3551⟩⟩,⟨⟨Z906,Z5060,Z906,Z906⟩,⟨(R Z1813 u103 103),Z5448,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,(R (R Z5998 u4 4) u104 104),Z2731,Z2731⟩,⟨Z3824,(R Z7148 u104 104),Z3824,Z3824⟩⟩,⟨⟨Z1095,Z5143,Z1095,Z1095⟩,⟨(R (R Z2053 u8 8) u56 56),Z5549,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z2985 124),(R Z6184 u10 10),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4189,(R Z7531 u104 104),Z4189,Z4189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4224 u103 103),(R Z7589 u104 104),(R u1 Z11 1)⟩,⟨Z1158,Z5173,Z1158,Z1158⟩,⟨Z2181,Z5587,Z2181,Z2181⟩,⟨(R u124 Z3034 124),(R Z6260 u11 11),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z275 72),Z4419,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5262,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2393 45),Z5679,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6552,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4572,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),Z5368,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z5796,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3651,(R (R Z6840 u4 4) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z958,Z5088,Z958,Z958⟩,⟨(R (R Z1866 u104 104) u108 108),Z5480,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2780,Z6050,Z2780,Z2780⟩,⟨Z3881,(R (R Z7249 u10 10) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,Z4268,Z7735,Z35⟩,⟨Z1206,Z5202,Z1206,Z1206⟩,⟨(R Z2236 u108 108),Z5607,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6370 u104 104),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z320,Z4463,Z320,Z320⟩,⟨(R u93 Z1490 93),Z5284,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5709 u103 103),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3455,(R Z6606 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u80 Z710 80),(R Z4626 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1712,(R Z5396 u103 103),Z1712,Z1712⟩,⟨Z2626,Z5841,Z2626,Z2626⟩,⟨Z3735,(R Z6951 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z988,Z5106,Z988,Z988⟩,⟨(R Z1945 u46 46),Z5511,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2868 120),Z6092,(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z4142,(R Z7353 u11 11),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,(R (R Z7807 u64 64) u104 104),(R u1 Z101 1)⟩,⟨Z1350,Z5224,Z1350,Z1350⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5627 u103 103),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3202,Z6426,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4510,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1508 29),Z5313,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R Z5731 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z6668,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4687,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1761,Z5431,Z1761,Z1761⟩,⟨(R u124 Z2669 124),(R (R Z5966 u4 4) u11 11),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3793,(R Z7087 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5127,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1984,Z5533,Z1984,Z1984⟩,⟨Z2952,(R Z6140 u104 104),Z2952,Z2952⟩,⟨Z4164,(R Z7502 u88 88),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4368,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨(R u109 Z2356 109),Z5657,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R Z6472 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z506 u76 76),Z4535,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1555 29),Z5342,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R Z5762 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R (R Z6769 u4 4) u11 11),Z3614,Z3614⟩⟩,⟨⟨Z922,(R Z5065 u103 103),Z922,Z922⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨Z2751,(R Z6010 u4 4),Z2751,Z2751⟩,⟨Z3845,(R (R (R Z7176 u10 10) u11 11) u88 88),Z3845,Z3845⟩⟩,⟨⟨Z1111,(R Z5149 u103 103),Z1111,Z1111⟩,⟨(R u45 Z2095 45),Z5554,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2989,(R Z6200 u10 10),Z2989,Z2989⟩,⟨Z4195,Z7537,Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4235,(R Z7629 u64 64),(R u65 Z21 65)⟩,⟨Z1174,Z5182,Z1174,Z1174⟩,⟨(R Z2185 u108 108),Z5591,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3041,(R Z6276 u11 11),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z284 72),Z4429,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5268,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2397 45),(R Z5685 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,(R Z6568 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4587,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5376,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),Z5810,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,(R (R Z6855 u4 4) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z967,Z5092,Z967,Z967⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5486 u103 103),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2802,Z6062,Z2802,Z2802⟩,⟨Z3885,(R Z7259 u10 10),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4278,(R Z7742 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5208,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2240 u108 108),Z5611,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3105,Z6384,Z3105,Z3105⟩⟩,⟨⟨(R Z324 u8 8),Z4469,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1495 93),(R Z5290 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2495 49),Z5715,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,(R Z6614 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z4642 u103 103),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1736,Z5403,Z1736,Z1736⟩,⟨(R Z2651 u56 56),Z5852,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3741,(R (R Z6981 u64 64) u88 88),Z3741,Z3741⟩⟩,⟨⟨Z993,Z5110,Z993,Z993⟩,⟨Z1956,Z5516,Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6108 u11 11),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨Z4147,(R Z7364 u11 11),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4326,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1355 u92 92),Z5228,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),Z5633,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,Z6434,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),Z4519,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),(R Z5319 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z5737,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,Z6680,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4703,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z5437,Z1782,Z1782⟩,⟨(R u124 Z2674 124),(R Z5978 u4 4),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3800,Z7093,Z3800,Z3800⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5133,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1999,Z5537,Z1999,Z1999⟩,⟨(R Z2970 u60 60),Z6154,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4171,(R Z7508 u88 88),Z4171,Z4171⟩⟩⟩,⟨⟨⟨Z194,Z4378,Z194,Z194⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨(R u109 Z2360 109),Z5663,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3294,(R Z6480 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z510,Z4548,Z510,Z510⟩,⟨(R u29 Z1565 29),Z5347,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),Z5768,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R (R Z6794 u4 4) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z926,Z5071,Z926,Z926⟩,⟨(R u44 Z1823 44),Z5458,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2762 120),(R Z6018 u4 4),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3855,(R (R (R Z7187 u10 10) u11 11) u64 64),Z3855,Z3855⟩⟩,⟨⟨Z1139,Z5155,Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R Z5560 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R Z6216 u10 10),Z2997,Z2997⟩,⟨Z4202,(R Z7542 u104 104),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4251,(R (R Z7651 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z1193,Z5193,Z1193,Z1193⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨Z3045,(R (R Z6292 u11 11) u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z288 72),(R Z4440 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1475 29),Z5272,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2412 109),Z5692,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,Z6580,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4595,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5382 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R Z5822 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3689,(R (R Z6901 u10 10) u11 11),Z3689,Z3689⟩⟩,⟨⟨Z971,Z5096,Z971,Z971⟩,⟨(R u109 Z1917 109),Z5493,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2815 120),(R Z6070 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z4126,(R Z7307 u11 11),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4286,(R Z7746 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2247 44),(R Z5617 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6402 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z331 72),Z4476,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1499 93),Z5296,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z5719,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R (R Z6625 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z756 80),(R Z4648 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1751,Z5411,Z1751,Z1751⟩,⟨(R u124 (R u120 Z2659 120) 124),Z5868,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3762,(R Z7008 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R u28 Z1000 28),Z5116,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1969,Z5523,Z1969,Z1969⟩,⟨Z2893,Z6120,Z2893,Z2893⟩,⟨Z4152,(R Z7489 u88 88),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4336,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z5642,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),(R Z6448 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z455,(R Z4523 u103 103),Z455,Z455⟩,⟨(R u93 Z1532 93),Z5330,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z5745,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,(R Z6712 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4731,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R Z5990 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3817,(R (R Z7110 u88 88) u104 104),Z3817,Z3817⟩⟩,⟨⟨(R u93 Z1076 93),Z5139,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2032,(R Z5543 u103 103),Z2032,Z2032⟩,⟨Z2978,(R (R Z6170 u10 10) u11 11),Z2978,Z2978⟩,⟨Z4184,Z7522,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4388,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1410 u92 92),Z5252,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2364 109),Z5667,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3298 120),(R (R Z6492 u64 64) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z554,Z4555,Z554,Z554⟩,⟨(R u29 Z1569 29),Z5353,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),Z5778,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R Z6812 u4 4),Z3637,Z3637⟩⟩,⟨⟨Z931,Z5077,Z931,Z931⟩,⟨Z1830,Z5464,Z1830,Z1830⟩,⟨(R u120 Z2771 120),(R (R Z6028 u4 4) u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3868,(R (R Z7207 u10 10) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R Z1144 u88 88),Z5163,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2133,Z5566,Z2133,Z2133⟩,⟨(R Z3023 u60 60),(R Z6228 u10 10),(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨Z4208,Z7553,Z4208,Z4208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4215,(R Z7572 u88 88),(R u1 Z4 1)⟩,⟨Z1153,(R Z5170 u103 103),Z1153,Z1153⟩,⟨Z2170,Z5579,Z2170,Z2170⟩,⟨(R u124 Z3031 124),(R (R Z6246 u11 11) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z265,Z4403,Z265,Z265⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5259,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2384 45),Z5674,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u120 Z3304 120),Z6546,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4564,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),Z5363,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R Z5791 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,(R (R Z6823 u4 4) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z941,Z5083,Z941,Z941⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨(R u120 Z2776 120),(R Z6040 u11 11),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3878,(R (R Z7232 u10 10) u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4262,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5198,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2233,Z5602,Z2233,Z2233⟩,⟨(R u124 Z3089 124),Z6364,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z293,Z4451,Z293,Z293⟩,⟨(R u93 Z1487 93),Z5279,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z5701,Z2435,Z2435⟩,⟨Z3451,Z6592,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),Z4618,(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5391 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R Z5831 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3719,(R Z6947 u88 88),Z3719,Z3719⟩⟩,⟨⟨Z984,Z5103,Z984,Z984⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨Z2831,Z6084,Z2831,Z2831⟩,⟨Z4138,(R Z7314 u11 11),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R Z7774 u104 104),(R u65 Z71 65)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5624,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z3180 u64 64),Z6416,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4496,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1505 29),Z5305,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R Z5726 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z6658,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4667,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1758,Z5425,Z1758,Z1758⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z5958 u4 4),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3771,(R Z7083 u88 88),Z3771,Z3771⟩⟩,⟨⟨Z1019,Z5121,Z1019,Z1019⟩,⟨Z1975,Z5530,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z6134,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4160 u103 103),Z7496,(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4362,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1386 u11 11),(R Z5239 u103 103),(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R u109 Z2325 109),Z5654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,(R (R Z6462 u88 88) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z503,Z4531,Z503,Z503⟩,⟨Z1552,Z5338,Z1552,Z1552⟩,⟨(R u49 Z2530 49),Z5755,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R (R Z6755 u4 4) u10 10),Z3575,Z3575⟩⟩,⟨⟨Z907,Z5062,Z907,Z907⟩,⟨(R Z1814 u103 103),Z5449,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R (R Z6000 u4 4) u104 104),Z2734,Z2734⟩,⟨Z3825,(R (R Z7151 u64 64) u104 104),Z3825,Z3825⟩⟩,⟨⟨Z1099,Z5146,Z1099,Z1099⟩,⟨(R (R Z2055 u8 8) u56 56),Z5550,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u124 Z2986 124),(R (R Z6186 u10 10) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4190,Z7533,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,(R Z7608 u104 104),(R u1 Z18 1)⟩,⟨Z1167,Z5176,Z1167,Z1167⟩,⟨Z2182,Z5588,Z2182,Z2182⟩,⟨(R u124 Z3035 124),(R (R Z6262 u11 11) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4422,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1424 28),Z5263,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2394 45),(R Z5680 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,Z6554,Z3318,Z3318⟩⟩,⟨⟨(R Z563 u76 76),Z4583,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1594 93),Z5373,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z5801,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3652,(R Z6842 u4 4),Z3652,Z3652⟩⟩,⟨⟨Z959,Z5089,Z959,Z959⟩,⟨(R Z1867 u104 104),(R Z5481 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2785,Z6052,Z2785,Z2785⟩,⟨Z3882,(R Z7251 u10 10),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4270,Z7736,(R u1 Z41 1)⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨(R Z2237 u108 108),Z5608,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6372 u104 104),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4464,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1491 93),(R Z5285 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z5710,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z6608 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z722,(R Z4627 u103 103),Z722,Z722⟩,⟨Z1723,Z5397,Z1723,Z1723⟩,⟨Z2628,Z5842,Z2628,Z2628⟩,⟨Z3737,Z6953,Z3737,Z3737⟩⟩,⟨⟨Z989,(R Z5107 u103 103),Z989,Z989⟩,⟨(R Z1946 u46 46),Z5512,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2871 120),(R Z6100 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z4143,(R (R Z7354 u11 11) u104 104),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4316,(R (R Z7811 u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z1352,Z5225,Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R Z5630 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,Z6428,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4515,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1509 29),Z5314,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),Z5732,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,(R Z6672 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z819 80),Z4690,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z5968 u4 4) u11 11),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,⟨Z3794,Z7089,Z3794,Z3794⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5128,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1987,(R Z5534 u103 103),Z1987,Z1987⟩,⟨Z2953,Z6146,Z2953,Z2953⟩,⟨Z4166,(R Z7503 u88 88),Z4166,Z4166⟩⟩⟩,⟨⟨⟨Z183,Z4370,Z183,Z183⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨(R u109 Z2357 109),Z5658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3291 124),(R Z6474 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4536,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1556 29),Z5343,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R Z5763 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R (R Z6770 u4 4) u11 11),Z3615,Z3615⟩⟩,⟨⟨Z923,Z5066,Z923,Z923⟩,⟨Z1819,Z5455,Z1819,Z1819⟩,⟨Z2754,(R Z6012 u4 4),Z2754,Z2754⟩,⟨Z3847,(R (R Z7178 u10 10) u11 11),Z3847,Z3847⟩⟩,⟨⟨Z1114,Z5150,Z1114,Z1114⟩,⟨(R u45 Z2096 45),Z5557,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2990,(R (R Z6204 u10 10) u104 104),Z2990,Z2990⟩,⟨Z4196,(R Z7538 u64 64),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4246,(R Z7643 u88 88),(R u65 Z22 65)⟩,⟨Z1186,Z5185,Z1186,Z1186⟩,⟨(R Z2186 u108 108),Z5592,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3042,(R Z6280 u11 11),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z285 72),Z4432,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1468 29),(R Z5269 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),(R Z5686 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,(R Z6570 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4588,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1642 80),Z5377,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2591 49),Z5816,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3680,(R (R Z6857 u4 4) u104 104),Z3680,Z3680⟩⟩,⟨⟨Z968,Z5093,Z968,Z968⟩,⟨(R u45 Z1873 45),(R Z5487 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2805,Z6064,Z2805,Z2805⟩,⟨Z4122,(R (R Z7266 u10 10) u104 104),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4280,(R Z7743 u104 104),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z5612,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6386,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z325 u8 8),Z4470,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5291 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2499 49),Z5716,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3464,(R Z6616 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z748 u16 16),(R Z4643 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1737,Z5406,Z1737,Z1737⟩,⟨(R Z2652 u60 60),Z5855,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3756,Z6992,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z994 28),Z5113,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1957,Z5519,Z1957,Z1957⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6114,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨Z4148,(R (R Z7369 u11 11) u64 64),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4330,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1356 u92 92),Z5229,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),Z5637,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z6436,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z441 65),Z4520,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1529 93),Z5320,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z5738,Z2522,Z2522⟩,⟨Z3536,(R Z6688 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1783,Z5438,Z1783,Z1783⟩,⟨Z2681,(R Z5980 u4 4),Z2681,Z2681⟩,⟨Z3811,(R Z7094 u64 64),Z3811,Z3811⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5136,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2001,Z5540,Z2001,Z2001⟩,⟨(R u124 Z2973 124),Z6156,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4172,(R Z7509 u88 88),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4380,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1407 u92 92),Z5249,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2361 109),(R Z5664 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6484 u88 88),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4550,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1566 29),Z5350,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),Z5769,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R (R Z6798 u4 4) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z927,Z5072,Z927,Z927⟩,⟨Z1824,Z5459,Z1824,Z1824⟩,⟨(R u120 Z2763 120),(R Z6020 u4 4),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3857,(R Z7202 u10 10),Z3857,Z3857⟩⟩,⟨⟨Z1140,Z5156,Z1140,Z1140⟩,⟨(R u109 Z2121 109),(R Z5561 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z6218 u10 10),Z2999,Z2999⟩,⟨Z4203,(R Z7543 u104 104),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4254,(R (R Z7652 u88 88) u104 104),(R u65 Z26 65)⟩,⟨(R Z1195 u88 88),Z5194,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2197 44),Z5598,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3051,Z6350,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z289 72),Z4442,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1483 29),Z5275,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z5693,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3382,Z6582,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5383,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R Z5823 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3690,(R Z6903 u10 10),Z3690,Z3690⟩⟩,⟨⟨Z979,Z5097,Z979,Z979⟩,⟨(R Z1920 u103 103),Z5494,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2817 120),(R Z6072 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z4128,(R (R Z7308 u11 11) u88 88),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4288,(R (R Z7747 u64 64) u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5618,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6404 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4483 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z5720,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R (R Z6626 u64 64) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z757 80),Z4651,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1752,Z5417,Z1752,Z1752⟩,⟨(R u120 Z2660 120),Z5935,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3763,(R (R Z7015 u64 64) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z1002,Z5117,Z1002,Z1002⟩,⟨(R Z1971 u104 104),(R Z5524 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2895 49),(R Z6122 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4154,Z7491,Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4340 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1362 28),Z5235,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2321 109),Z5645,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),(R Z6454 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z491,(R Z4524 u103 103),Z491,Z491⟩,⟨(R u93 Z1533 93),Z5331,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z5746,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,(R (R (R Z6748 u4 4) u10 10) u11 11),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4732,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z5444,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R Z5992 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3818,(R (R Z7117 u64 64) u88 88),Z3818,Z3818⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5140 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2035,Z5544,Z2035,Z2035⟩,⟨Z2979,(R (R Z6172 u10 10) u11 11),Z2979,Z2979⟩,⟨Z4186,(R Z7523 u104 104),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4390 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1411 u92 92),Z5253,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2365 109),Z5670,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3299 120),Z6534,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z555,Z4556,Z555,Z555⟩,⟨(R u93 Z1580 93),Z5354,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z5781,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z6815 u4 4),Z3639,Z3639⟩⟩,⟨⟨Z932,Z5078,Z932,Z932⟩,⟨(R u44 Z1832 44),(R Z5465 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2772 120),Z6030,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3873,(R Z7209 u10 10),Z3873,Z3873⟩⟩,⟨⟨(R Z1145 u88 88),Z5164,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2136,Z5570,Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R (R Z6232 u10 10) u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩,⟨Z4210,Z7555,Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4216,(R (R Z7577 u64 64) u88 88),(R u1 Z6 1)⟩,⟨Z1154,(R Z5171 u103 103),Z1154,Z1154⟩,⟨Z2172,Z5580,Z2172,Z2172⟩,⟨(R u124 Z3032 124),(R (R Z6248 u11 11) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z267,Z4414,Z267,Z267⟩,⟨(R u28 Z1418 28),(R Z5260 u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2385 45),Z5675,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3305 120),Z6548,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z560 u76 76),Z4567,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1591 93),Z5364,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z5794 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3647,(R (R Z6826 u4 4) u88 88),Z3647,Z3647⟩⟩,⟨⟨Z953,Z5086,Z953,Z953⟩,⟨Z1860,Z5475,Z1860,Z1860⟩,⟨Z2777,Z6046,Z2777,Z2777⟩,⟨Z3879,(R (R (R Z7237 u10 10) u64 64) u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4264,(R (R Z7684 u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z1202,Z5199,Z1202,Z1202⟩,⟨Z2234,Z5603,Z2234,Z2234⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6366,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z298,Z4452,Z298,Z298⟩,⟨(R u93 Z1488 93),Z5280,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5707,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3452,Z6596,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z708 80),Z4619,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5392 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R Z5837 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3729,Z6949,Z3729,Z3729⟩⟩,⟨⟨Z985,Z5104,Z985,Z985⟩,⟨Z1940,Z5508,Z1940,Z1940⟩,⟨(R Z2839 u103 103),Z6086,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4139,(R (R Z7337 u11 11) u88 88),Z4139,Z4139⟩⟩⟩,⟨⟨⟨Z88,Z4310,(R (R Z7775 u64 64) u104 104),Z88⟩,⟨(R u28 Z1322 28),Z5222,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5625 u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6418 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4506,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1506 29),Z5306,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R Z5727 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4671,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1759,Z5426,Z1759,Z1759⟩,⟨(R u120 Z2666 120),(R Z5960 u4 4),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3773,Z7085,Z3773,Z3773⟩⟩,⟨⟨Z1025,Z5122,Z1025,Z1025⟩,⟨(R Z1976 u104 104),Z5531,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2942,Z6136,Z2942,Z2942⟩,⟨Z4162,Z7497,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4366,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1400,Z5240,Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R Z5655 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R (R Z6464 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z504,Z4532,Z504,Z504⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z5760,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,(R (R (R Z6756 u4 4) u10 10) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z920,Z5063,Z920,Z920⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨Z2742,(R Z6006 u4 4),Z2742,Z2742⟩,⟨Z3830,(R Z7169 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z1107,Z5147,Z1107,Z1107⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5551 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z2987 124),(R (R Z6188 u10 10) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4192,Z7534,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4231,(R (R Z7611 u64 64) u104 104),(R u65 Z19 65)⟩,⟨Z1170,Z5177,Z1170,Z1170⟩,⟨(R Z2183 u108 108),Z5589,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3037,(R (R Z6264 u11 11) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z277 72),Z4426,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5266,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2395 45),(R Z5681 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,Z6556,Z3325,Z3325⟩⟩,⟨⟨Z564,Z4584,Z564,Z564⟩,⟨(R u93 Z1595 93),(R Z5374 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),Z5805,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,(R (R Z6848 u4 4) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z960,Z5090,Z960,Z960⟩,⟨(R Z1868 u108 108),(R Z5482 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R Z6054 u88 88),Z2787,Z2787⟩,⟨Z3883,(R (R Z7256 u10 10) u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4274,Z7737,(R u1 Z42 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5206,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2238 u108 108),(R Z5609 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6378,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z322 u8 8),Z4466,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1492 93),(R Z5286 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z5711,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,(R Z6610 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z724,(R Z4628 u103 103),Z724,Z724⟩,⟨Z1733,Z5398,Z1733,Z1733⟩,⟨(R (R Z2649 u56 56) u60 60),Z5845,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3738,Z6957,Z3738,Z3738⟩⟩,⟨⟨Z990,Z5108,Z990,Z990⟩,⟨(R Z1948 u46 46),Z5514,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2877 120),(R Z6104 u10 10),(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z4144,(R Z7356 u11 11),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R (R Z7814 u64 64) u104 104),(R u65 Z115 65)⟩,⟨Z1353,Z5226,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z5631 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,Z6430,Z3206,Z3206⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4516,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1510 29),Z5317,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),Z5733,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z6674,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4691,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1763,(R Z5435 u103 103),Z1763,Z1763⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z5974 u4 4),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3795,Z7091,Z3795,Z3795⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5130 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨Z2963,Z6148,Z2963,Z2963⟩,⟨Z4167,(R (R Z7504 u88 88) u104 104),Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4374,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1404,Z5246,Z1404,Z1404⟩,⟨(R u109 Z2358 109),Z5661,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3292 120),(R Z6476 u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z508 u76 76),Z4546,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1557 29),Z5345,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),(R Z5766 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R (R (R Z6771 u4 4) u11 11) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z924,Z5067,Z924,Z924⟩,⟨(R u44 Z1820 44),(R Z5456 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2756 u56 56),(R Z6014 u4 4),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3850,(R (R (R Z7180 u10 10) u11 11) u104 104),Z3850,Z3850⟩⟩,⟨⟨Z1119,Z5151,Z1119,Z1119⟩,⟨(R u109 Z2110 109),Z5558,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R Z6210 u10 10),Z2991,Z2991⟩,⟨Z4199,(R Z7540 u104 104),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4247,(R (R Z7644 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z1187,Z5186,Z1187,Z1187⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨Z3043,(R Z6284 u11 11),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z286 72),Z4436,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1471 29),Z5270,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z5687,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,(R Z6572 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4590 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1648 80),Z5380,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),(R Z5817 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3682,(R (R (R Z6862 u4 4) u64 64) u104 104),Z3682,Z3682⟩⟩,⟨⟨Z969,(R Z5094 u103 103),Z969,Z969⟩,⟨(R u109 Z1905 109),Z5488,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2807,Z6066,Z2807,Z2807⟩,⟨Z4123,(R (R Z7282 u10 10) u64 64),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4282 u103 103),(R Z7744 u104 104),(R u65 Z64 65)⟩,⟨(R u29 Z1267 29),Z5210,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2243 44),Z5615,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6396,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z328 72),Z4471,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1497 93),Z5292,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R Z5717 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z6620 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z750 u11 11),(R Z4644 u103 103),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1749,Z5407,Z1749,Z1749⟩,⟨(R (R Z2653 u56 56) u60 60),Z5856,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3758,(R Z6993 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z996,Z5114,Z996,Z996⟩,⟨Z1967,Z5521,Z1967,Z1967⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6116,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨Z4150,(R (R Z7371 u11 11) u104 104),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1357 u92 92),Z5230,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z6440,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),(R Z4521 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1530 93),Z5322,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z5741,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,Z6696,Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4707,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1786,Z5441,Z1786,Z1786⟩,⟨(R u49 Z2682 49),(R (R Z5982 u4 4) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3813,(R Z7099 u104 104),Z3813,Z3813⟩⟩,⟨⟨(R u29 Z1044 29),Z5137,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2003,Z5541,Z2003,Z2003⟩,⟨(R u124 Z2975 124),Z6164,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4182,(R Z7510 u88 88),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4382,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1408 u92 92),(R Z5250 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2362 109),Z5665,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3296 124),(R Z6488 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z550,Z4551,Z550,Z550⟩,⟨(R u29 Z1567 29),Z5351,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z5773,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R Z6803 u4 4),Z3633,Z3633⟩⟩,⟨⟨Z929,Z5075,Z929,Z929⟩,⟨(R u44 Z1826 44),Z5462,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2764 120),(R Z6024 u4 4),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3861,(R (R Z7203 u10 10) u88 88),Z3861,Z3861⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5157 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5564 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,(R Z6220 u10 10),Z3015,Z3015⟩,⟨Z4206,(R Z7544 u104 104),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4256,(R (R Z7659 u64 64) u88 88),(R u65 Z27 65)⟩,⟨(R Z1196 u88 88),Z5195,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2203,Z5599,Z2203,Z2203⟩,⟨(R u124 Z3079 124),(R Z6354 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z290,Z4445,Z290,Z290⟩,⟨(R u93 Z1484 93),Z5276,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z5696,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3384,Z6584,Z3384,Z3384⟩⟩,⟨⟨Z671,Z4603,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5384,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z5826 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3691,(R Z6918 u11 11),Z3691,Z3691⟩⟩,⟨⟨Z980,Z5100,Z980,Z980⟩,⟨Z1924,Z5497,Z1924,Z1924⟩,⟨(R u120 Z2818 120),Z6078,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z4130,(R Z7310 u11 11),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R Z7770 u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),Z5215,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5619,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6410,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4484 u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1502 29),Z5298,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z5723,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R (R Z6628 u64 64) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z776,Z4652,Z776,Z776⟩,⟨Z1753,Z5418,Z1753,Z1753⟩,⟨(R u120 Z2661 120),Z5938,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3764,(R Z7039 u10 10),Z3764,Z3764⟩⟩,⟨⟨(R u28 Z1004 28),Z5118,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1972 u104 104),Z5525,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2908 49),(R Z6124 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z4155,Z7492,Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4349,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1364 28),Z5236,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2322 109),Z5646,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R Z6456 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z492,Z4526,Z492,Z492⟩,⟨(R u93 Z1534 93),(R Z5332 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),Z5752,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3547,(R (R Z6750 u4 4) u10 10),Z3547,Z3547⟩⟩,⟨⟨Z883,Z5058,Z883,Z883⟩,⟨Z1800,Z5445,Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R Z5994 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3821,Z7128,Z3821,Z3821⟩⟩,⟨⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2041,Z5545,Z2041,Z2041⟩,⟨(R u124 Z2983 124),(R Z6180 u10 10),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4187,Z7525,Z4187,Z4187⟩⟩⟩,⟨⟨⟨Z244,(R Z4392 u103 103),Z244,Z244⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨Z2381,Z5671,Z2381,Z2381⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6536,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z556,(R Z4558 u103 103),Z556,Z556⟩,⟨(R u93 Z1581 93),(R Z5355 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,Z5782,Z2574,Z2574⟩,⟨Z3641,(R (R Z6819 u4 4) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z933,Z5079,Z933,Z933⟩,⟨(R u44 Z1835 44),Z5468,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2773 120),Z6032,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3874,(R Z7213 u10 10),Z3874,Z3874⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5165 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2144,Z5571,Z2144,Z2144⟩,⟨(R u124 Z3028 124),(R Z6240 u11 11),(R u124 Z3028 124),(R u124 Z3028 124)⟩,⟨Z4211,(R Z7556 u64 64),Z4211,Z4211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4223 u103 103),Z7588,(R u1 Z8 1)⟩,⟨Z1155,Z5172,Z1155,Z1155⟩,⟨Z2179,Z5586,Z2179,Z2179⟩,⟨(R u124 Z3033 124),(R Z6256 u11 11),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4415,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5261,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2386 45),Z5678,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6550,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4568,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1592 93),Z5367,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R Z5795 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,(R Z6839 u4 4),Z3649,Z3649⟩⟩,⟨⟨Z957,Z5087,Z957,Z957⟩,⟨(R (R Z1865 u104 104) u108 108),Z5476,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2778,Z6048,Z2778,Z2778⟩,⟨Z3880,(R Z7248 u10 10),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,(R Z7733 u104 104),(R u65 Z34 65)⟩,⟨Z1203,Z5201,Z1203,Z1203⟩,⟨Z2235,Z5606,Z2235,Z2235⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6368,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨(R u93 Z1489 93),Z5283,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2471 80),Z5708,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3454,(R Z6600 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z709 80),Z4620,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5395 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z5838,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3733,Z6950,Z3733,Z3733⟩⟩,⟨⟨Z986,Z5105,Z986,Z986⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨(R u120 Z2867 120),Z6088,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z4140,(R (R (R Z7342 u11 11) u64 64) u88 88),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4312,(R Z7795 u64 64),(R u1 Z100 1)⟩,⟨Z1341,Z5223,Z1341,Z1341⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z5626 u103 103),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6420 u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4507,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1507 29),Z5312,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R Z5730 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4675,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1760,Z5430,Z1760,Z1760⟩,⟨(R u120 Z2667 120),(R (R Z5962 u4 4) u10 10),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3774,Z7086,Z3774,Z3774⟩⟩,⟨⟨Z1031,Z5126,Z1031,Z1031⟩,⟨Z1983,Z5532,Z1983,Z1983⟩,⟨Z2946,(R Z6138 u104 104),Z2946,Z2946⟩,⟨Z4163,(R Z7500 u64 64),Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4367,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1401,Z5241,Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z5656,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R Z6470 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z505,Z4534,Z505,Z505⟩,⟨(R u29 Z1554 29),Z5341,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R Z5761 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R (R Z6763 u4 4) u10 10) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z921,Z5064,Z921,Z921⟩,⟨(R Z1817 u103 103),Z5453,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2743,(R Z6008 u4 4),Z2743,Z2743⟩,⟨Z3843,(R (R Z7175 u10 10) u11 11),Z3843,Z3843⟩⟩,⟨⟨Z1108,Z5148,Z1108,Z1108⟩,⟨(R u45 Z2084 45),Z5552,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),(R Z6196 u10 10),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4194,Z7535,Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨Z1172,Z5181,Z1172,Z1172⟩,⟨(R Z2184 u108 108),(R Z5590 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3038,(R Z6272 u11 11),Z3038,Z3038⟩⟩,⟨⟨Z281,Z4427,Z281,Z281⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5267,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2396 45),(R Z5682 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3328,Z6560,Z3328,Z3328⟩⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨Z1606,Z5375,Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z5806,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3672,(R Z6850 u4 4),Z3672,Z3672⟩⟩,⟨⟨Z962,Z5091,Z962,Z962⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5483 u103 103),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2801,(R Z6056 u88 88),Z2801,Z2801⟩,⟨Z3884,(R (R Z7257 u10 10) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4276,(R Z7740 u64 64),(R u1 Z45 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5207,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2239 u108 108),Z5610,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6382,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z323 u8 8),Z4467,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),(R Z5287 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z5712,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,(R Z6612 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z4631 u103 103),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1735,Z5401,Z1735,Z1735⟩,⟨(R (R Z2650 u56 56) u60 60),Z5846,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3739,(R Z6958 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u28 Z991 28),Z5109,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1949 u46 46),Z5515,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6106 u11 11),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z4146,(R (R Z7362 u11 11) u104 104),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1354 u92 92),(R Z5227 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),Z5632,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,Z6432,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),Z5318,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z5736,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z6676,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4702,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u120 Z2673 120),(R Z5976 u4 4),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3799,Z7092,Z3799,Z3799⟩⟩,⟨⟨(R Z1039 u92 92),Z5132,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1998,Z5536,Z1998,Z1998⟩,⟨Z2965,Z6150,Z2965,Z2965⟩,⟨Z4170,(R Z7506 u88 88),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4376,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1405,Z5247,Z1405,Z1405⟩,⟨(R u109 Z2359 109),Z5662,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3293,(R Z6478 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R Z509 u76 76),Z4547,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1564 29),Z5346,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R Z5767 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,(R (R (R Z6778 u4 4) u11 11) u64 64),Z3619,Z3619⟩⟩,⟨⟨Z925,Z5068,Z925,Z925⟩,⟨Z1821,Z5457,Z1821,Z1821⟩,⟨(R Z2757 u56 56),(R Z6016 u4 4),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3854,(R (R Z7183 u10 10) u11 11),Z3854,Z3854⟩⟩,⟨⟨Z1128,Z5152,Z1128,Z1128⟩,⟨(R u109 Z2115 109),(R Z5559 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z6212 u10 10),Z2992,Z2992⟩,⟨Z4200,(R Z7541 u104 104),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,(R Z7646 u88 88),(R u65 Z24 65)⟩,⟨Z1192,Z5192,Z1192,Z1192⟩,⟨(R Z2188 u108 108),Z5596,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,(R Z6288 u11 11),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z287 72),(R Z4438 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1472 29),Z5271,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),Z5688,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5381,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2603 113),(R Z5821 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3684,Z6887,Z3684,Z3684⟩⟩,⟨⟨Z970,Z5095,Z970,Z970⟩,⟨(R u109 Z1906 109),Z5489,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u56 56),Z6068,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z4124,(R (R Z7291 u10 10) u64 64),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4284 u103 103),(R Z7745 u104 104),(R u65 Z65 65)⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5616,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z329 72),Z4472,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1498 93),Z5293,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z5718,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z6624 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u80 Z755 80),(R Z4647 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1750,Z5410,Z1750,Z1750⟩,⟨(R (R Z2654 u56 56) u60 60),Z5862,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3759,(R Z7001 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u28 Z998 28),Z5115,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1968,Z5522,Z1968,Z1968⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6118,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨Z4151,(R (R (R Z7376 u11 11) u64 64) u104 104),Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4334,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1359 u92 92),Z5233,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2319 109),Z5641,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),Z6444,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4522 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),Z5328,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z5742,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z6700 u64 64),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4730,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1788,Z5442,Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R (R Z5984 u4 4) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3816,(R Z7106 u64 64),Z3816,Z3816⟩⟩,⟨⟨(R u93 Z1070 93),Z5138,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2031,Z5542,Z2031,Z2031⟩,⟨(R u124 Z2976 124),(R Z6168 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4183,(R (R Z7511 u64 64) u88 88),Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4386,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1409 u92 92),Z5251,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2363 109),Z5666,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3297 124),(R (R Z6490 u64 64) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z551,Z4552,Z551,Z551⟩,⟨(R u29 Z1568 29),Z5352,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z5777,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R (R Z6806 u4 4) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z930,Z5076,Z930,Z930⟩,⟨(R u44 Z1829 44),Z5463,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2770,(R (R Z6026 u4 4) u64 64),Z2770,Z2770⟩,⟨Z3866,(R Z7206 u10 10),Z3866,Z3866⟩⟩,⟨⟨(R Z1143 u88 88),Z5159,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5565 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R Z6224 u10 10),Z3018,Z3018⟩,⟨Z4207,(R (R Z7545 u64 64) u104 104),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4258,(R (R Z7661 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),Z5196,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2215 u11 11),(R Z5600 u103 103),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u124 Z3080 124),(R Z6356 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z291,Z4446,Z291,Z291⟩,⟨(R u93 Z1485 93),(R Z5277 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z5697,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,Z6586,Z3385,Z3385⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4614,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5385,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z5827 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3694,(R (R Z6920 u11 11) u88 88),Z3694,Z3694⟩⟩,⟨⟨Z982,Z5101,Z982,Z982⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨(R u120 Z2820 120),Z6080,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z4134,(R Z7311 u11 11),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4294,(R Z7771 u104 104),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2253 44),Z5620,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3158,Z6412,Z3158,Z3158⟩⟩,⟨⟨Z340,Z4490,Z340,Z340⟩,⟨(R u29 Z1503 29),Z5301,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z5724,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z6654,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4654,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1755,Z5422,Z1755,Z1755⟩,⟨(R u124 Z2662 124),(R Z5954 u4 4),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3765,(R Z7054 u11 11),Z3765,Z3765⟩⟩,⟨⟨(R u28 Z1007 28),(R Z5119 u103 103),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1973 u104 104),Z5526,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2921 113),Z6130,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4158 u103 103),(R Z7493 u104 104),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4351,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1369 28),Z5237,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2323 109),Z5652,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R Z6458 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z495,Z4527,Z495,Z495⟩,⟨(R u93 Z1535 93),Z5334,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R Z5753 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3550,(R (R (R Z6752 u4 4) u10 10) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z894,Z5059,Z894,Z894⟩,⟨(R Z1812 u103 103),(R Z5446 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2720 113),(R Z5996 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3823,(R Z7129 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2051 u56 56),Z5546,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u124 Z2984 124),(R Z6182 u10 10),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4188,Z7529,Z4188,Z4188⟩⟩⟩,⟨⟨⟨Z247,Z4398,Z247,Z247⟩,⟨(R u28 Z1414 28),Z5257,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2382,(R Z5672 u103 103),Z2382,Z2382⟩,⟨(R u124 Z3302 124),(R Z6538 u104 104),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z557,(R Z4560 u103 103),Z557,Z557⟩,⟨(R u93 Z1582 93),Z5357,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z5788,Z2575,Z2575⟩,⟨Z3642,(R (R Z6820 u4 4) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z934,(R Z5080 u103 103),Z934,Z934⟩,⟨(R Z1841 u4 4),Z5472,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u120 Z2774 120),(R Z6034 u10 10),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3875,(R (R Z7214 u10 10) u64 64),Z3875,Z3875⟩⟩,⟨⟨Z1148,(R Z5166 u103 103),Z1148,Z1148⟩,⟨(R u44 Z2150 44),Z5575,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3029 124),(R Z6242 u11 11),(R u124 Z3029 124),(R u124 Z3029 124)⟩,⟨Z4212,(R Z7568 u88 88),Z4212,Z4212⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31758 ok31758)
